mod annot_stats;
mod detached_specs;
mod extern_specs;

use std::{collections::HashMap, iter};

use annot_stats::Stats;
use extern_specs::ExternSpecCollector;
use flux_common::{
    bug,
    iter::IterExt,
    result::{ErrorCollector, ResultExt},
    tracked_span_assert_eq,
};
use flux_config::{
    self as config, OverflowMode, PartialInferOpts, RawDerefMode, SmtSolver, UifOps,
};
use flux_errors::{Errors, FluxSession};
use flux_middle::{FluxItemDecl, Specs};
use flux_syntax::{
    ParseResult, ParseSess,
    surface::{self, NodeId, Trusted},
};
use rustc_ast::{MetaItemInner, MetaItemKind, tokenstream::TokenStream};
use rustc_attr_ir::Attribute;
use rustc_data_structures::fx::FxIndexMap;
use rustc_errors::ErrorGuaranteed;
use rustc_hir::{
    self as hir, CRATE_OWNER_ID, EnumDef, ImplItemKind, Item, ItemKind, Mutability, OwnerId,
    VariantData,
    def::DefKind,
    def_id::{CRATE_DEF_ID, DefId, LocalDefId},
};
use rustc_middle::ty::TyCtxt;
use rustc_span::{Ident, Span, Symbol, SyntaxContext};

use crate::collector::detached_specs::DetachedSpecsCollector;
type Result<T = ()> = std::result::Result<T, ErrorGuaranteed>;

pub(crate) struct SpecCollector<'sess, 'tcx> {
    tcx: TyCtxt<'tcx>,
    parse_sess: ParseSess,
    specs: Specs,
    errors: Errors<'sess>,
    stats: Stats,
}

macro_rules! attr_name {
    ($kind:ident) => {{
        let _ = FluxAttrKind::$kind;
        stringify!($kind)
    }};
}

impl<'tcx> hir::intravisit::Visitor<'tcx> for SpecCollector<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_item(&mut self, item: &'tcx Item<'tcx>) {
        let _ = self.collect_item(item);
    }

    fn visit_trait_item(&mut self, trait_item: &'tcx rustc_hir::TraitItem<'tcx>) {
        let _ = self.collect_trait_item(trait_item);
    }

    fn visit_impl_item(&mut self, impl_item: &'tcx rustc_hir::ImplItem<'tcx>) {
        let _ = self.collect_impl_item(impl_item);
    }
}

impl<'a, 'tcx> SpecCollector<'a, 'tcx> {
    pub(crate) fn collect(tcx: TyCtxt<'tcx>, sess: &'a FluxSession) -> Result<Specs> {
        let mut collector = Self {
            tcx,
            parse_sess: ParseSess::default(),
            specs: Specs::default(),
            errors: Errors::new(sess),
            stats: Default::default(),
        };

        let _ = collector.collect_crate();
        tcx.hir_walk_toplevel_module(&mut collector);

        if config::annots() {
            collector.stats.save(tcx).unwrap();
        }

        collector.errors.into_result()?;

        Ok(collector.specs)
    }

    fn collect_crate(&mut self) -> Result {
        let mut attrs = self.parse_attrs_and_report_dups(CRATE_DEF_ID)?;
        DetachedSpecsCollector::collect(self, &mut attrs, CRATE_DEF_ID)?;
        self.collect_mod(CRATE_OWNER_ID, attrs)
    }

    fn collect_item(&mut self, item: &'tcx Item<'tcx>) -> Result {
        let owner_id = item.owner_id;

        let mut attrs = self.parse_attrs_and_report_dups(owner_id.def_id)?;

        // Get the parent module's LocalDefId
        let module_id = self
            .tcx
            .parent_module_from_def_id(owner_id.def_id)
            .to_local_def_id();
        DetachedSpecsCollector::collect(self, &mut attrs, module_id)?;

        match &item.kind {
            ItemKind::Fn { .. } => {
                if attrs.has_attrs() {
                    let (fn_sig, attr_span) =
                        if let Some((sig, span)) = attrs.fn_sig_with_attr_span() {
                            (Some(sig), Some(span))
                        } else {
                            (None, None)
                        };
                    self.check_fn_sig_name(owner_id, fn_sig.as_ref())?;
                    let node_id = self.next_node_id();
                    self.insert_item(
                        owner_id,
                        surface::Item {
                            attrs: attrs.into_attr_vec(),
                            kind: surface::ItemKind::Fn(fn_sig),
                            node_id,
                        },
                    )?;
                    if let Some(span) = attr_span {
                        self.specs
                            .set_spec_attr_span(owner_id.def_id.to_def_id(), span);
                    }
                }
            }
            ItemKind::Struct(_, _, variant) => {
                self.collect_struct_def(owner_id, attrs, variant)?;
            }
            ItemKind::Union(_, _, variant) => {
                // currently no refinements on unions
                tracked_span_assert_eq!(attrs.items().is_empty(), true);
                self.collect_struct_def(owner_id, attrs, variant)?;
            }
            ItemKind::Enum(_, _, enum_def) => {
                self.collect_enum_def(owner_id, attrs, enum_def)?;
            }
            ItemKind::Mod(..) => self.collect_mod(owner_id, attrs)?,
            ItemKind::TyAlias(..) => self.collect_type_alias(owner_id, attrs)?,
            ItemKind::Impl(..) => self.collect_impl(owner_id, attrs)?,
            ItemKind::Trait { .. } => self.collect_trait(owner_id, attrs)?,
            ItemKind::Const(.., rhs) => {
                // The flux-rs macro puts defs as an outer attribute on a `const _: () = { }`. We
                // consider these defs to be in scope in the module or block containing the const,
                // and declared by the const, which gives them their identity.
                self.specs
                    .flux_items_by_scope
                    .entry(self.enclosing_scope(item.hir_id()))
                    .or_default()
                    .extend(
                        attrs
                            .items()
                            .into_iter()
                            .map(|item| FluxItemDecl { declarer: owner_id, item }),
                    );

                if attrs.extern_spec()
                    && let hir::ConstItemRhs::Body(body_id) = rhs
                {
                    return ExternSpecCollector::collect(self, *body_id);
                }

                self.collect_constant(owner_id, attrs)?;
            }
            ItemKind::Static(mutbl, ..) => {
                self.collect_static(owner_id, mutbl, attrs)?;
            }
            _ => {}
        }
        hir::intravisit::walk_item(self, item);
        Ok(())
    }

    fn collect_trait_item(&mut self, trait_item: &'tcx rustc_hir::TraitItem<'tcx>) -> Result {
        let owner_id = trait_item.owner_id;

        let mut attrs = self.parse_attrs_and_report_dups(owner_id.def_id)?;
        if let rustc_hir::TraitItemKind::Fn(_, _) = trait_item.kind
            && attrs.has_attrs()
        {
            let (sig, attr_span) = if let Some((sig, span)) = attrs.fn_sig_with_attr_span() {
                (Some(sig), Some(span))
            } else {
                (None, None)
            };
            self.check_fn_sig_name(owner_id, sig.as_ref())?;
            let node_id = self.next_node_id();
            self.insert_trait_item(
                owner_id,
                surface::TraitItem {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::TraitItemKind::Fn(sig),
                    node_id,
                },
            )?;
            if let Some(span) = attr_span {
                self.specs
                    .set_spec_attr_span(owner_id.def_id.to_def_id(), span);
            }
        } else if let rustc_hir::TraitItemKind::Const(..) = trait_item.kind
            && let Some(constant) = attrs.constant()
        {
            let node_id = self.next_node_id();
            self.insert_trait_item(
                owner_id,
                surface::TraitItem {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::TraitItemKind::Const(constant),
                    node_id,
                },
            )?;
        }
        hir::intravisit::walk_trait_item(self, trait_item);
        Ok(())
    }

    fn collect_impl_item(&mut self, impl_item: &'tcx rustc_hir::ImplItem<'tcx>) -> Result {
        let owner_id = impl_item.owner_id;

        let mut attrs = self.parse_attrs_and_report_dups(owner_id.def_id)?;

        if let ImplItemKind::Fn(..) = &impl_item.kind
            && attrs.has_attrs()
        {
            let (sig, attr_span) = if let Some((sig, span)) = attrs.fn_sig_with_attr_span() {
                (Some(sig), Some(span))
            } else {
                (None, None)
            };
            self.check_fn_sig_name(owner_id, sig.as_ref())?;
            let node_id = self.next_node_id();
            self.insert_impl_item(
                owner_id,
                surface::ImplItem {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::ImplItemKind::Fn(sig),
                    node_id,
                },
            )?;
            if let Some(span) = attr_span {
                self.specs
                    .set_spec_attr_span(owner_id.def_id.to_def_id(), span);
            }
        } else if let ImplItemKind::Const(..) = &impl_item.kind
            && let Some(constant) = attrs.constant()
        {
            let node_id = self.next_node_id();
            self.insert_impl_item(
                owner_id,
                surface::ImplItem {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::ImplItemKind::Const(constant),
                    node_id,
                },
            )?;
        }
        hir::intravisit::walk_impl_item(self, impl_item);
        Ok(())
    }

    /// The scope an item is declared in: the block containing it, or its module if it's a module
    /// item. The parent of an item in a block is the [`hir::Stmt`] holding it, whose parent is the
    /// block.
    fn enclosing_scope(&self, item_id: hir::HirId) -> hir::HirId {
        let parent = self.tcx.parent_hir_id(item_id);
        match self.tcx.hir_node(parent) {
            hir::Node::Stmt(_) => self.tcx.parent_hir_id(parent),
            hir::Node::Item(Item { kind: ItemKind::Mod(..), .. }) | hir::Node::Crate(_) => parent,
            node => bug!("unexpected parent of item: {node:?}"),
        }
    }

    fn collect_mod(&mut self, module_id: OwnerId, mut attrs: FluxAttrs) -> Result {
        self.specs
            .flux_items_by_scope
            .entry(hir::HirId::make_owner(module_id.def_id))
            .or_default()
            .extend(
                attrs
                    .items()
                    .into_iter()
                    .map(|item| FluxItemDecl { declarer: module_id, item }),
            );

        if attrs.has_attrs() {
            let node_id = self.next_node_id();
            self.insert_item(
                module_id,
                surface::Item {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::ItemKind::Mod,
                    node_id,
                },
            )?;
        }

        Ok(())
    }

    fn collect_trait(&mut self, owner_id: OwnerId, mut attrs: FluxAttrs) -> Result {
        if !attrs.has_attrs() {
            return Ok(());
        }

        let generics = attrs.generics();
        let assoc_refinements = attrs.trait_assoc_refts();

        let node_id = self.next_node_id();
        self.insert_item(
            owner_id,
            surface::Item {
                attrs: attrs.into_attr_vec(),
                kind: surface::ItemKind::Trait(surface::Trait { generics, assoc_refinements }),
                node_id,
            },
        )
    }

    fn collect_impl(&mut self, owner_id: OwnerId, mut attrs: FluxAttrs) -> Result {
        if !attrs.has_attrs() {
            return Ok(());
        }

        let generics = attrs.generics();
        let assoc_refinements = attrs.impl_assoc_refts();

        let node_id = self.next_node_id();
        self.insert_item(
            owner_id,
            surface::Item {
                attrs: attrs.into_attr_vec(),
                kind: surface::ItemKind::Impl(surface::Impl { generics, assoc_refinements }),
                node_id,
            },
        )
    }

    fn collect_type_alias(&mut self, owner_id: OwnerId, mut attrs: FluxAttrs) -> Result {
        if let Some(ty_alias) = attrs.ty_alias() {
            let node_id = self.next_node_id();
            self.insert_item(
                owner_id,
                surface::Item {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::ItemKind::TyAlias(ty_alias),
                    node_id,
                },
            )?;
        }
        Ok(())
    }

    fn collect_struct_def(
        &mut self,
        owner_id: OwnerId,
        mut attrs: FluxAttrs,
        data: &VariantData,
    ) -> Result {
        let fields: Vec<_> = data
            .fields()
            .iter()
            .take(data.fields().len())
            .map(|field| self.parse_field(field))
            .try_collect_exhaust()?;

        // We consider the struct unannotatd if the struct itself doesn't have attrs *and* none of
        // the fields have attributes.
        let fields_have_attrs = fields.iter().any(|f| f.is_some());
        if !attrs.has_attrs() && !fields_have_attrs {
            return Ok(());
        }

        let opaque = attrs.opaque();
        let refined_by = attrs.refined_by();
        let generics = attrs.generics();
        let invariants = attrs.invariants();

        // Report an error if the struct is marked as opaque and there's a field with an annotation
        for (field, hir_field) in iter::zip(&fields, data.fields()) {
            // The `flux!` macro unconditionally adds a `#[flux_tool::field(..)]` annotations, even
            // if the struct is opaque so we only consider the field annotated if it's is refined.
            if opaque
                && let Some(ty) = field
                && ty.is_refined()
            {
                return Err(self
                    .errors
                    .emit(errors::AttrOnOpaque::new(ty.span, hir_field)));
            }
        }

        let struct_def = surface::StructDef { generics, refined_by, fields, opaque, invariants };
        let node_id = self.next_node_id();
        self.insert_item(
            owner_id,
            surface::Item {
                attrs: attrs.into_attr_vec(),
                kind: surface::ItemKind::Struct(struct_def),
                node_id,
            },
        )
    }

    fn parse_static_spec(
        &mut self,
        owner_id: OwnerId,
        mutbl: &Mutability,
        mut attrs: FluxAttrs,
    ) -> Result {
        if let Some(static_info) = attrs.static_spec() {
            if matches!(mutbl, Mutability::Mut) {
                return Err(self
                    .errors
                    .emit(errors::MutableStaticSpec::new(static_info.ty.span)));
            };
            let node_id = self.next_node_id();
            self.insert_item(
                owner_id,
                surface::Item {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::ItemKind::Static(static_info),
                    node_id,
                },
            )?;
        }
        Ok(())
    }

    fn parse_constant_spec(&mut self, owner_id: OwnerId, mut attrs: FluxAttrs) -> Result {
        if let Some(constant) = attrs.constant() {
            let node_id = self.next_node_id();
            self.insert_item(
                owner_id,
                surface::Item {
                    attrs: attrs.into_attr_vec(),
                    kind: surface::ItemKind::Const(constant),
                    node_id,
                },
            )?;
        }
        Ok(())
    }

    fn parse_field(&mut self, field: &rustc_hir::FieldDef) -> Result<Option<surface::Ty>> {
        let mut attrs = self.parse_attrs_and_report_dups(field.def_id)?;
        Ok(attrs.field())
    }

    fn collect_enum_def(
        &mut self,
        owner_id: OwnerId,
        mut attrs: FluxAttrs,
        enum_def: &EnumDef,
    ) -> Result {
        let variants: Vec<_> = enum_def
            .variants
            .iter()
            .take(enum_def.variants.len())
            .map(|variant| self.parse_variant(variant))
            .try_collect_exhaust()?;

        // We consider the enum unannotatd if the enum itself doesn't have attrs *and* none of
        // the variants have attributes.
        let variants_have_attrs = variants.iter().any(|v| v.is_some());
        if !attrs.has_attrs() && !variants_have_attrs {
            return Ok(());
        }

        let generics = attrs.generics();
        let refined_by = attrs.refined_by();
        let reflected = attrs.reflected();
        let invariants = attrs.invariants();

        // Can't use `refined_by` and `reflected` at the same time
        if refined_by.is_some() && reflected {
            let span = self.tcx.def_span(owner_id.to_def_id());
            return Err(self
                .errors
                .emit(errors::ReflectedEnumWithRefinedBy::new(span)));
        }

        // Report an error if the enum has a refined_by and one of the variants is not annotated
        for (variant, hir_variant) in iter::zip(&variants, enum_def.variants) {
            if variant.is_none() && refined_by.is_some() {
                return Err(self
                    .errors
                    .emit(errors::MissingVariant::new(hir_variant.span)));
            }
        }

        let enum_def = surface::EnumDef { generics, refined_by, variants, invariants, reflected };
        let node_id = self.next_node_id();
        self.insert_item(
            owner_id,
            surface::Item {
                attrs: attrs.into_attr_vec(),
                kind: surface::ItemKind::Enum(enum_def),
                node_id,
            },
        )
    }

    fn parse_variant(
        &mut self,
        hir_variant: &rustc_hir::Variant,
    ) -> Result<Option<surface::VariantDef>> {
        let mut attrs = self.parse_attrs_and_report_dups(hir_variant.def_id)?;
        Ok(attrs.variant())
    }

    fn collect_constant(&mut self, owner_id: OwnerId, attrs: FluxAttrs) -> Result {
        self.parse_constant_spec(owner_id, attrs)
    }

    fn collect_static(
        &mut self,
        owner_id: OwnerId,
        mutbl: &Mutability,
        attrs: FluxAttrs,
    ) -> Result {
        self.parse_static_spec(owner_id, mutbl, attrs)
    }

    fn check_fn_sig_name(&mut self, owner_id: OwnerId, fn_sig: Option<&surface::FnSig>) -> Result {
        if let Some(fn_sig) = fn_sig
            && let Some(ident) = fn_sig.ident
            && let Some(item_ident) = self.tcx.opt_item_ident(owner_id.to_def_id())
            && ident != item_ident
        {
            return Err(self.errors.emit(errors::MismatchedSpecName::new(
                self.tcx,
                ident,
                owner_id.to_def_id(),
            )));
        };
        Ok(())
    }

    fn parse_attrs_and_report_dups(&mut self, def_id: LocalDefId) -> Result<FluxAttrs> {
        let attrs = self.parse_flux_attrs(def_id)?;
        self.report_dups(&attrs)?;
        Ok(attrs)
    }

    fn parse_flux_attrs(&mut self, def_id: LocalDefId) -> Result<FluxAttrs> {
        let def_kind = self.tcx.def_kind(def_id);
        let hir_id = self.tcx.local_def_id_to_hir_id(def_id);
        let attrs = self.tcx.hir_attrs(hir_id);
        let attrs: Vec<_> = attrs
            .iter()
            .filter_map(|attr| {
                if let Attribute::Tool { item: attr_item, .. } = &attr {
                    match &attr_item.path.segments[..] {
                        [first, ..] => {
                            let ident = first.as_str();
                            if ident == "flux" || ident == "flux_tool" {
                                Some(attr_item)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            })
            .map(|attr_item| self.parse_flux_attr(attr_item, def_kind))
            .try_collect_exhaust()?;

        // if there is a `no_panic_if` attribute, there must be a `sig` attribute as well.
        if attrs
            .iter()
            .any(|attr| matches!(attr.kind, FluxAttrKind::NoPanicIf(_)))
            && !attrs
                .iter()
                .any(|attr| matches!(attr.kind, FluxAttrKind::FnSig(_)))
        {
            let span = attrs
                .iter()
                .find_map(|attr| {
                    if let FluxAttrKind::NoPanicIf(_) = attr.kind { Some(attr.span) } else { None }
                })
                .unwrap();
            return Err(self.errors.emit(errors::NoPanicIfWithoutSig { span }));
        }

        Ok(FluxAttrs::new(attrs))
    }

    fn parse_flux_attr(
        &mut self,
        attr_item: &rustc_attr_ir::AttrItem,
        def_kind: DefKind,
    ) -> Result<FluxAttr> {
        let invalid_attr_err = |this: &Self| {
            this.errors
                .emit(errors::InvalidAttr { span: attr_item_inner_span(attr_item) })
        };

        let [_, segment] = &attr_item.path.segments[..] else { return Err(invalid_attr_err(self)) };

        let kind = match (segment.as_str(), &attr_item.args) {
            ("alias", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_type_alias, |t| {
                    FluxAttrKind::TypeAlias(Box::new(t))
                })?
            }
            ("sig" | "spec", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                if matches!(def_kind, DefKind::Static { .. }) {
                    self.parse(dargs, ParseSess::parse_static_info, FluxAttrKind::StaticSpec)?
                } else {
                    self.parse(dargs, ParseSess::parse_fn_sig, FluxAttrKind::FnSig)?
                }
            }
            ("assoc" | "reft", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                match def_kind {
                    DefKind::Trait => {
                        self.parse(
                            dargs,
                            ParseSess::parse_trait_assoc_reft,
                            FluxAttrKind::TraitAssocReft,
                        )?
                    }
                    DefKind::Impl { .. } => {
                        self.parse(
                            dargs,
                            ParseSess::parse_impl_assoc_reft,
                            FluxAttrKind::ImplAssocReft,
                        )?
                    }
                    _ => return Err(invalid_attr_err(self)),
                }
            }
            ("qualifiers", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_path_list, FluxAttrKind::QualNames)?
            }
            ("axioms", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_path_list, FluxAttrKind::AxiomNames)?
            }
            ("properties", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_path_list, FluxAttrKind::PropertyNames)?
            }
            ("reveal", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_path_list, FluxAttrKind::RevealNames)?
            }
            ("hide", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_path_list, FluxAttrKind::HideNames)?
            }
            ("defs", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_flux_item, FluxAttrKind::Items)?
            }
            ("refined_by", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_refined_by, FluxAttrKind::RefinedBy)?
            }
            ("field", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_type, FluxAttrKind::Field)?
            }
            ("variant", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_variant, FluxAttrKind::Variant)?
            }
            ("invariant", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_expr, FluxAttrKind::Invariant)?
            }
            ("no_panic_if", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_expr, FluxAttrKind::NoPanicIf)?
            }
            ("constant", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_constant_info, FluxAttrKind::Constant)?
            }
            ("opts", rustc_attr_ir::AttrArgs::Delimited(..)) => {
                let opts = AttrMap::parse(attr_item)
                    .emit(&self.errors)?
                    .try_into_infer_opts()
                    .emit(&self.errors)?;
                FluxAttrKind::InferOpts(opts)
            }
            ("ignore", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_yes_or_no_with_reason, |b| {
                    FluxAttrKind::Ignore(b.into())
                })?
            }
            ("ignore", rustc_attr_ir::AttrArgs::Empty) => {
                FluxAttrKind::Ignore(surface::Ignored::Yes)
            }
            ("trusted", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_yes_or_no_with_reason, |b| {
                    FluxAttrKind::Trusted(b.into())
                })?
            }
            ("trusted", rustc_attr_ir::AttrArgs::Empty) => FluxAttrKind::Trusted(Trusted::Yes),
            ("trusted_impl", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_yes_or_no_with_reason, |b| {
                    FluxAttrKind::TrustedImpl(b.into())
                })?
            }
            ("proven_externally", _) => {
                let span = attr_item_inner_span(attr_item);
                FluxAttrKind::ProvenExternally(span)
            }
            ("trusted_impl", rustc_attr_ir::AttrArgs::Empty) => {
                FluxAttrKind::TrustedImpl(Trusted::Yes)
            }
            ("trusted_derive", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_yes_or_no_with_reason, |b| {
                    FluxAttrKind::TrustedDerive(b.into())
                })?
            }
            ("trusted_derive", rustc_attr_ir::AttrArgs::Empty) => {
                FluxAttrKind::TrustedDerive(Trusted::Yes)
            }
            ("opaque", rustc_attr_ir::AttrArgs::Empty) => FluxAttrKind::Opaque,
            ("reflect", rustc_attr_ir::AttrArgs::Empty) => FluxAttrKind::Reflect,
            ("extern_spec", rustc_attr_ir::AttrArgs::Empty) => FluxAttrKind::ExternSpec,
            ("no_panic", rustc_attr_ir::AttrArgs::Empty) => FluxAttrKind::NoPanic,
            ("assume_parametric", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_ident_list, FluxAttrKind::AssumeParametric)?
            }
            ("should_fail", rustc_attr_ir::AttrArgs::Empty) => FluxAttrKind::ShouldFail,
            ("no_suggestions", rustc_attr_ir::AttrArgs::Empty) => FluxAttrKind::NoSuggestions,
            ("specs", rustc_attr_ir::AttrArgs::Delimited(dargs)) => {
                self.parse(dargs, ParseSess::parse_detached_specs, FluxAttrKind::DetachedSpecs)?
            }

            _ => return Err(invalid_attr_err(self)),
        };
        if config::annots() {
            self.stats.add(self.tcx, segment.as_str(), &attr_item.args);
        }
        Ok(FluxAttr { kind, span: attr_item_inner_span(attr_item) })
    }

    fn parse<T>(
        &mut self,
        dargs: &rustc_ast::DelimArgs,
        parser: impl FnOnce(&mut ParseSess, &TokenStream, Span) -> ParseResult<T>,
        ctor: impl FnOnce(T) -> FluxAttrKind,
    ) -> Result<FluxAttrKind> {
        let entire = dargs.dspan.entire().with_ctxt(SyntaxContext::root());
        parser(&mut self.parse_sess, &dargs.tokens, entire)
            .map(ctor)
            .map_err(errors::SyntaxErr::from)
            .emit(&self.errors)
    }

    fn report_dups(&mut self, attrs: &FluxAttrs) -> Result {
        let mut err = None;

        // look for a NoPanic and a NoPanicIf
        let has_no_panic_if = attrs.has_no_panic_if();
        if has_no_panic_if && let Some(no_panic_attr_span) = attrs.has_no_panic() {
            err.collect(self.errors.emit(errors::DuplicatedAttr {
                span: no_panic_attr_span,
                name: "NoPanic and NoPanicIf",
            }));
        }

        for (name, dups) in attrs.dups() {
            for attr in dups {
                if attr.allow_dups() {
                    continue;
                }
                err.collect(
                    self.errors
                        .emit(errors::DuplicatedAttr { span: attr.span, name }),
                );
            }
        }
        err.into_result()
    }

    fn insert_item(&mut self, owner_id: OwnerId, item: surface::Item) -> Result {
        match self.specs.insert_item(owner_id, item) {
            Some(_) => Err(self.err_multiple_specs(owner_id.to_def_id())),
            None => Ok(()),
        }
    }

    fn insert_trait_item(&mut self, owner_id: OwnerId, item: surface::TraitItem) -> Result {
        match self.specs.insert_trait_item(owner_id, item) {
            Some(_) => Err(self.err_multiple_specs(owner_id.to_def_id())),
            None => Ok(()),
        }
    }

    fn insert_impl_item(&mut self, owner_id: OwnerId, item: surface::ImplItem) -> Result {
        match self.specs.insert_impl_item(owner_id, item) {
            Some(_) => Err(self.err_multiple_specs(owner_id.to_def_id())),
            None => Ok(()),
        }
    }

    fn err_multiple_specs(&mut self, def_id: DefId) -> ErrorGuaranteed {
        let name = self.tcx.def_path_str(def_id);
        let span = self.tcx.def_span(def_id);
        let name = Symbol::intern(&name);
        self.errors
            .emit(errors::MultipleSpecifications { name, span })
    }

    fn next_node_id(&mut self) -> NodeId {
        self.parse_sess.next_node_id()
    }
}

#[derive(Debug)]
struct FluxAttrs {
    map: FxIndexMap<&'static str, Vec<FluxAttr>>,
}

#[derive(Debug)]
struct FluxAttr {
    kind: FluxAttrKind,
    span: Span,
}

#[derive(Debug)]
enum FluxAttrKind {
    Trusted(Trusted),
    TrustedImpl(Trusted),
    TrustedDerive(Trusted),
    ProvenExternally(Span),
    Opaque,
    Reflect,
    FnSig(surface::FnSig),
    TraitAssocReft(Vec<surface::TraitAssocReft>),
    ImplAssocReft(Vec<surface::ImplAssocReft>),
    RefinedBy(surface::RefineParams),
    Generics(surface::Generics),
    QualNames(Vec<surface::ExprPath>),
    AxiomNames(Vec<surface::ExprPath>),
    PropertyNames(Vec<surface::ExprPath>),
    RevealNames(Vec<surface::ExprPath>),
    HideNames(Vec<surface::ExprPath>),
    Items(Vec<surface::FluxItem>),
    TypeAlias(Box<surface::TyAlias>),
    Field(surface::Ty),
    Constant(surface::ConstantInfo),
    StaticSpec(surface::StaticInfo),
    Variant(surface::VariantDef),
    InferOpts(config::PartialInferOpts),
    Invariant(surface::Expr),
    Ignore(surface::Ignored),
    ShouldFail,
    ExternSpec,
    NoPanic,
    NoPanicIf(surface::Expr),
    AssumeParametric(Vec<Ident>),
    NoSuggestions,
    /// See `detachXX.rs`
    DetachedSpecs(surface::DetachedSpecs),
}

macro_rules! read_flag {
    ($self:expr, $kind:ident) => {{ $self.map.get(attr_name!($kind)).is_some() }};
}

macro_rules! read_attrs {
    ($self:expr, $kind:ident) => {
        $self
            .map
            .swap_remove(attr_name!($kind))
            .unwrap_or_else(|| vec![])
            .into_iter()
            .filter_map(|attr| if let FluxAttrKind::$kind(v) = attr.kind { Some(v) } else { None })
            .collect::<Vec<_>>()
    };
}

macro_rules! read_attr {
    ($self:expr, $kind:ident) => {
        read_attrs!($self, $kind).pop()
    };
}

impl FluxAttr {
    pub fn allow_dups(&self) -> bool {
        matches!(
            &self.kind,
            FluxAttrKind::Invariant(..)
                | FluxAttrKind::TraitAssocReft(..)
                | FluxAttrKind::ImplAssocReft(..)
        )
    }
}

impl FluxAttrs {
    fn new(attrs: Vec<FluxAttr>) -> Self {
        let mut map: FxIndexMap<&'static str, Vec<FluxAttr>> = Default::default();
        for attr in attrs {
            map.entry(attr.kind.name()).or_default().push(attr);
        }
        FluxAttrs { map }
    }

    fn has_attrs(&self) -> bool {
        !self.map.is_empty()
    }

    fn dups(&self) -> impl Iterator<Item = (&'static str, &[FluxAttr])> {
        self.map
            .iter()
            .filter(|(_, attrs)| attrs.len() > 1)
            .map(|(name, attrs)| (*name, &attrs[1..]))
    }

    fn opaque(&self) -> bool {
        read_flag!(self, Opaque)
    }

    fn reflected(&self) -> bool {
        read_flag!(self, Reflect)
    }

    fn items(&mut self) -> Vec<surface::FluxItem> {
        read_attrs!(self, Items).into_iter().flatten().collect()
    }

    fn fn_sig_with_attr_span(&mut self) -> Option<(surface::FnSig, Span)> {
        self.map
            .swap_remove(attr_name!(FnSig))
            .and_then(|mut attrs| {
                attrs.pop().and_then(|attr| {
                    if let FluxAttrKind::FnSig(mut sig) = attr.kind {
                        sig.no_panic = read_attr!(self, NoPanicIf);
                        Some((sig, attr.span))
                    } else {
                        None
                    }
                })
            })
    }

    fn ty_alias(&mut self) -> Option<Box<surface::TyAlias>> {
        read_attr!(self, TypeAlias)
    }

    fn refined_by(&mut self) -> Option<surface::RefineParams> {
        read_attr!(self, RefinedBy)
    }

    fn generics(&mut self) -> Option<surface::Generics> {
        read_attr!(self, Generics)
    }

    fn has_no_panic(&self) -> Option<Span> {
        self.map
            .get(attr_name!(NoPanic))
            .and_then(|attrs| attrs.first())
            .map(|attr| attr.span)
    }

    fn has_no_panic_if(&self) -> bool {
        read_flag!(self, NoPanicIf)
    }

    fn trait_assoc_refts(&mut self) -> Vec<surface::TraitAssocReft> {
        read_attrs!(self, TraitAssocReft)
            .into_iter()
            .flatten()
            .collect()
    }

    fn impl_assoc_refts(&mut self) -> Vec<surface::ImplAssocReft> {
        read_attrs!(self, ImplAssocReft)
            .into_iter()
            .flatten()
            .collect()
    }

    fn field(&mut self) -> Option<surface::Ty> {
        read_attr!(self, Field)
    }

    fn static_spec(&mut self) -> Option<surface::StaticInfo> {
        read_attr!(self, StaticSpec)
    }

    fn constant(&mut self) -> Option<surface::ConstantInfo> {
        read_attr!(self, Constant)
    }

    fn variant(&mut self) -> Option<surface::VariantDef> {
        read_attr!(self, Variant)
    }

    fn invariants(&mut self) -> Vec<surface::Expr> {
        read_attrs!(self, Invariant)
    }

    fn extern_spec(&self) -> bool {
        read_flag!(self, ExternSpec)
    }

    fn detached_specs(&mut self) -> Option<surface::DetachedSpecs> {
        read_attr!(self, DetachedSpecs)
    }

    fn into_attr_vec(self) -> Vec<surface::Attr> {
        let mut attrs = vec![];
        for attr in self.map.into_values().flatten() {
            let attr = match attr.kind {
                FluxAttrKind::Trusted(trusted) => surface::Attr::Trusted(trusted),
                FluxAttrKind::TrustedImpl(trusted) => surface::Attr::TrustedImpl(trusted),
                FluxAttrKind::TrustedDerive(trusted) => surface::Attr::TrustedDerive(trusted),
                FluxAttrKind::ProvenExternally(span) => surface::Attr::ProvenExternally(span),
                FluxAttrKind::QualNames(names) => surface::Attr::Qualifiers(names),
                FluxAttrKind::AxiomNames(names) => surface::Attr::Axioms(names),
                FluxAttrKind::PropertyNames(names) => surface::Attr::Properties(names),
                FluxAttrKind::RevealNames(names) => surface::Attr::Reveal(names),
                FluxAttrKind::HideNames(names) => surface::Attr::Hide(names),
                FluxAttrKind::InferOpts(opts) => surface::Attr::InferOpts(opts),
                FluxAttrKind::Ignore(ignored) => surface::Attr::Ignore(ignored),
                FluxAttrKind::ShouldFail => surface::Attr::ShouldFail,
                FluxAttrKind::NoPanic => surface::Attr::NoPanic,
                FluxAttrKind::AssumeParametric(names) => surface::Attr::AssumeParametric(names),
                FluxAttrKind::NoSuggestions => surface::Attr::NoSuggestions,
                FluxAttrKind::Opaque
                | FluxAttrKind::Reflect
                | FluxAttrKind::FnSig(_)
                | FluxAttrKind::TraitAssocReft(_)
                | FluxAttrKind::ImplAssocReft(_)
                | FluxAttrKind::RefinedBy(_)
                | FluxAttrKind::Generics(_)
                | FluxAttrKind::Items(_)
                | FluxAttrKind::TypeAlias(_)
                | FluxAttrKind::Field(_)
                | FluxAttrKind::Constant(_)
                | FluxAttrKind::StaticSpec(_)
                | FluxAttrKind::Variant(_)
                | FluxAttrKind::Invariant(_)
                | FluxAttrKind::ExternSpec
                | FluxAttrKind::DetachedSpecs(_)
                | FluxAttrKind::NoPanicIf(_) => continue,
            };
            attrs.push(attr);
        }
        attrs
    }
}

impl FluxAttrKind {
    fn name(&self) -> &'static str {
        match self {
            FluxAttrKind::Trusted(_) => attr_name!(Trusted),
            FluxAttrKind::TrustedImpl(_) => attr_name!(TrustedImpl),
            FluxAttrKind::TrustedDerive(_) => attr_name!(TrustedDerive),
            FluxAttrKind::ProvenExternally(_) => attr_name!(ProvenExternally),
            FluxAttrKind::Opaque => attr_name!(Opaque),
            FluxAttrKind::Reflect => attr_name!(Reflect),
            FluxAttrKind::FnSig(_) => attr_name!(FnSig),
            FluxAttrKind::TraitAssocReft(_) => attr_name!(TraitAssocReft),
            FluxAttrKind::ImplAssocReft(_) => attr_name!(ImplAssocReft),
            FluxAttrKind::RefinedBy(_) => attr_name!(RefinedBy),
            FluxAttrKind::Generics(_) => attr_name!(Generics),
            FluxAttrKind::Items(_) => attr_name!(Items),
            FluxAttrKind::QualNames(_) => attr_name!(QualNames),
            FluxAttrKind::AxiomNames(_) => attr_name!(AxiomNames),
            FluxAttrKind::PropertyNames(_) => attr_name!(PropertyNames),
            FluxAttrKind::RevealNames(_) => attr_name!(RevealNames),
            FluxAttrKind::HideNames(_) => attr_name!(HideNames),
            FluxAttrKind::Field(_) => attr_name!(Field),
            FluxAttrKind::Constant(_) => attr_name!(Constant),
            FluxAttrKind::StaticSpec(_) => attr_name!(StaticSpec),
            FluxAttrKind::Variant(_) => attr_name!(Variant),
            FluxAttrKind::TypeAlias(_) => attr_name!(TypeAlias),
            FluxAttrKind::InferOpts(_) => attr_name!(InferOpts),
            FluxAttrKind::Ignore(_) => attr_name!(Ignore),
            FluxAttrKind::Invariant(_) => attr_name!(Invariant),
            FluxAttrKind::ShouldFail => attr_name!(ShouldFail),
            FluxAttrKind::ExternSpec => attr_name!(ExternSpec),
            FluxAttrKind::DetachedSpecs(_) => attr_name!(DetachedSpecs),
            FluxAttrKind::NoPanic => attr_name!(NoPanic),
            FluxAttrKind::NoPanicIf(_) => attr_name!(NoPanicIf),
            FluxAttrKind::AssumeParametric(_) => attr_name!(AssumeParametric),
            FluxAttrKind::NoSuggestions => attr_name!(NoSuggestions),
        }
    }
}

#[derive(Debug)]
struct AttrMapValue {
    setting: Symbol,
    span: Span,
}

#[derive(Debug)]
struct AttrMap {
    map: HashMap<String, AttrMapValue>,
}

macro_rules! try_read_setting {
    ($self:expr, $setting:ident, $type:ident, $cfg:expr) => {{
        let val =
            if let Some(AttrMapValue { setting, span }) = $self.map.remove(stringify!($setting)) {
                let parse_result = setting.as_str().parse::<$type>();
                if let Ok(val) = parse_result {
                    Some(val)
                } else {
                    return Err(errors::AttrMapErr {
                        span,
                        message: format!(
                            "incorrect type in value for setting `{}`, expected {}",
                            stringify!($setting),
                            stringify!($type)
                        ),
                    });
                }
            } else {
                None
            };
        $cfg.$setting = val;
    }};
}

type AttrMapErr<T = ()> = std::result::Result<T, errors::AttrMapErr>;

impl AttrMap {
    fn parse(attr_item: &rustc_attr_ir::AttrItem) -> AttrMapErr<Self> {
        let mut map = Self { map: HashMap::new() };
        let err = || {
            Err(errors::AttrMapErr {
                span: attr_item_inner_span(attr_item),
                message: "bad syntax".to_string(),
            })
        };
        let rustc_attr_ir::AttrArgs::Delimited(d) = &attr_item.args else { return err() };
        let Some(items) = MetaItemKind::list_from_tokens(d.tokens.clone()) else { return err() };
        for item in items {
            map.parse_entry(&item)?;
        }
        Ok(map)
    }

    fn parse_entry(&mut self, nested_item: &MetaItemInner) -> AttrMapErr {
        match nested_item {
            MetaItemInner::MetaItem(item) => {
                let name = item.name().map(|sym| sym.to_ident_string());
                let span = item.span;
                if let Some(name) = name {
                    if self.map.contains_key(&name) {
                        return Err(errors::AttrMapErr {
                            span,
                            message: format!("duplicated key `{name}`"),
                        });
                    }

                    // A bare setting name, e.g. `allow_parametricity`, is sugar for `name = true`
                    let setting = if item.is_word() {
                        rustc_span::kw::True
                    } else {
                        // TODO: support types of values other than strings
                        item.name_value_literal()
                            .ok_or_else(|| {
                                errors::AttrMapErr {
                                    span,
                                    message: "unsupported value".to_string(),
                                }
                            })?
                            .symbol
                    };

                    let setting = AttrMapValue { setting, span: item.span };
                    self.map.insert(name, setting);
                    return Ok(());
                }
                Err(errors::AttrMapErr { span, message: "bad setting name".to_string() })
            }
            MetaItemInner::Lit(_) => {
                Err(errors::AttrMapErr {
                    span: nested_item.span(),
                    message: "unsupported item".to_string(),
                })
            }
        }
    }

    fn try_into_infer_opts(&mut self) -> AttrMapErr<PartialInferOpts> {
        let mut infer_opts = PartialInferOpts::default();
        try_read_setting!(self, allow_uninterpreted_cast, bool, infer_opts);
        try_read_setting!(self, allow_parametricity, bool, infer_opts);
        try_read_setting!(self, check_overflow, OverflowMode, infer_opts);
        try_read_setting!(self, allow_raw_deref, RawDerefMode, infer_opts);
        try_read_setting!(self, scrape_quals, bool, infer_opts);
        try_read_setting!(self, solver, SmtSolver, infer_opts);
        try_read_setting!(self, uif_ops, UifOps, infer_opts);

        if let Some((name, setting)) = self.map.iter().next() {
            return Err(errors::AttrMapErr {
                span: setting.span,
                message: format!("invalid crate cfg keyword `{name}`"),
            });
        }

        Ok(infer_opts)
    }
}

/// Returns the span of an attribute without `#[` and `]`
fn attr_item_inner_span(attr_item: &rustc_attr_ir::AttrItem) -> Span {
    attr_args_span(&attr_item.args)
        .map_or(attr_item.path.span, |args_span| attr_item.path.span.to(args_span))
}

fn attr_args_span(attr_args: &rustc_attr_ir::AttrArgs) -> Option<Span> {
    match attr_args {
        rustc_attr_ir::AttrArgs::Empty => None,
        rustc_attr_ir::AttrArgs::Delimited(args) => Some(args.dspan.entire()),
        rustc_attr_ir::AttrArgs::Eq { eq_span, expr } => Some(eq_span.to(expr.span)),
    }
}

mod errors {
    use flux_errors::E0999;
    use flux_macros::{Diagnostic, msg};
    use flux_syntax::surface::ExprPath;
    use itertools::Itertools;
    use rustc_errors::{Diag, DiagCtxtHandle, Diagnostic, Level};
    use rustc_hir::def_id::DefId;
    use rustc_middle::ty::TyCtxt;
    use rustc_span::{Span, Symbol, symbol::Ident};

    #[derive(Diagnostic)]
    #[diag("`no_panic_if` attribute requires a `sig` annotation on the same item", code = E0999)]
    pub(super) struct NoPanicIfWithoutSig {
        #[primary_span]
        pub span: Span,
    }

    #[derive(Diagnostic)]
    #[diag("duplicated attribute `{$name}`", code = E0999)]
    pub(super) struct DuplicatedAttr {
        #[primary_span]
        pub span: Span,
        pub name: &'static str,
    }

    #[derive(Diagnostic)]
    #[diag("invalid flux attribute", code = E0999)]
    pub(super) struct InvalidAttr {
        #[primary_span]
        pub span: Span,
    }

    #[derive(Diagnostic)]
    #[diag("invalid attribute: {$message}", code = E0999)]
    pub(super) struct AttrMapErr {
        #[primary_span]
        pub span: Span,
        pub message: String,
    }

    #[derive(Diagnostic)]
    #[diag("unresolved {$thing} `{$ident}`", code = E0999)]
    pub(super) struct UnresolvedSpecification {
        #[primary_span]
        pub span: Span,
        pub ident: Ident,
        pub thing: String,
    }

    impl UnresolvedSpecification {
        pub(super) fn new(path: &ExprPath, thing: &str) -> Self {
            let span = path.span;
            let ident = path
                .segments
                .last()
                .map_or_else(|| Ident::with_dummy_span(Symbol::intern("")), |seg| seg.ident);
            Self { span, ident, thing: thing.to_string() }
        }
    }

    #[derive(Diagnostic)]
    #[diag("multiple specifications for `{$name}`", code = E0999)]
    pub(super) struct MultipleSpecifications {
        #[primary_span]
        pub span: Span,
        pub name: Symbol,
    }

    pub(super) struct SyntaxErr(flux_syntax::ParseError);

    impl From<flux_syntax::ParseError> for SyntaxErr {
        fn from(err: flux_syntax::ParseError) -> Self {
            SyntaxErr(err)
        }
    }

    impl<'sess> Diagnostic<'sess> for SyntaxErr {
        fn into_diag(self, dcx: DiagCtxtHandle<'sess>, level: Level) -> Diag<'sess> {
            use flux_syntax::ParseErrorKind;
            let mut diag = Diag::new(dcx, level, msg!("syntax error"));
            diag.code(E0999).span(self.0.span).span_label(
                self.0.span,
                match &self.0.kind {
                    ParseErrorKind::UnexpectedEof => "unexpected end of input".to_string(),
                    ParseErrorKind::UnexpectedToken { expected } => {
                        match &expected[..] {
                            [] => "unexpected token".to_string(),
                            [a] => format!("unexpected token, expected `{a}`"),
                            [a, b] => format!("unexpected token, expected `{a}` or `{b}`"),
                            [prefix @ .., last] => {
                                format!(
                                    "unexpected token, expected one of {}, or `{last}`",
                                    prefix
                                        .iter()
                                        .format_with(", ", |it, f| f(&format_args!("`{it}`")))
                                )
                            }
                        }
                    }
                    ParseErrorKind::CannotBeChained => "operator cannot be chained".to_string(),
                    ParseErrorKind::InvalidBinding => {
                        "identifier must be a mutable reference".to_string()
                    }
                    ParseErrorKind::InvalidSort => {
                        "property parameter sort is inherited from the primitive operator"
                            .to_string()
                    }
                    ParseErrorKind::InvalidDetachedSpec => {
                        "detached spec requires an identifier name".to_string()
                    }
                },
            );
            diag
        }
    }

    #[derive(Diagnostic)]
    #[diag("specifications on mutable statics are not yet supported", code = E0999)]
    pub(super) struct MutableStaticSpec {
        #[primary_span]
        span: Span,
    }

    impl MutableStaticSpec {
        pub(super) fn new(span: Span) -> Self {
            Self { span }
        }
    }

    #[derive(Diagnostic)]
    #[diag("opaque struct can't have refined fields", code = E0999)]
    pub(super) struct AttrOnOpaque {
        #[primary_span]
        span: Span,
        #[label("this field has a refinement type annotation")]
        field_span: Span,
    }

    impl AttrOnOpaque {
        pub(super) fn new(span: Span, field: &rustc_hir::FieldDef) -> Self {
            let field_span = field.ident.span;
            Self { span, field_span }
        }
    }

    #[derive(Diagnostic)]
    #[diag("reflected enum with `refined_by` annotation", code = E0999)]
    pub(super) struct ReflectedEnumWithRefinedBy {
        #[primary_span]
        #[label("this enum can either be `reflected` or have a `refined_by` but not both")]
        span: Span,
    }
    impl ReflectedEnumWithRefinedBy {
        pub(super) fn new(span: Span) -> Self {
            Self { span }
        }
    }

    #[derive(Diagnostic)]
    #[diag("missing variant annotation", code = E0999)]
    #[note("all variants in a refined enum must be annotated")]
    pub(super) struct MissingVariant {
        #[primary_span]
        #[label("this variant doesn't have a refinement annotation")]
        span: Span,
    }

    impl MissingVariant {
        pub(super) fn new(span: Span) -> Self {
            Self { span }
        }
    }

    #[derive(Diagnostic)]
    #[diag("name in {$def_descr} spec doesn't match item's name", code = E0999)]
    pub(super) struct MismatchedSpecName {
        #[primary_span]
        #[label("must be `{$item_ident}`")]
        span: Span,
        #[label("{$def_descr} defined here")]
        item_ident_span: Span,
        item_ident: Ident,
        def_descr: &'static str,
    }

    impl MismatchedSpecName {
        pub(super) fn new(tcx: TyCtxt, ident: Ident, def_id: DefId) -> Self {
            let def_descr = tcx.def_descr(def_id);
            let item_ident = tcx.opt_item_ident(def_id).unwrap();
            Self { span: ident.span, item_ident_span: item_ident.span, item_ident, def_descr }
        }
    }
}
