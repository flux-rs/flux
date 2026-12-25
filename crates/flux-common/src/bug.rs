use std::{
    cell::{Cell, RefCell},
    fmt,
    panic::{self, AssertUnwindSafe, Location, UnwindSafe},
    sync::Mutex,
};

use flux_config as config;
use rustc_errors::{Applicability, ExplicitBug, MultiSpan};
use rustc_hir::{def::DefKind, def_id::LocalDefId};
use rustc_middle::ty::{TyCtxt, tls};
use rustc_span::{ErrorGuaranteed, Span};

// The driver handles the escaping panic on a different thread from the checker.
static CRASH: Mutex<Option<config::CrashLocation>> = Mutex::new(None);

pub fn take_crash() -> Option<config::CrashLocation> {
    CRASH.lock().ok()?.take()
}

thread_local! {
    static ICE_SPAN: Cell<Option<Span>> = const { Cell::new(None) };
    static CHECKING: RefCell<Vec<LocalDefId>> = const { RefCell::new(Vec::new()) };
    static TRACKED_SPAN: Cell<Option<Span>> = const { Cell::new(None) };
}

/// Keep the active portion of the FLUX checking trace. A completed check
/// cannot be responsible for a later panic in another function.
pub fn trace_check<R>(
    tcx: TyCtxt,
    id: LocalDefId,
    hint: config::TrustHint,
    check: impl FnOnce() -> R,
) -> R {
    if std::env::var_os(config::FLUX_CRASH_MARKER).is_none() {
        return check();
    }
    CHECKING.with_borrow_mut(|stack| stack.push(id));
    let result = panic::catch_unwind(AssertUnwindSafe(check));
    if let Err(payload) = &result
        && !payload.is::<rustc_span::fatal_error::FatalErrorMarker>()
    {
        let diagnostic = ICE_SPAN.take();
        if let Ok(mut crash) = CRASH.lock()
            && crash.is_none()
        {
            *crash = CHECKING.with_borrow(|stack| locate_crash(tcx, stack, diagnostic, hint));
        }
    }
    CHECKING.with_borrow_mut(|stack| stack.pop());
    result.unwrap_or_else(|payload| panic::resume_unwind(payload))
}

fn locate_crash(
    tcx: TyCtxt,
    stack: &[LocalDefId],
    diagnostic: Option<Span>,
    hint: config::TrustHint,
) -> Option<config::CrashLocation> {
    // Like Beaker thaw, prefer the function enclosing the ICE span, then
    // walk the pre-panic trace backwards for a usable local definition.
    let enclosing = diagnostic.filter(|span| !span.is_dummy()).and_then(|span| {
        tcx.hir_body_owners()
            .filter(|&id| matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn))
            .filter_map(|id| {
                let body = tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(id));
                body.contains(span).then_some((body.hi() - body.lo(), id))
            })
            .min_by_key(|(size, _)| *size)
            .map(|(_, id)| id)
    });
    let mut hint = Some(hint);
    let sm = tcx.sess.source_map();
    enclosing
        .into_iter()
        .chain(stack.iter().rev().copied())
        .find_map(|id| {
            let span = tcx.def_span(id);
            let (source, line, column, _, _) = sm.span_to_location_info(span);
            let source = source?;
            if span.from_expansion() || !matches!(source.name, rustc_span::FileName::Real(_)) {
                return None;
            }
            // Only suggest skipping the body that was actively being checked.
            let trust_hint = hint.take().filter(|_| stack.last() == Some(&id));
            if matches!(trust_hint, Some(config::TrustHint::Add)) {
                suggest_trust(tcx, id, span);
            }
            Some(config::CrashLocation {
                function: tcx.def_path_str(id),
                file: sm.filename_for_diagnostics(&source.name).to_string(),
                line,
                column,
                trust_hint,
            })
        })
}

// Cargo fix consumes driver diagnostics before cargo-flux reads the marker.
// Insert at the start of the item so visibility and qualifiers stay intact.
fn suggest_trust(tcx: TyCtxt, id: LocalDefId, span: Span) {
    let mut diag = tcx
        .dcx()
        .struct_span_err(span, format!("Flux crashed while checking `{}`", tcx.def_path_str(id)));
    let indent = tcx
        .sess
        .source_map()
        .indentation_before(span)
        .unwrap_or_default();
    diag.span_suggestion(
        span.shrink_to_lo(),
        "skip verification of this function to work around the crash",
        format!("{}\n{indent}", config::CRASH_WORKAROUND),
        Applicability::MachineApplicable,
    );
    diag.emit();
}

pub fn track_span<R>(span: Span, f: impl FnOnce() -> R) -> R {
    TRACKED_SPAN.with(|cell| {
        if span.is_dummy() {
            return f();
        }
        let old = cell.replace(Some(span));
        let r = f();
        cell.set(old);
        r
    })
}

#[macro_export]
macro_rules! tracked_span_dbg_assert_eq {
    ($($arg:tt)*) => {
        if core::cfg!(debug_assertions) {
            $crate::tracked_span_assert_eq!($($arg)*);
        }
    };
}

#[macro_export]
macro_rules! tracked_span_assert_eq {
    ($left:expr, $right:expr $(,)?) => {
        match (&$left, &$right) {
            (left_val, right_val) => {
                if !(*left_val == *right_val) {
                    $crate::tracked_span_bug!(
                        "assertion `left == right` failed\n  left: {left_val:?}\n right: {right_val:?}"
                    )
                }
            }
        }
    };
}

#[macro_export]
macro_rules! tracked_span_bug {
    () => ( $crate::tracked_span_bug!("impossible case reached") );
    ($msg:expr) => ({ $crate::bug::tracked_span_bug_fmt(::std::format_args!($msg)) });
    ($msg:expr,) => ({ $crate::tracked_span_bug!($msg) });
    ($fmt:expr, $($arg:tt)+) => ({
        $crate::bug::tracked_span_bug_fmt(::std::format_args!($fmt, $($arg)+))
    });
}

#[macro_export]
macro_rules! bug {
    () => ( $crate::bug!("impossible case reached") );
    ($msg:expr) => ({ $crate::bug::bug_fmt(::std::format_args!($msg)) });
    ($msg:expr,) => ({ $crate::bug!($msg) });
    ($fmt:expr, $($arg:tt)+) => ({
        $crate::bug::bug_fmt(::std::format_args!($fmt, $($arg)+))
    });
}

#[macro_export]
macro_rules! span_bug {
    ($span:expr, $msg:expr) => ({ $crate::bug::span_bug_fmt($span, ::std::format_args!($msg)) });
    ($span:expr, $msg:expr,) => ({ $crate::span_bug!($span, $msg) });
    ($span:expr, $fmt:expr, $($arg:tt)+) => ({
        $crate::bug::span_bug_fmt($span, ::std::format_args!($fmt, $($arg)+))
    });
}

#[track_caller]
pub fn bug_fmt(args: fmt::Arguments<'_>) -> ! {
    opt_span_bug_fmt(None::<Span>, args, Location::caller());
}

#[track_caller]
pub fn span_bug_fmt<S: Into<MultiSpan>>(span: S, args: fmt::Arguments<'_>) -> ! {
    opt_span_bug_fmt(Some(span), args, Location::caller());
}

#[track_caller]
pub fn tracked_span_bug_fmt(args: fmt::Arguments<'_>) -> ! {
    let location = Location::caller();
    opt_span_bug_fmt(TRACKED_SPAN.get(), args, location);
}

#[track_caller]
fn opt_span_bug_fmt<S: Into<MultiSpan>>(
    span: Option<S>,
    args: fmt::Arguments<'_>,
    location: &'static Location<'static>,
) -> ! {
    tls::with_opt(
        #[track_caller]
        move |tcx| {
            let msg = format!("{location}: {args}");
            match (tcx, span) {
                (Some(tcx), Some(span)) => {
                    let span = span.into();
                    ICE_SPAN.set(span.primary_span());
                    tcx.dcx().span_bug(span, msg)
                }
                (Some(tcx), None) => tcx.dcx().bug(msg),
                (None, _) => std::panic::panic_any(msg),
            }
        },
    )
}

pub fn catch_bugs<R>(msg: &str, f: impl FnOnce() -> R + UnwindSafe) -> Result<R, ErrorGuaranteed> {
    if config::catch_bugs() {
        match std::panic::catch_unwind(f) {
            Ok(v) => Ok(v),
            Err(payload) => {
                tls::with_opt(move |tcx| {
                    let Some(tcx) = tcx else { std::panic::resume_unwind(payload) };

                    if payload.is::<ExplicitBug>() {
                        ICE_SPAN.set(None);
                        take_crash();
                        eprintln!("note: bug caught [{msg}]\n");
                        Err(tcx.dcx().delayed_bug("bug wasn't reported"))
                    } else {
                        eprintln!("note: uncaught panic [{msg}]\n");
                        std::panic::resume_unwind(payload)
                    }
                })
            }
        }
    } else {
        Ok(f())
    }
}
