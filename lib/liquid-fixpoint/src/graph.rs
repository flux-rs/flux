use std::hash::Hash;

use itertools::Itertools;
use rustc_data_structures::fx::{FxIndexMap, FxIndexSet};

use crate::{DataDecl, Sort, SortCtor, Types};

fn dfs_finish_order<'a, T: Hash + Eq + Clone>(
    node: &'a T,
    graph: &'a FxIndexMap<T, Vec<T>>,
    visited: &mut FxIndexSet<T>,
    order: &mut Vec<T>,
) {
    if visited.contains(node) {
        return;
    }

    visited.insert(node.clone());

    if let Some(neighbors) = graph.get(node) {
        for neighbor in neighbors {
            dfs_finish_order::<T>(neighbor, graph, visited, order);
        }
    }

    order.push(node.clone());
}

fn reverse_graph<T: Hash + Eq + Clone>(graph: &FxIndexMap<T, Vec<T>>) -> FxIndexMap<T, Vec<T>> {
    let mut reversed = FxIndexMap::default();

    for (node, neighbors) in graph {
        for neighbor in neighbors {
            reversed
                .entry(neighbor.clone())
                .or_insert_with(Vec::new)
                .push(node.clone());
        }
    }

    for node in graph.keys() {
        reversed.entry(node.clone()).or_insert_with(Vec::new);
    }

    reversed
}

fn dfs_collect_scc<'a, T: Hash + Eq + Clone>(
    node: &'a T,
    graph: &'a FxIndexMap<T, Vec<T>>,
    visited: &mut FxIndexSet<T>,
    scc: &mut Vec<T>,
) {
    if visited.contains(node) {
        return;
    }

    visited.insert(node.clone());
    scc.push(node.clone());

    if let Some(neighbors) = graph.get(node) {
        for neighbor in neighbors {
            dfs_collect_scc::<T>(neighbor, graph, visited, scc);
        }
    }
}

fn find_sccs<T: Hash + Eq + Clone>(graph: &FxIndexMap<T, Vec<T>>) -> Vec<Vec<T>> {
    let mut visited = FxIndexSet::default();
    let mut order = Vec::new();

    // First pass: original graph
    for node in graph.keys() {
        if !visited.contains(node) {
            dfs_finish_order::<T>(node, graph, &mut visited, &mut order);
        }
    }

    let reversed = reverse_graph::<T>(graph);
    visited.clear();
    let mut sccs = Vec::new();

    // Second pass: reversed graph in reverse finishing order
    while let Some(node) = order.pop() {
        if !visited.contains(&node) {
            let mut scc = Vec::new();
            dfs_collect_scc::<T>(&node, &reversed, &mut visited, &mut scc);
            sccs.push(scc);
        }
    }

    sccs
}

fn topological_sort_sccs<T: Hash + Eq + Clone>(graph: &FxIndexMap<T, Vec<T>>) -> Vec<Vec<T>> {
    let sccs = find_sccs::<T>(graph);

    // Map each node to its SCC index
    let mut node_to_scc = FxIndexMap::default();
    for (i, scc) in sccs.iter().enumerate() {
        for node in scc {
            node_to_scc.insert(node.clone(), i);
        }
    }

    // Build condensed graph (DAG of SCCs)
    let mut condensed_graph: FxIndexMap<usize, FxIndexSet<usize>> = FxIndexMap::default();
    for (node, neighbors) in graph {
        let &from = node_to_scc.get(node).unwrap();
        for neighbor in neighbors {
            let &to = node_to_scc.get(neighbor).unwrap();
            if from != to {
                condensed_graph.entry(from).or_default().insert(to);
            }
        }
    }

    // Perform topological sort on SCC graph using DFS
    fn dfs_topo(
        node: usize,
        graph: &FxIndexMap<usize, FxIndexSet<usize>>,
        visited: &mut FxIndexSet<usize>,
        result: &mut Vec<usize>,
    ) {
        if visited.contains(&node) {
            return;
        }

        visited.insert(node);

        if let Some(neighbors) = graph.get(&node) {
            for &neighbor in neighbors {
                dfs_topo(neighbor, graph, visited, result);
            }
        }

        result.push(node);
    }

    let mut visited = FxIndexSet::default();
    let mut result = Vec::new();

    for i in 0..sccs.len() {
        if !visited.contains(&i) {
            dfs_topo(i, &condensed_graph, &mut visited, &mut result);
        }
    }

    result.reverse(); // topological order
    result.into_iter().map(|i| sccs[i].clone()).collect()
}

pub(crate) fn topo_sort_data_declarations<T: Types>(
    datatype_decls: Vec<DataDecl<T>>,
) -> Vec<DataDecl<T>> {
    let mut datatype_dependencies: FxIndexMap<T::Sort, Vec<T::Sort>> = FxIndexMap::default();
    for datatype_decl in &datatype_decls {
        datatype_dependencies.insert(datatype_decl.name.clone(), vec![]);
    }
    let mut data_decls_by_name = FxIndexMap::default();
    for datatype_decl in datatype_decls {
        for data_constructor in &datatype_decl.ctors {
            for accessor in &data_constructor.fields {
                if let Sort::App(ctor, _) = &accessor.sort
                    && let SortCtor::Data(data_ctor) = &ctor
                    // We skip undeclared opaque sorts, which are currently
                    // encoded as Int.
                    && datatype_dependencies.contains_key(data_ctor)
                {
                    datatype_dependencies
                        .get_mut(&datatype_decl.name)
                        .unwrap()
                        .push(data_ctor.clone());
                }
            }
        }
        data_decls_by_name.insert(datatype_decl.name.clone(), datatype_decl);
    }
    topological_sort_sccs(&datatype_dependencies)
        .into_iter()
        .flatten()
        .rev()
        .map(|datatype_decl_name| {
            data_decls_by_name
                .shift_remove(&datatype_decl_name)
                .unwrap()
        })
        .collect_vec()
}
