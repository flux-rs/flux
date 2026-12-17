//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rmat.rs"]
mod rmat;

use rmat::RMat;

fn init_ratio_i(m: usize, a: &RMat<f32>, j: usize) -> usize {
    let mut i = 1;
    while i < m {
        if *a.get(i, j) > 0.0 {
            return i;
        }
        i += 1;
    }
    panic!()
}

#[flux::no_suggestions]
#[flux::sig(fn(m: usize, n: usize, &RMat<f32>[m, n], usize{v: v < n}) -> usize{v: v < m})]
fn pivot(m: usize, _n: usize, a: &RMat<f32>, j: usize) -> usize {
    init_ratio_i(m, a, j)
}
