//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rmat.rs"]
mod rmat;

use rmat::RMat;

fn is_neg(a: &RMat<f32>, n: usize) -> bool {
    let mut j = 1;
    while j < n - 1 {
        if *a.get(0, j) < 0.0 {
            return true;
        }
        j += 1;
    }
    false
}
