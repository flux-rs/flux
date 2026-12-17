//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rmat.rs"]
mod rmat;

use rmat::RMat;

fn unb1(m: usize, n: usize, a: &RMat<f32>) -> bool {
    let mut j = 1;
    while j < n - 1 {
        if *a.get(0, j) < 0.0 {
            let mut i = 1;
            while i < m && *a.get(i, j) < 0.0 {
                i += 1;
            }
            if i == m {
                return true;
            }
        }
        j += 1;
    }
    false
}
