//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

fn dot_product(a: &RVec<f64>, b: &RVec<f64>) -> f64 {
    let mut sum = 0.0;
    let mut i = a.len();
    while i > 0 {
        i -= 1;
        sum += a[i] * b[i];
    }
    sum
}
