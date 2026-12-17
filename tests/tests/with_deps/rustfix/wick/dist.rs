//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

fn dist(x: &RVec<f32>, y: &RVec<f32>) -> f32 {
    let mut sum = 0.0;
    let mut i = 0;
    while i < x.len() {
        let d = x[i] - y[i];
        sum += d * d;
        i += 1;
    }
    sum
}
