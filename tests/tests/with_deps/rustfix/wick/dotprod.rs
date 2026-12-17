//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

fn dotprod(v1: &RVec<i32>, v2: RVec<i32>) -> i32 {
    let mut sum = 0;
    let mut i = 0;
    while i < v1.len() {
        sum += v1[i] * v2[i];
        i += 1;
    }
    sum
}
