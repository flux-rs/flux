//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

fn fft_test(np: usize) {
    let half = np / 2;
    let _last = half - 1;
    let mut px = RVec::from_elem_n(0.0f32, np + 1);
    *px.get_mut(1) = 0.5;
    *px.get_mut(half + 1) = -0.5;
}
