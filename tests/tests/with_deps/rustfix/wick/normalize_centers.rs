//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

#[flux::sig(fn(n: usize, usize, &mut RVec<RVec<f32>[n]>[@rows], &RVec<usize>))]
fn normalize_centers(n: usize, k: usize, cs: &mut RVec<RVec<f32>>, weights: &RVec<usize>) {
    let mut i = 0;
    while i < k {
        let row = cs.get_mut(i);
        let mut j = 0;
        while j < n {
            *row.get_mut(j) /= weights[i] as f32;
            j += 1;
        }
        i += 1;
    }
}
