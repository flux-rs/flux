//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

fn kmp_table(p: &RVec<u8>) -> RVec<usize> {
    RVec::from_elem_n(0, p.len())
}

#[flux::no_suggestions]
fn search(p: &RVec<u8>) {
    let table = kmp_table(p);
    if p.len() >= 2 {
        let _ = table[p.len() - 2];
    }
}
