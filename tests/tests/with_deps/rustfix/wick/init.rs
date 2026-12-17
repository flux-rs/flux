//@run-rustfix
//@normalize-stderr-test: "(?s).*" -> ""
//@rustfix-only-machine-applicable
//@compile-flags: -Fsuggestions=true -Ffix-suggestions

#[flux::no_suggestions]
#[path = "../../../lib/rvec.rs"]
mod rvec;

use rvec::RVec;

fn init<T, F: FnMut(usize) -> T>(n: usize, mut f: F) -> RVec<T> {
    let mut result = RVec::new();
    let mut i = 0;
    while i < n {
        result.push(f(i));
        i += 1;
    }
    result
}

#[flux::no_suggestions]
#[flux::sig(fn(n: usize) -> RVec<usize>[n])]
fn indices(n: usize) -> RVec<usize> {
    init(n, |i| i)
}
