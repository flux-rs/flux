//! Regression test for https://github.com/flux-rs/flux/issues/1862
//!
//! Bitwise operations are uninterpreted on `int`, but the result must still be known to be
//! non-negative for unsigned types.

#[flux::spec(fn(ls: usize, c: usize{ls <= c}))]
fn needs(_ls: usize, _c: usize) {}

#[flux::spec(fn(x: usize{x >= 0}))]
fn non_negative(_x: usize) {}

pub fn shift(input_pos: usize, n: usize) {
    let mut ls = input_pos;
    let mut cur = input_pos;
    loop {
        let mut nmc: usize = 1 << 6;
        let mut next_cur = cur;
        loop {
            let step = nmc / 64;
            nmc += 1;
            cur = next_cur;
            next_cur += step;
            if cur > n {
                return;
            }
            if cur % 3 == 0 {
                break;
            }
        }
        needs(ls, cur);
        cur += 4;
        ls = cur;
    }
}

pub fn all_ops(x: usize, y: usize) {
    non_negative(x & y);
    non_negative(x | y);
    non_negative(x ^ y);
    non_negative(x << y);
    non_negative(x >> y);
}
