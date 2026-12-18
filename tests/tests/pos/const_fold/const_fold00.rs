#[flux::spec(fn() -> i32[-7 / 2])]
pub fn div_neg_dividend() -> i32 {
    -4
}

#[flux::spec(fn() -> i32[-7 / -2])]
pub fn div_neg_both() -> i32 {
    4
}

#[flux::spec(fn() -> i32[7 / -2])]
pub fn div_neg_divisor() -> i32 {
    -3
}

#[flux::spec(fn() -> i32[-7 % 2])]
pub fn mod_neg_dividend() -> i32 {
    1
}

#[flux::spec(fn() -> i32[-7 % -2])]
pub fn mod_neg_both() -> i32 {
    1
}

#[flux::spec(fn() -> i32[7 % -2])]
pub fn mod_neg_divisor() -> i32 {
    1
}

#[flux::spec(fn() -> i32[-7 * 3])]
pub fn mul_neg() -> i32 {
    -21
}
