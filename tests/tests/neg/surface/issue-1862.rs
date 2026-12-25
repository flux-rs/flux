// The result of a bitwise operation is only known to be non-negative for unsigned types, and `<<`
// must not get an upper bound because the same uninterpreted function is used for all types.

#![flux::opts(check_overflow = "strict")]

#[flux::spec(fn(x: i32{x >= 0}))]
fn non_negative(_x: i32) {}

#[flux::spec(fn(x: u32{x <= 255}))]
fn fits_u8(_x: u32) {}

pub fn signed(x: i32, y: i32) {
    non_negative(x & y); //~ ERROR refinement type
    non_negative(x | y); //~ ERROR refinement type
    non_negative(x ^ y); //~ ERROR refinement type
    non_negative(x << y); //~ ERROR refinement type
    non_negative(x >> y); //~ ERROR refinement type
}

pub fn widened(x: u8) {
    let _narrow = x << 4;
    let wide = (x as u32) << 4;
    fits_u8(wide); //~ ERROR refinement type
}
