#![feature(register_tool)]
#![register_tool(lint)]

#[flux::sig(fn(x: u32) -> u32[x])]
pub fn f(x: u32) -> u32 {
    x
}
