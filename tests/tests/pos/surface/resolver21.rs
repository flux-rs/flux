//! The path of a glob import can mention a module declared after the import.
#![allow(dead_code)]

use m::*;

mod m {
    pub type Sz = usize;
}

#[flux::refined_by(n: int)]
pub struct H {
    #[flux::field(Sz[n])]
    pub x: Sz,
}

// The first segment is itself brought into scope by a later glob.
mod through_glob {
    use inner::*;
    use outer::*;

    mod outer {
        pub mod inner {
            #[flux::refined_by(n: int)]
            pub struct S {
                #[flux::field(i32[n])]
                pub val: i32,
            }
        }
    }

    #[flux::sig(fn(x: S[1]) -> i32[1])]
    fn test(x: S) -> i32 {
        x.val
    }
}

// `x` is the module declared below and not the one from the glob, so `S` is indexed by an `int`.
mod shadowed_module {
    use a::*;
    use x::*;

    mod a {
        pub mod x {
            #[flux::refined_by(b: bool)]
            pub struct S {
                #[flux::field(bool[b])]
                pub flag: bool,
            }
        }
    }

    mod x {
        #[flux::refined_by(n: int)]
        pub struct S {
            #[flux::field(i32[n])]
            pub val: i32,
        }
    }

    #[flux::sig(fn(x: S[1]) -> i32[1])]
    fn test(x: S) -> i32 {
        x.val
    }
}

fn block() {
    use m::*;

    mod m {
        pub type T = i32;
    }

    #[flux::sig(fn(x: T[0]) -> i32[0])]
    fn test(x: T) -> i32 {
        x
    }
}
