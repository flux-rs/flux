pub trait W {}

pub trait Get<T> {
    fn get(&self) -> T;
}

pub trait Q {
    type Assoc;
    fn f(&self) -> Self::Assoc;
}

impl<'a> Q for dyn W + 'a {
    type Assoc = u32;
    fn f(&self) -> u32 {
        0
    }
}

impl<'a, T> Q for dyn Get<T> + 'a {
    type Assoc = T;
    fn f(&self) -> T {
        self.get()
    }
}

impl<'a, T> Q for dyn Iterator<Item = T> + 'a {
    type Assoc = Option<T>;
    fn f(&self) -> Option<T> {
        None
    }
}

pub fn test_method<'a>(x: &(dyn W + 'a)) -> u32 {
    x.f()
}

pub fn test_trait_arg(x: <dyn Get<i32> as Q>::Assoc) -> i32 {
    x
}

pub fn test_projection_term(x: <dyn Iterator<Item = i32> as Q>::Assoc) -> Option<i32> {
    x
}
