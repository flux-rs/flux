use std::{error::Error, fmt};

#[derive(Debug)]
pub struct E;

impl fmt::Display for E {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("e")
    }
}

impl Error for E {}

pub fn boxed() -> Box<dyn Error + Send + Sync> {
    Box::new(E)
}

pub fn drop_markers(e: Box<dyn Error + Send + Sync>) -> Box<dyn Error> {
    e
}
