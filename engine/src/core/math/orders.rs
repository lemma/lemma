//! Orders.

/// How two values of one ordered kind compare.
#[derive(Clone, Copy)]
pub enum Order {
    Less,
    Equal,
    Greater,
}

pub fn is_less(order: Order) -> bool {
    match order {
        Order::Less => true,
        Order::Equal => false,
        Order::Greater => false,
    }
}

pub fn is_greater(order: Order) -> bool {
    match order {
        Order::Less => false,
        Order::Equal => false,
        Order::Greater => true,
    }
}

pub fn compare_words(a: u32, b: u32) -> Order {
    if a < b {
        Order::Less
    } else if a == b {
        Order::Equal
    } else {
        Order::Greater
    }
}
