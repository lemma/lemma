//! What is done with vectors.

/// The vector with one more element.
pub fn pushed<T>(mut vector: Vec<T>, element: T) -> Vec<T> {
    vector.push(element);
    vector
}
