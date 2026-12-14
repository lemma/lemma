// Keep the fixture and its assertions together until the named interface is available.
macro_rules! unavailable {
    ($capability:literal; #[test] fn $name:ident() $(-> $result:ty)? $body:block) => {
        #[test]
        fn $name() {
            panic!("Missing engine capability: {}", $capability);
        }
    };
    (fixtures; $($items:tt)*) => {};
}
