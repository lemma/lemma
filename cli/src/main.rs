fn main() -> std::process::ExitCode {
    std::panic::set_hook(Box::new(|info| {
        lemma_cli::output::note(format_args!("lemma aborted: {info}"));
        std::process::abort();
    }));
    lemma_cli::run()
}
