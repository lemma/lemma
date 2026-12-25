fn main() -> std::process::ExitCode {
    std::panic::set_hook(Box::new(|info| {
        lemma_cli::output::note(format_args!("lemma aborted: {info}"));
        std::process::abort();
    }));
    let mut command = lemma_cli::command();
    let matches = command.get_matches_mut();
    lemma_cli::dispatch(&mut command, matches)
}
