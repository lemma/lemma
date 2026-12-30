use crate::{error_formatter, install, interactive, mcp, output, server};
use anyhow::Result;
use clap::{ArgMatches, Args, Command, CommandFactory, FromArgMatches, Parser, Subcommand};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

#[derive(Parser)]
#[command(name = "lemma")]
#[command(about = "A pure, declarative language for business rules.")]
#[command(
    long_about = "Lemma is a declarative programming language for business logic, expressed simply and clearly.\nThe CLI lets you evaluate rules from .lemma files, run Lemma as an HTTP server, or integrate with AI tools via MCP."
)]
#[command(version)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Args)]
pub(crate) struct ServerArgs {
    /// Workspace directory or `.lemma` file (default: current directory)
    #[arg(long, value_name = "PATH")]
    pub(crate) path: Option<PathBuf>,
    /// Host address to bind to
    #[arg(long, default_value = "127.0.0.1")]
    pub(crate) host: String,
    /// Port number to listen on
    #[arg(short, long, default_value = "8012")]
    pub(crate) port: u16,
    /// Watch workspace for .lemma file changes and reload automatically
    #[arg(short, long)]
    pub(crate) watch: bool,
    /// Enable explanation generation
    #[arg(long)]
    pub(crate) explain: bool,
    /// Wall-clock timeout for a single evaluation request, in second
    #[arg(long, default_value = "10", value_name = "SECONDS")]
    pub(crate) eval_timeout: u64,
    /// Largest request body, in bytes
    #[arg(long, default_value_t = crate::DEFAULT_MAX_REQUEST_BYTES, value_name = "BYTES")]
    pub(crate) max_request_bytes: usize,
    /// Allow cross-origin browser requests from any origin (permissive CORS).
    /// Off by default: cross-origin requests are denied.
    #[arg(long)]
    pub(crate) cors: bool,
}

#[derive(Subcommand)]
enum Commands {
    /// Run assertions in local test specs, including every effective version.
    Test {
        /// Limit execution to suites with this name.
        suite: Option<String>,
        /// Workspace directory or Lemma file.
        #[arg(long, default_value = ".")]
        path: PathBuf,
        /// Write a machine-readable report.
        #[arg(long)]
        json: bool,
    },
    /// Evaluate rules and display results
    ///
    /// Load a workspace (see `--path`), evaluate the specified spec, and display results.
    /// Omit now to use the current UTC time or pass now=2026-03-15 to fix the calculation date.
    ///
    /// Examples:
    ///   lemma evaluate calculator income=85000
    ///   lemma evaluate --path tax.lemma calculator now=2026-03-15 income=85000
    ///   lemma evaluate --path ./project calculator now=2026-03-15 income=85000
    ///   lemma evaluate @iso/countries alpha2 now=2026-03-15
    ///   cat order.json | lemma evaluate pricing - now=2026-03-15
    #[command(name = "evaluate", alias = "run", verbatim_doc_comment)]
    Evaluate {
        /// Enter an optional book (such as @org/pkg), a spec name and name=value inputs. Use - to read JSON from stdin.
        args: Vec<String>,
        /// Workspace directory or `.lemma` file (default: current directory)
        #[arg(long, value_name = "PATH")]
        path: Option<PathBuf>,
        /// Rules to evaluate (comma-separated), also below the spec by path (`staff.2.salary`); omit to evaluate all rules of the spec
        #[arg(long, value_name = "RULES")]
        rules: Option<String>,
        /// Include data and explanation trees (table) or explanation objects (json)
        #[arg(short = 'x', long)]
        explain: bool,
        /// Explain this many levels of rules. A rule marked `more` has steps that are left out: explain it with `--rules` and its path
        #[arg(long, value_name = "LEVELS")]
        explain_levels: Option<String>,
        /// Output results as JSON
        #[arg(long)]
        json: bool,
        /// Enable interactive mode for spec/rule/data selection
        #[arg(short = 'i', long)]
        interactive: bool,
        /// Select the spec version independently of now (e.g. 2026, 2026-03, 2026-03-04, 2026-03-04T10:30:00Z)
        #[arg(long)]
        effective: Option<String>,
    },
    /// Spec interface (data types, constraints, and rules)
    ///
    /// Examples:
    ///   lemma show --path tax.lemma
    ///   lemma show calculator
    ///   lemma show '@iso/countries' alpha2
    #[command(verbatim_doc_comment)]
    Show {
        /// Book qualifier (e.g. `@iso/countries`)
        book: Option<String>,
        /// Spec name
        spec: Option<String>,
        /// Workspace directory or `.lemma` file (default: current directory)
        #[arg(long, value_name = "PATH")]
        path: Option<PathBuf>,
        /// Effective datetime (e.g. 2026, 2026-03-04)
        #[arg(long)]
        effective: Option<String>,
        /// Output as JSON
        #[arg(long)]
        json: bool,
    },
    /// Loaded spec versions grouped by book
    ///
    /// Examples:
    ///   lemma specs
    ///   lemma specs --path ./project
    ///   lemma specs --all
    #[command(verbatim_doc_comment)]
    Specs {
        /// Workspace directory or `.lemma` file (default: current directory)
        #[arg(long, value_name = "PATH")]
        path: Option<PathBuf>,
        /// Output specs as JSON
        #[arg(long)]
        json: bool,
        /// Every loaded book (lemma stdlib, lemma_deps), without nested uses
        #[arg(short = 'a', long)]
        all: bool,
    },
    /// Install books from LemmaBase into lemma_deps/
    Install {
        /// Book to install (e.g. `@user/book`)
        book: Option<String>,
        /// Workspace directory or `.lemma` file (default: current directory)
        #[arg(long, value_name = "PATH")]
        path: Option<PathBuf>,
        /// Install all @... references in the workspace
        #[arg(short = 'a', long)]
        all: bool,
        /// Overwrite existing LemmaBase books when content has changed
        #[arg(short = 'f', long)]
        force: bool,
    },
    /// Format .lemma files and ```lemma fences in .md / .txt
    Format {
        /// Files or directories to format (default: current directory)
        #[arg(default_value = ".")]
        paths: Vec<PathBuf>,
        /// Check formatting without modifying files (exit 1 if any file would change)
        #[arg(long)]
        check: bool,
        /// Write formatted output to stdout instead of modifying files
        #[arg(long)]
        stdout: bool,
    },
    /// Start HTTP REST API server with auto-generated typed endpoints (default: localhost:8012)
    ///
    /// SIGINT/SIGTERM stop accepting new connections, drain in-flight requests
    /// up to `--eval-timeout`, then exit 0.
    ///
    /// Routes:
    ///   GET  /{spec}              — show spec interface (data, rules, this version's window)
    ///   POST /{spec}              — evaluate (JSON or form body; `?rules=a,b` limits rules)
    ///   GET  /                    — all loaded specs (as `lemma specs --all --json`)
    ///   GET  /docs                — interactive API documentation
    ///   GET  /openapi.json        — OpenAPI 3.1 specification
    ///   GET  /health              — health check
    #[command(verbatim_doc_comment)]
    Server {
        #[command(flatten)]
        args: ServerArgs,
    },
    /// Start MCP server for AI assistant integration (stdio by default; `--http` for Streamable HTTP)
    Mcp {
        /// Workspace directory or `.lemma` file (default: current directory)
        #[arg(long, value_name = "PATH")]
        path: Option<PathBuf>,
        /// Enable write tools: add_spec, update_spec, remove_spec, clear, install (read-only by default)
        #[arg(long)]
        write: bool,
        /// Wall-clock timeout for a single request, in second
        #[arg(long, default_value = "10", value_name = "SECONDS")]
        request_timeout: u64,
        /// Largest request, in bytes: a line on stdin, or a body with `--http`
        #[arg(long, default_value_t = crate::DEFAULT_MAX_REQUEST_BYTES, value_name = "BYTES")]
        max_request_bytes: usize,
        /// Serve Streamable HTTP (POST /mcp) instead of stdio
        #[arg(long)]
        http: bool,
        /// Host address to bind to (requires `--http`)
        #[arg(long, default_value = "127.0.0.1", requires = "http")]
        host: String,
        /// Port to listen on (requires `--http`; default 8013, not 8012 used by `lemma server`)
        #[arg(long, default_value = "8013", requires = "http")]
        port: u16,
        /// Allow cross-origin browser requests from any origin (requires `--http`)
        #[arg(long, requires = "http")]
        cors: bool,
    },
    /// Start Language Server Protocol server (stdio)
    Lsp,
}

/// Positional args for `lemma evaluate`: optional `[book]`, optional `[spec]`, optional `-` (stdin JSON), then `name=value` data.
/// Workspace root is always `--path` (default `.`), never a positional path.
struct EvaluateArgs {
    positionals: Vec<String>,
    data: Vec<String>,
    stdin_data: bool,
}

fn parse_evaluate_args(arguments: &[String]) -> Result<EvaluateArgs> {
    let mut data = Vec::new();
    let mut positionals = Vec::new();
    let mut stdin_data = false;
    for argument in arguments {
        if argument.contains('=') {
            data.push(argument.clone());
        } else if argument == "-" {
            if stdin_data {
                anyhow::bail!(lemma_engine::Error::invalid_argument(
                    "Use `-` only once to read standard input.",
                    Some("data")
                ));
            }
            stdin_data = true;
        } else {
            positionals.push(argument.to_string());
        }
    }
    if positionals.len() > 2 {
        anyhow::bail!(lemma_engine::Error::invalid_argument(
            "Expected a spec name, optionally preceded by a book name. Use --path for the workspace directory.",None
        ));
    }
    for pos in &positionals {
        if Path::new(pos).exists() {
            anyhow::bail!(lemma_engine::Error::invalid_argument(
                format!("Use --path {pos} to select the workspace directory."),
                Some("path")
            ));
        }
    }
    Ok(EvaluateArgs {
        positionals,
        data,
        stdin_data,
    })
}

fn workspace_dir(path: Option<&PathBuf>) -> &Path {
    path.map(|p| p.as_path()).unwrap_or_else(|| Path::new("."))
}

/// Build the standard command tree. A host can customise its metadata and
/// add subcommands before parsing the arguments once.
pub fn command() -> Command {
    Cli::command()
}

/// Run a built-in subcommand with the command tree that parsed the arguments.
/// Hosts must handle their own subcommands before calling this function.
pub fn dispatch(command: &mut Command, mut matches: ArgMatches) -> ExitCode {
    let cli = Cli::from_arg_matches_mut(&mut matches)
        .expect("BUG: matches must describe a built-in Lemma command");
    match execute(command, &cli.command) {
        Ok(status) => status,
        Err(error) => {
            if matches!(
                cli.command,
                Commands::Test { json: true, .. }
                    | Commands::Evaluate { json: true, .. }
                    | Commands::Show { json: true, .. }
                    | Commands::Specs { json: true, .. }
            ) {
                report_json_error(error, matches!(cli.command, Commands::Test { .. }));
            } else {
                output::note(format_args!("{}", error_formatter::format_error(&error)));
            }
            ExitCode::FAILURE
        }
    }
}

fn report_json_error(error: anyhow::Error, test: bool) {
    match error.downcast::<crate::workspace::CompilationFailure>() {
        Ok(failure) => write_json_diagnostics(failure.located().0.diagnostics, test),
        Err(error) => match error.downcast::<lemma_engine::Error>() {
            Ok(issue) => {
                write_json_diagnostics(crate::diagnostics::unique(issue.diagnostics()), test)
            }
            Err(error) => {
                write_json_diagnostics(vec![error_formatter::command_error(&error)], test)
            }
        },
    }
}

fn write_json_diagnostics<T: serde::Serialize>(diagnostics: Vec<T>, test: bool) {
    let report = if test {
        serde_json::json!({"passed":0,"failed":0,"tests":[],"diagnostics":diagnostics})
    } else {
        serde_json::json!({"diagnostics":diagnostics})
    };
    if let Err(failure) = output::print(format_args!("{report}\n")) {
        output::note(format_args!("{failure}"));
    }
}

/// Keep argument errors machine-readable even when clap rejects a command before dispatch.
pub fn run() -> ExitCode {
    let mut command = command();
    let args: Vec<_> = std::env::args_os().collect();
    match command.try_get_matches_from_mut(&args) {
        Ok(matches) => dispatch(&mut command, matches),
        Err(error) if error.use_stderr() => {
            use clap::error::{ContextKind, ContextValue, ErrorKind};
            let json = args
                .iter()
                .skip(1)
                .take_while(|arg| *arg != "--")
                .any(|arg| arg == "--json");
            if !json && error.kind().as_str().is_none() {
                error.exit();
            }
            let argument = error
                .get(ContextKind::InvalidArg)
                .or_else(|| error.get(ContextKind::InvalidSubcommand))
                .map(ToString::to_string);
            let message = match error.kind() {
                ErrorKind::UnknownArgument => "Unknown argument.".to_owned(),
                ErrorKind::InvalidSubcommand => "Unknown command.".to_owned(),
                ErrorKind::MissingSubcommand
                | ErrorKind::DisplayHelpOnMissingArgumentOrSubcommand => {
                    "Expected a command.".to_owned()
                }
                ErrorKind::MissingRequiredArgument => "Required argument missing.".to_owned(),
                ErrorKind::ArgumentConflict => {
                    let prior = error
                        .get(ContextKind::PriorArg)
                        .expect("BUG: conflicting argument missing")
                        .to_string();
                    if argument.as_ref() == Some(&prior) {
                        "Supply this argument only once.".to_owned()
                    } else {
                        format!("Cannot be used with {prior}.")
                    }
                }
                ErrorKind::InvalidValue | ErrorKind::ValueValidation => {
                    match error.get(ContextKind::InvalidValue) {
                        Some(value) if !value.to_string().is_empty() => {
                            format!("Invalid value '{value}'.")
                        }
                        _ => "Expected a value.".to_owned(),
                    }
                }
                _ => error
                    .kind()
                    .as_str()
                    .map_or_else(|| error.render().to_string(), str::to_owned),
            };
            let mut diagnostics =
                lemma_engine::Error::invalid_argument(message, argument.as_deref()).diagnostics();
            let suggestion = match error
                .get(ContextKind::SuggestedArg)
                .or_else(|| error.get(ContextKind::SuggestedSubcommand))
            {
                Some(ContextValue::String(name)) => Some(name),
                Some(ContextValue::Strings(names)) if names.len() == 1 => names.first(),
                _ => None,
            };
            if let Some(name) = suggestion {
                diagnostics[0].help = Some(format!("Did you mean `{name}`?"));
            }
            if json {
                write_json_diagnostics(diagnostics, args.get(1).is_some_and(|arg| arg == "test"));
            } else {
                let report = error_formatter::render_diagnostics(diagnostics, &Default::default());
                output::note(format_args!("{report}"));
            }
            ExitCode::from(2)
        }
        Err(error) => error.exit(),
    }
}

fn test_command(path: &Path, suite: Option<&str>, json: bool) -> Result<ExitCode> {
    let engine = crate::workspace::compile_into(path, lemma_engine::Engine::with_tests())?;
    let tests = engine.run_tests(suite)?;
    if tests.is_empty() {
        let message = match suite {
            Some(name) => format!("No test spec named '{name}'."),
            None => "No test specs found.".to_owned(),
        };
        return Err(lemma_engine::Error::invalid_argument(message, suite.map(|_| "suite")).into());
    }
    let failed = tests.iter().filter(|t| t.failure.is_some()).count();
    let passed = tests.len() - failed;
    if json {
        let report =
            serde_json::json!({"passed":passed,"failed":failed,"tests":tests,"diagnostics":[]});
        output::print(format_args!("{report}\n"))?;
    } else {
        for test in &tests {
            let status = if test.failure.is_none() {
                "PASS"
            } else {
                "FAIL"
            };
            let book = test
                .book
                .as_ref()
                .map(|b| format!("{b} "))
                .unwrap_or_default();
            let date = test
                .effective_from
                .as_ref()
                .map(|d| format!(" {d}"))
                .unwrap_or_default();
            output::print(format_args!(
                "{status} {book}{}{date}.{} ({}:{}:{})\n",
                test.spec, test.name, test.source, test.line, test.column
            ))?;
            if let Some(failure) = &test.failure {
                if failure.violations.is_empty() {
                    output::print(format_args!("  Expected true, got false\n"))?;
                }
                output::print(format_args!("{}\n", failure.explanation))?;
            }
        }
        output::print(format_args!("{passed} passed, {failed} failed\n"))?;
    }
    Ok(if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn execute(command: &mut Command, selected: &Commands) -> Result<ExitCode> {
    match selected {
        Commands::Test { suite, path, json } => return test_command(path, suite.as_deref(), *json),
        Commands::Evaluate {
            args,
            path,
            rules,
            explain,
            explain_levels,
            interactive,
            effective,
            json,
        } => {
            let parsed = parse_evaluate_args(args)?;
            let workdir = path.as_deref().unwrap_or_else(|| Path::new("."));
            evaluate_command(EvaluateOptions {
                source: workdir,
                positionals: &parsed.positionals,
                rules: rules.as_ref(),
                data: &parsed.data,
                stdin_data: parsed.stdin_data,
                explain: crate::evaluation::Explain::from_text(
                    *explain,
                    explain_levels.as_deref(),
                    "explain_levels",
                )?,
                interactive: *interactive,
                effective: effective.as_ref(),
                json: *json,
            })
        }
        Commands::Show {
            book,
            spec,
            path,
            effective,
            json,
        } => show_command(
            workspace_dir(path.as_ref()),
            book.as_deref(),
            spec.as_deref(),
            effective.as_deref(),
            *json,
        ),
        Commands::Specs { path, json, all } => {
            specs_command(workspace_dir(path.as_ref()), *json, *all)
        }
        Commands::Server { args } => server_command(args),
        Commands::Lsp => lsp_command(),
        Commands::Mcp {
            path,
            write,
            request_timeout,
            max_request_bytes,
            http,
            host,
            port,
            cors,
        } => mcp_command(
            workspace_dir(path.as_ref()),
            mcp::McpConfig {
                write: *write,
                request_timeout: std::time::Duration::from_secs(*request_timeout),
                max_request_bytes: *max_request_bytes,
            },
            http.then(|| mcp::http::McpHttpBind {
                host: host.clone(),
                port: *port,
                cors: *cors,
            }),
        ),
        Commands::Install {
            book,
            path,
            all,
            force,
        } => {
            if book.is_some() && *all {
                anyhow::bail!(lemma_engine::Error::invalid_argument(
                    "Choose a book or --all.",
                    Some("book")
                ));
            }
            if book.is_none() && !*all {
                let install_cmd = command
                    .find_subcommand_mut("install")
                    .expect("BUG: Cli must define install subcommand");
                install_cmd.print_help()?;
                return Ok(ExitCode::FAILURE);
            }
            install_command(workspace_dir(path.as_ref()), book.as_deref(), *force)
        }
        Commands::Format {
            paths,
            check,
            stdout,
        } => return format_command(paths, *check, *stdout),
    }?;
    Ok(ExitCode::SUCCESS)
}

struct EvaluateOptions<'a> {
    source: &'a Path,
    positionals: &'a [String],
    rules: Option<&'a String>,
    data: &'a [String],
    stdin_data: bool,
    explain: crate::evaluation::Explain,
    interactive: bool,
    effective: Option<&'a String>,
    json: bool,
}

pub(crate) fn no_specs() -> lemma_engine::Error {
    lemma_engine::Error::invalid_argument(
        "No specs found. Add a .lemma file or use --path to select a workspace.",
        Some("spec"),
    )
}

/// Load a CLI workspace and select a plan using the same rules as `show` and `evaluate`.
pub fn select_plan(
    source_path: &Path,
    book_qualifier: Option<&str>,
    specification_name: Option<&str>,
    effective: Option<&str>,
) -> Result<crate::evaluation::Target> {
    let engine = crate::workspace::compile_workspace(source_path)?;
    let names = crate::catalog::workspace_names(&engine);
    let target: lemma_engine::SpecName = match (book_qualifier, specification_name) {
        (Some(book), Some(name)) => (book, name).into(),
        (Some(name), None) if !names.contains(name) && engine.specs_in(name).next().is_some() => {
            anyhow::bail!(lemma_engine::Error::invalid_argument(
                format!("Specify a spec after the book '{name}'."),
                Some("spec")
            ))
        }
        (Some(name), None) | (None, Some(name)) => name.into(),
        (None, None) => match names.len() {
            0 => anyhow::bail!(no_specs()),
            1 => (*names.first().expect("BUG: single spec")).into(),
            _ => anyhow::bail!(lemma_engine::Error::invalid_argument(
                format!(
                    "Choose one of the available specs: {}.",
                    names.into_iter().collect::<Vec<_>>().join(", ")
                ),
                Some("spec")
            )),
        },
    };
    let plan = match effective {
        Some(instant) => crate::evaluation::Target::new(&engine, target, instant),
        None => crate::evaluation::Target::new(&engine, target, crate::evaluation::now()),
    };
    Ok(plan?)
}

/// Select the same plan and fixed input object as non-interactive evaluation.
/// Read stdin at most once, even when a host will evaluate many assignments.
pub fn select_request(
    source: &Path,
    arguments: &[String],
    effective: Option<&str>,
) -> Result<(crate::evaluation::Target, serde_json::Value)> {
    let args = parse_evaluate_args(arguments)?;
    let payload = request_payload(args.stdin_data, &args.data)?;
    let plan = positional_plan(source, &args.positionals, effective)?;
    Ok((plan, payload))
}

fn positional_plan(
    source: &Path,
    positionals: &[String],
    effective: Option<&str>,
) -> Result<crate::evaluation::Target> {
    let (book, name) = match positionals {
        [] => (None, None),
        [spec] => (Some(spec.as_str()), None),
        [book, spec] => (Some(book.as_str()), Some(spec.as_str())),
        _ => unreachable!("BUG: positional count checked by parser"),
    };
    select_plan(source, book, name, effective)
}

fn request_payload(stdin_data: bool, data: &[String]) -> Result<serde_json::Value> {
    let mut payload = if stdin_data {
        read_stdin_data()?
    } else {
        serde_json::json!({})
    };
    crate::evaluation::merge_arguments(&mut payload, data)?;
    Ok(payload)
}

fn evaluate_command(options: EvaluateOptions<'_>) -> Result<()> {
    let mut payload = request_payload(options.stdin_data, options.data)?;
    let mut rules = crate::evaluation::comma_separated_rules(options.rules.map(String::as_str))?;
    let plan = if options.interactive {
        let engine = crate::workspace::compile_workspace(options.source)?;
        let plan = interactive::select_plan(&engine, options.positionals, options.effective)?;
        if options.rules.is_none() {
            rules = interactive::select_rules(&plan)?;
        }
        plan
    } else {
        positional_plan(
            options.source,
            options.positionals,
            options.effective.map(String::as_str),
        )?
    };
    if payload.get("now").is_none() {
        let now = crate::openapi::now().to_string();
        if options.interactive {
            output::note(format_args!("now={now}"));
        }
        payload["now"] = now.into();
    }
    if options.interactive {
        interactive::prompt_data(&plan, &rules, &mut payload)?;
    }
    let data = crate::evaluation::bind(&plan, payload, &[])?;
    let evaluation = crate::evaluation::Evaluation::run(&plan, data, &rules)?;
    if options.json {
        output::print(format_args!(
            "{}\n",
            serde_json::to_string_pretty(&evaluation.json(options.explain))?
        ))?;
    } else {
        output::print(format_args!("{}\n", evaluation.text(options.explain)))?;
    }
    Ok(())
}

fn read_stdin_data() -> Result<serde_json::Value> {
    let mut text = String::new();
    std::io::stdin()
        .read_to_string(&mut text)
        .map_err(|e| anyhow::anyhow!("failed to read stdin: {e}"))?;
    if text.trim().is_empty() {
        anyhow::bail!(lemma_engine::Error::invalid_argument(
            "Standard input is empty. Supply a JSON object or omit `-`.",
            Some("data")
        ));
    }
    Ok(crate::data_json::parse(text.as_bytes())?)
}

fn show_command(
    source_path: &Path,
    book_qualifier: Option<&str>,
    specification_name: Option<&str>,
    effective: Option<&str>,
    json: bool,
) -> Result<()> {
    let target = select_plan(source_path, book_qualifier, specification_name, effective)?;
    if json {
        let schema = crate::openapi::request_document(&target);
        output::print(format_args!("{}\n", serde_json::to_string_pretty(&schema)?))?;
    } else {
        output::print(format_args!("{}", crate::catalog::show_text(&target)))?;
    }
    Ok(())
}

fn specs_command(source_path: &Path, json: bool, all: bool) -> Result<()> {
    let engine = crate::workspace::compile_workspace(source_path)?;
    let payload = crate::catalog::books(&engine, all);

    if json {
        let json_document =
            serde_json::to_string_pretty(&payload).expect("BUG: failed to serialize specs JSON");
        output::print(format_args!("{}", json_document))?;
        return Ok(());
    }

    output::print(format_args!("{}", crate::catalog::listing(&payload, all)))?;
    Ok(())
}

fn server_command(args: &ServerArgs) -> Result<()> {
    use tokio::runtime::Runtime;
    let source = workspace_dir(args.path.as_ref());
    let rt = Runtime::new()?;
    rt.block_on(async {
        let engine = crate::workspace::compile_workspace(source)?;
        let unique_specs = crate::catalog::workspace_names(&engine);
        output::announce(format_args!(
            "Starting HTTP server with {} spec(s) loaded...",
            unique_specs.len()
        ));
        server::http::start_server(engine, args, source.to_path_buf()).await
    })?;
    Ok(())
}

fn lsp_command() -> Result<()> {
    let workspace_files: Arc<dyn crate::lsp::workspace_files::WorkspaceFiles> =
        Arc::new(crate::workspace::CliWorkspaceFiles);
    crate::lsp::stdio::run_stdio(Some(workspace_files)).map_err(anyhow::Error::from)
}

fn mcp_command(
    workdir: &Path,
    config: mcp::McpConfig,
    http: Option<mcp::http::McpHttpBind>,
) -> Result<()> {
    let engine = crate::workspace::compile_workspace(workdir)?;

    let unique_specs = crate::catalog::workspace_names(&engine);
    if let Some(bind) = http {
        output::note(format_args!(
            "Starting MCP HTTP server with {} spec(s) loaded",
            unique_specs.len()
        ));
        use tokio::runtime::Runtime;
        let rt = Runtime::new()?;
        rt.block_on(mcp::http::start_http_server(engine, config, workdir, bind))?;
    } else {
        output::note(format_args!(
            "Starting MCP server with {} spec(s) loaded",
            unique_specs.len()
        ));
        mcp::server::start_server(engine, config, workdir)?;
    }
    Ok(())
}

fn install_command(source: &Path, spec_name: Option<&str>, force: bool) -> Result<()> {
    let transport = install::ReqwestTransport::new();

    match spec_name {
        Some(id) => install_book(source, id, &transport, force),
        None => install_workspace_deps(source, &transport, force),
    }
}

fn install_book(
    workdir: &Path,
    raw_id: &str,

    transport: &install::ReqwestTransport,
    force: bool,
) -> Result<()> {
    match install::install_registry_dependency(workdir, raw_id, force, transport) {
        Ok(install::InstallOutcome::AlreadyUpToDate { .. }) => {
            output::note(format_args!("Already up to date: {}.", raw_id));
            Ok(())
        }
        Ok(install::InstallOutcome::Written { relative_path, .. }) => {
            output::note(format_args!(
                "  installed: {} -> {}",
                raw_id,
                relative_path.display()
            ));
            Ok(())
        }
        Err(error) => Err(error.into()),
    }
}

fn install_workspace_deps(
    workdir: &Path,

    transport: &install::ReqwestTransport,
    force: bool,
) -> Result<()> {
    let mut engine = lemma_engine::Engine::new();
    let discovered = crate::workspace::discover_lemma_paths(workdir)?;
    for path in &discovered.workspace_paths {
        let code = fs::read_to_string(path)?;
        let label = crate::workspace::workspace_path_label(workdir, path);
        let label = label.to_string_lossy();
        engine
            .load((label.as_ref(), code.as_str()))
            .map_err(|error| {
                crate::workspace::CompilationFailure::rejected(&engine, error, &label, &code)
            })?;
    }
    let sources = install::resolve(&mut engine, transport)?;
    let mut installed_count = 0u32;
    let mut skipped_count = 0u32;
    let installed = install::persist_dependencies(workdir, &sources, force)?;
    for ((id, _), outcome) in sources.iter().zip(installed) {
        match outcome {
            install::InstallOutcome::AlreadyUpToDate { .. } => skipped_count += 1,
            install::InstallOutcome::Written { relative_path, .. } => {
                installed_count += 1;
                output::note(format_args!(
                    "  installed: {} -> {}",
                    id,
                    relative_path.display()
                ));
            }
        }
    }

    let plural = if installed_count == 1 {
        "book"
    } else {
        "books"
    };

    if installed_count == 0 && skipped_count == 0 {
        output::note(format_args!("No books found."));
    } else if installed_count == 0 {
        output::note(format_args!(
            "All books are up to date. Use --force to overwrite."
        ));
    } else if skipped_count > 0 {
        output::note(format_args!(
            "Installed {} {} ({} already up to date).",
            installed_count, plural, skipped_count
        ));
    } else {
        output::note(format_args!("Installed {} {}.", installed_count, plural));
    }

    Ok(())
}

/// Collect every `.lemma` filesystem path rooted at the given files or directories.
fn collect_lemma_paths(paths: &[PathBuf]) -> Result<Vec<PathBuf>, std::io::Error> {
    collect_format_paths(paths, &["lemma"])
}

/// Collect `.md` / `.txt` paths that may contain `` ```lemma `` fences.
fn collect_doc_paths(paths: &[PathBuf]) -> Result<Vec<PathBuf>, std::io::Error> {
    collect_format_paths(paths, &["md", "txt"])
}

fn collect_format_paths(
    paths: &[PathBuf],
    extensions: &[&str],
) -> Result<Vec<PathBuf>, std::io::Error> {
    let mut seen = std::collections::HashSet::new();
    let mut result = Vec::new();
    for path in paths {
        if path.is_file() {
            let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
            if extensions.contains(&ext) {
                let canonical = path.canonicalize()?;
                if seen.insert(canonical.clone()) {
                    result.push(path.clone());
                }
            }
        } else if path.is_dir() {
            for entry_result in ignore::WalkBuilder::new(path)
                .hidden(true)
                .git_ignore(true)
                .git_global(false)
                .git_exclude(false)
                .require_git(false)
                .build()
            {
                let entry = match entry_result {
                    Ok(e) => e,
                    Err(e) => {
                        output::note(format_args!("warning: ignoring directory entry: {}", e));
                        continue;
                    }
                };
                let p = entry.path();
                let ext = p.extension().and_then(|e| e.to_str()).unwrap_or("");
                if p.is_file() && extensions.contains(&ext) {
                    if let Ok(canonical) = p.canonicalize() {
                        if seen.insert(canonical) {
                            result.push(p.to_path_buf());
                        }
                    } else if seen.insert(p.to_path_buf()) {
                        result.push(p.to_path_buf());
                    }
                }
            }
        }
    }
    result.sort();
    Ok(result)
}

fn apply_formatted_file(
    file_path: &Path,
    source: &str,
    formatted: &str,
    check: bool,
    stdout: bool,
    any_changed: &mut bool,
    parse_errors: &mut u32,
) -> Result<()> {
    if stdout {
        return output::print(format_args!("{}", formatted));
    }
    if source == formatted {
        return Ok(());
    }
    *any_changed = true;
    if check {
        output::note(format_args!("Would reformat: {}", file_path.display()));
    } else if let Err(e) = fs::write(file_path, formatted) {
        output::note(format_args!("Error writing {}: {}", file_path.display(), e));
        *parse_errors += 1;
    } else {
        output::note(format_args!("Formatted: {}", file_path.display()));
    }
    Ok(())
}

fn format_command(paths: &[PathBuf], check: bool, stdout: bool) -> Result<ExitCode> {
    let lemma_files = collect_lemma_paths(paths)?;
    let doc_files = collect_doc_paths(paths)?;
    let mut any_changed = false;
    let mut parse_errors = 0u32;

    for file_path in &lemma_files {
        let source = match fs::read_to_string(file_path) {
            Ok(s) => s,
            Err(e) => {
                output::note(format_args!("Error reading {}: {}", file_path.display(), e));
                parse_errors += 1;
                continue;
            }
        };
        let formatted = match lemma_engine::formatting::format_source(
            &source,
            lemma_engine::parsing::source::SourceType::Path(std::sync::Arc::new(file_path.clone())),
        ) {
            Ok(s) => s,
            Err(e) => {
                output::note(format_args!(
                    "{}",
                    error_formatter::format_parse_error(&e, file_path, &source, 0)
                ));
                parse_errors += 1;
                continue;
            }
        };
        apply_formatted_file(
            file_path,
            &source,
            &formatted,
            check,
            stdout,
            &mut any_changed,
            &mut parse_errors,
        )?;
    }

    for file_path in &doc_files {
        let source = match fs::read_to_string(file_path) {
            Ok(s) => s,
            Err(e) => {
                output::note(format_args!("Error reading {}: {}", file_path.display(), e));
                parse_errors += 1;
                continue;
            }
        };
        let formatted = match crate::doc_fences::format_lemma_fences_in_text(&source) {
            Ok(s) => s,
            Err(failure) => {
                output::note(format_args!(
                    "{}",
                    error_formatter::format_parse_error(
                        &failure.error,
                        file_path,
                        &source,
                        failure.body_start
                    )
                ));
                parse_errors += 1;
                continue;
            }
        };
        apply_formatted_file(
            file_path,
            &source,
            &formatted,
            check,
            stdout,
            &mut any_changed,
            &mut parse_errors,
        )?;
    }

    Ok(if parse_errors > 0 || (check && any_changed) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}
