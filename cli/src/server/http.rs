use crate::evaluation::{bind, Evaluation, Explain};
use axum::{
    body::Bytes,
    extract::{DefaultBodyLimit, Path, Query, RawQuery, State},
    http::{header::CONTENT_TYPE, HeaderMap, HeaderValue, StatusCode},
    response::{Html, IntoResponse, Json},
    routing::get,
    Router,
};
use lemma_engine::parsing::DateTimeValue;
use lemma_engine::Engine;
use serde::Deserialize;

use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;
use tokio::sync::RwLock;
use tower_http::cors::CorsLayer;
use tracing::{error, info, warn};

/// Readers keep a consistent snapshot while a replacement is validated.
type SharedEngine = Arc<RwLock<Engine>>;

type HttpError = (StatusCode, Json<serde_json::Value>);

fn http_error(status: StatusCode, message: impl std::fmt::Display) -> HttpError {
    let path = match status {
        StatusCode::UNSUPPORTED_MEDIA_TYPE => Some("Content-Type"),
        StatusCode::PAYLOAD_TOO_LARGE => Some("body"),
        StatusCode::METHOD_NOT_ALLOWED => Some("method"),
        StatusCode::NOT_FOUND => Some("path"),
        _ => None,
    };
    let issue = serde_json::json!({
        "code": "http_error",
        "message": message.to_string(),
        "details": { "path": path }
    });
    (status, Json(serde_json::json!({ "diagnostics": [issue] })))
}

fn bad_request(message: impl std::fmt::Display) -> HttpError {
    http_error(StatusCode::BAD_REQUEST, message)
}

fn engine_error(error: lemma_engine::Error) -> HttpError {
    let status = match error {
        lemma_engine::Error::SpecNotFound { .. } => StatusCode::NOT_FOUND,
        _ => StatusCode::BAD_REQUEST,
    };
    (
        status,
        Json(serde_json::json!(crate::diagnostics::Diagnostics::from(
            error
        ))),
    )
}

fn request_error(error: anyhow::Error) -> HttpError {
    engine_error(crate::evaluation::request_error(error))
}

fn parse_spec_path(path: &str) -> Result<String, HttpError> {
    let name = path.trim_matches('/').trim();
    if name.split_whitespace().count() != 1 || name.contains(['~', '^']) {
        return Err(bad_request("Expected a single spec name."));
    }
    Ok(name.to_owned())
}

fn plan(
    engine: &Engine,
    name: &str,
    effective: &DateTimeValue,
) -> Result<crate::evaluation::Target, HttpError> {
    crate::evaluation::Target::new(engine, name, &effective.to_string()).map_err(engine_error)
}

fn invalid_header(name: &str) -> HttpError {
    engine_error(lemma_engine::Error::invalid_argument(
        "Expected a header value containing visible ASCII characters.",
        Some(name),
    ))
}

/// Read Accept-Datetime (RFC 7089) from headers; fallback to now.
fn accept_datetime_from_headers(headers: &HeaderMap) -> Result<DateTimeValue, HttpError> {
    let raw = headers
        .get("Accept-Datetime")
        .map(|v| v.to_str())
        .transpose()
        .map_err(|_| invalid_header("Accept-Datetime"))?
        .map(|s| s.trim());
    resolve_effective(raw, "Accept-Datetime")
}

#[derive(Deserialize, Default)]
struct EffectiveQuery {
    effective: Option<String>,
}

#[derive(Deserialize, Default)]
struct SpecQuery {
    rules: Option<String>,
}

fn resolve_effective(raw: Option<&str>, argument: &str) -> Result<DateTimeValue, HttpError> {
    match raw.map(str::trim).filter(|s| !s.is_empty()) {
        Some(value) => lemma_engine::parsing::parser::selection_date(value).map_err(|error| {
            engine_error(lemma_engine::Error::invalid_argument(
                error.message(),
                Some(argument),
            ))
        }),
        None => Ok(crate::openapi::now()),
    }
}

#[derive(Clone)]
struct AppState {
    engine: SharedEngine,
    explain: bool,
    eval_timeout: Duration,
}

/// Read guard for request handlers; held for the duration of the call.
async fn engine_read(state: &AppState) -> tokio::sync::RwLockReadGuard<'_, Engine> {
    state.engine.read().await
}

/// Build Memento-Datetime, Vary for the resolved spec.
fn spec_response_headers(
    effective_from: Option<&DateTimeValue>,
) -> Vec<(axum::http::header::HeaderName, HeaderValue)> {
    let mut h = Vec::new();
    if let Some(af) = effective_from {
        if let Ok(v) = HeaderValue::from_str(&af.to_string()) {
            h.push((
                axum::http::header::HeaderName::from_static("memento-datetime"),
                v,
            ));
        }
    }
    h.push((
        axum::http::header::VARY,
        HeaderValue::from_static("Accept-Datetime"),
    ));
    h
}

/// Start the Lemma HTTP server.
///
/// The server auto-generates typed REST endpoints for each loaded spec:
/// - `GET /{spec}` — show interface (data, rules, this version's window); no evaluate, no data query params
/// - `POST /{spec}` — evaluate (`?rules=` scopes which rules to run); data as JSON or form body
///
/// Meta routes:
/// - `GET /` — all loaded specs
/// - `GET /health` — health check
/// - `GET /openapi.json` — OpenAPI 3.1 specification
/// - `GET /docs` — Scalar interactive documentation
///
/// Deployment posture: the server has no built-in authentication or TLS.
/// It binds to localhost by default; for any non-localhost deployment, put
/// it behind a reverse proxy that terminates TLS and enforces access
/// control. Cross-origin browser access is denied unless `cors` is set.
pub async fn start_server(
    engine: Engine,
    args: &crate::ServerArgs,
    workdir: PathBuf,
) -> anyhow::Result<()> {
    let &crate::ServerArgs {
        ref host,
        port,
        watch,
        explain,
        eval_timeout: eval_timeout_secs,
        max_request_bytes,
        cors,
        ..
    } = args;
    tracing_subscriber::fmt()
        .with_env_filter(
            tracing_subscriber::EnvFilter::try_from_default_env()
                .unwrap_or_else(|_| "lemma=info,tower_http=info".into()),
        )
        .init();

    let shared_engine: SharedEngine = Arc::new(RwLock::new(engine));

    let (fatal_tx, mut fatal_rx) = tokio::sync::mpsc::unbounded_channel::<anyhow::Error>();
    let watch_guard = if watch {
        Some(start_file_watcher(
            shared_engine.clone(),
            workdir,
            fatal_tx,
        )?)
    } else {
        drop(fatal_tx);
        None
    };
    let fatal_watch = async move {
        if watch {
            match fatal_rx.recv().await {
                Some(error) => error,
                None => anyhow::anyhow!("workspace watcher stopped unexpectedly"),
            }
        } else {
            std::future::pending::<anyhow::Error>().await
        }
    };

    let state = AppState {
        engine: shared_engine,
        explain,
        eval_timeout: Duration::from_secs(eval_timeout_secs),
    };

    let router = Router::new()
        .route("/", get(specs))
        .route("/health", get(health_check))
        .route("/openapi.json", get(openapi_spec))
        .route("/docs", get(scalar_docs))
        .route("/scalar.js", get(scalar_js))
        .route("/favicon.svg", get(favicon_svg))
        .route("/{*path}", get(spec_get_show).post(spec_post_evaluate))
        .fallback(fallback_404)
        .method_not_allowed_fallback(method_not_allowed)
        .layer(DefaultBodyLimit::max(max_request_bytes));
    let router = if cors {
        info!("Permissive CORS enabled (--cors): cross-origin browser requests allowed");
        router.layer(CorsLayer::permissive())
    } else {
        router
    };
    let app = router.with_state(state);

    if !matches!(host.as_str(), "127.0.0.1" | "localhost" | "::1" | "[::1]") {
        warn!(
            "Binding to non-localhost address {host}: the Lemma HTTP server has no \
                 built-in authentication or TLS. Deploy behind a reverse proxy that \
                 terminates TLS and enforces access control."
        );
    }

    let addr: SocketAddr = format!("{host}:{port}").parse()?;
    info!("Lemma server listening on http://{}", addr);
    info!("Interactive docs at http://{}/docs", addr);

    let listener = tokio::net::TcpListener::bind(addr).await?;
    let os_shutdown_signal = shutdown_signal()?;
    let (drain_timeout_started, drain_timeout_wait) = tokio::sync::oneshot::channel();
    let shutdown = async move {
        os_shutdown_signal.await;
        if drain_timeout_started.send(()).is_err() {
            // serve already finished; drain timer not needed
        }
    };
    let serve_result: anyhow::Result<()> = tokio::select! {
        result = axum::serve(listener, app).with_graceful_shutdown(shutdown) => {
            if result.is_ok() {
                info!("all connections drained");
            }
            result.map_err(anyhow::Error::from)
        }
        _ = async {
            match drain_timeout_wait.await {
                Ok(()) => {
                    tokio::time::sleep(Duration::from_secs(eval_timeout_secs)).await;
                    warn!(
                        "drain timeout after {}s, dropping remaining connections",
                        eval_timeout_secs
                    );
                }
                Err(_) => std::future::pending::<()>().await,
            }
        } => Ok(()),
        error = fatal_watch => Err(error),
    };

    drop(watch_guard);
    serve_result?;
    Ok(())
}

/// Wait for SIGINT or SIGTERM (Unix) / Ctrl-C (Windows).
///
/// Installs handlers eagerly; install failure is an environment error.
fn shutdown_signal() -> anyhow::Result<impl std::future::Future<Output = ()>> {
    #[cfg(unix)]
    {
        use tokio::signal::unix::{signal, SignalKind};
        let mut interrupt = signal(SignalKind::interrupt())?;
        let mut terminate = signal(SignalKind::terminate())?;
        Ok(async move {
            tokio::select! {
                _ = interrupt.recv() => {
                    info!("SIGINT received, draining in-flight requests");
                }
                _ = terminate.recv() => {
                    info!("SIGTERM received, draining in-flight requests");
                }
            }
        })
    }
    #[cfg(windows)]
    {
        let mut ctrl_c = tokio::signal::windows::ctrl_c()?;
        Ok(async move {
            ctrl_c.recv().await;
            info!("Ctrl-C received, draining in-flight requests");
        })
    }
    #[cfg(not(any(unix, windows)))]
    {
        anyhow::bail!("shutdown signals are not supported on this platform")
    }
}

// -----------------------------------------------------------------------
// Meta routes
// -----------------------------------------------------------------------

async fn specs(State(state): State<AppState>) -> Result<impl IntoResponse, HttpError> {
    let engine = engine_read(&state).await;
    Ok(Json(serde_json::json!(crate::catalog::books(
        &engine, false
    ))))
}

async fn health_check() -> impl IntoResponse {
    Json(serde_json::json!({
        "status": "ok",
        "service": "lemma",
        "version": env!("CARGO_PKG_VERSION")
    }))
}

/// Fallback when no route matches — return 404 with JSON body (never empty).
async fn fallback_404() -> HttpError {
    http_error(
        StatusCode::NOT_FOUND,
        "Not found. Use GET / for loaded specs, GET /docs for API docs.",
    )
}

async fn method_not_allowed() -> HttpError {
    http_error(
        StatusCode::METHOD_NOT_ALLOWED,
        "Method not allowed for this route.",
    )
}

async fn openapi_spec(
    State(state): State<AppState>,
    query: Result<Query<EffectiveQuery>, axum::extract::rejection::QueryRejection>,
) -> Result<impl IntoResponse, HttpError> {
    let Query(q) = query.map_err(bad_request)?;
    let effective = resolve_effective(q.effective.as_deref(), "effective")?;
    let engine = engine_read(&state).await;
    let mut spec =
        crate::openapi::try_generate_openapi_effective(&engine, state.explain, &effective)
            .map_err(engine_error)?;
    crate::openapi::suggest_now(&mut spec, &crate::openapi::now());
    Ok(Json(spec))
}

async fn scalar_docs(State(state): State<AppState>) -> impl IntoResponse {
    let engine = engine_read(&state).await;
    let sources = crate::openapi::temporal_api_sources(&engine);

    let shared_opts = r#"layout: 'modern',
      theme: 'solarized',
      agent: { disabled: true },
      hideClientButton: true,
      hideTestRequestButton: false,
      showSidebar: true,
      showDeveloperTools: 'never',
      operationTitleSource: 'summary',
      persistAuth: false,
      telemetry: false,
      hideModels: true,
      documentDownloadType: 'both', // Scalar UI option, not Lemma
      hideSearch: false,
      showOperationId: false,
      hideDarkModeToggle: false,
      withDefaultFonts: false,
      favicon: '/favicon.svg',
      defaultOpenAllTags: false,
      expandAllModelSections: false,
      expandAllResponses: false,
      expandAllSchemaProperties: false,
      orderSchemaPropertiesBy: 'alpha',
      orderRequiredPropertiesFirst: true,
      customCss: `
        a[href="https://www.scalar.com"] {
          font-size: 0 !important;
        }
        a[href="https://www.scalar.com"]::after {
          content: 'Powered by Lemma';
          font-size: var(--scalar-mini, 10px);
        }
        /*
         * Evaluate client Response → Body (not .response-body-virtual).
         * Scalar hardcodes overflow-y-hidden + max-h-fit on the Body panel, so
         * CodeMirror grows to full JSON height and the pane clips with no scroll.
         */
        .scalar-app .response-section-content-body.overflow-y-hidden,
        .scalar-app .response-section-content-body {
          overflow-y: auto !important;
          max-height: 70vh !important;
          min-height: 0 !important;
        }
        .scalar-app .response-section-content-body.diclosure-panel,
        .scalar-app .response-section-content-body .diclosure-panel {
          max-height: 70vh !important;
          overflow-y: auto !important;
          min-height: 0 !important;
        }
        .scalar-app .response-section-content-body .body-raw,
        .scalar-app .response-section-content-body .body-raw-scroller {
          max-height: 70vh !important;
          min-height: 0 !important;
          overflow-y: auto !important;
        }
        .scalar-app .response-section-content-body .cm-editor {
          height: auto !important;
          max-height: 70vh !important;
        }
        .scalar-app .response-section-content-body .cm-scroller {
          max-height: 70vh !important;
          overflow-y: auto !important;
        }
      `"#;

    let config_js = if sources.len() == 1 {
        format!("{{ url: '{}', {} }}", sources[0].url, shared_opts)
    } else {
        let sources_js: Vec<String> = sources
            .iter()
            .map(|s| {
                format!(
                    "{{ title: '{}', slug: '{}', url: '{}' }}",
                    s.title, s.slug, s.url
                )
            })
            .collect();
        format!(
            "{{ sources: [{}], {} }}",
            sources_js.join(", "),
            shared_opts
        )
    };

    let html = format!(
        r#"<!doctype html>
<html>
<head>
  <title>Lemma API</title>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <link rel="icon" href="/favicon.svg" type="image/svg+xml" />
</head>
<body>
  <div id="app"></div>
  <script src="/scalar.js"></script>
  <script>
    Scalar.createApiReference('#app', {config_js})
  </script>
</body>
</html>"#
    );

    Html(html)
}

/// Serve the vendored Scalar API reference JavaScript bundle.
/// Embedded at compile time so the server has zero external dependencies.
async fn scalar_js() -> impl IntoResponse {
    static SCALAR_JS: &str = include_str!("../../vendor/scalar-api-reference.js");

    (
        [(
            axum::http::header::CONTENT_TYPE,
            "application/javascript; charset=utf-8",
        )],
        SCALAR_JS,
    )
}

/// Serve the vendored Lemma icon as the docs favicon.
async fn favicon_svg() -> impl IntoResponse {
    static FAVICON: &str = include_str!("../../vendor/lemma-icon.svg");

    (
        [(
            axum::http::header::CONTENT_TYPE,
            "image/svg+xml; charset=utf-8",
        )],
        FAVICON,
    )
}

// -----------------------------------------------------------------------
// Doc path (wildcard): GET = show, POST = evaluate
// -----------------------------------------------------------------------

async fn spec_get_show(
    State(state): State<AppState>,
    path: Result<Path<String>, axum::extract::rejection::PathRejection>,
    RawQuery(query): RawQuery,
    headers: HeaderMap,
) -> Result<impl IntoResponse, HttpError> {
    let Path(path) = path.map_err(bad_request)?;
    if let Some(query) = query.filter(|query| !query.is_empty()) {
        return Err(bad_request(format!("GET /{path} shows the interface and takes no query parameters (got '{query}'). POST data as a JSON or form body to evaluate.")));
    }
    let spec_name = parse_spec_path(&path)?;
    let effective = accept_datetime_from_headers(&headers)?;
    let engine = engine_read(&state).await;

    let selected = plan(&engine, &spec_name, &effective)?;
    let effective_from = selected.spec().declaration.effective_from();
    let mut response = Json(crate::openapi::request_document(&selected)).into_response();
    let headers_mut = response.headers_mut();
    for (k, v) in spec_response_headers(effective_from) {
        headers_mut.insert(k, v);
    }
    Ok(response)
}

fn parse_post_evaluate_body(
    headers: &HeaderMap,
    body: &[u8],
) -> Result<serde_json::Value, HttpError> {
    if body.is_empty() {
        return Ok(serde_json::json!({}));
    }

    let content_type = match headers.get(CONTENT_TYPE) {
        None => None,
        Some(value) => {
            let text = value.to_str().map_err(|_| {
                http_error(
                    StatusCode::UNSUPPORTED_MEDIA_TYPE,
                    "Content-Type must be ASCII.",
                )
            })?;
            Some(
                text.split(';')
                    .next()
                    .expect("BUG: str::split yields at least one item")
                    .trim()
                    .to_ascii_lowercase(),
            )
        }
    };

    let data_values = match content_type.as_deref() {
        Some("application/json") => crate::data_json::parse(body).map_err(engine_error)?,
        Some("application/x-www-form-urlencoded") => crate::data_json::form_urlencoded_to_data_values(body).map_err(engine_error)?,
        None => return Err(http_error(
            StatusCode::UNSUPPORTED_MEDIA_TYPE,
            "Expected request with Content-Type: application/json or application/x-www-form-urlencoded",
        )),
        Some(other) => return Err(http_error(
            StatusCode::UNSUPPORTED_MEDIA_TYPE,
            format!("Unsupported Content-Type '{other}'. Expected application/json or application/x-www-form-urlencoded."),
        )),
    };

    Ok(data_values)
}

/// `POST /{*path}` — evaluate; path = spec name. `Accept-Datetime` for temporal, `?rules=` to limit. Body = JSON or form data.
async fn spec_post_evaluate(
    State(state): State<AppState>,
    path: Result<Path<String>, axum::extract::rejection::PathRejection>,
    query: Result<Query<SpecQuery>, axum::extract::rejection::QueryRejection>,
    headers: HeaderMap,
    body: Result<Bytes, axum::extract::rejection::BytesRejection>,
) -> Result<impl IntoResponse, HttpError> {
    let Path(path) = path.map_err(bad_request)?;
    let Query(q) = query.map_err(bad_request)?;
    let body = body.map_err(|e| http_error(e.status(), e.body_text()))?;
    let spec_name = parse_spec_path(&path)?;
    let effective = accept_datetime_from_headers(&headers)?;

    let data_values = parse_post_evaluate_body(&headers, &body)?;

    let parsed_rules =
        crate::evaluation::comma_separated_rules(q.rules.as_deref()).map_err(engine_error)?;
    let include_explanations = want_explain(&state, &headers)?;
    let engine = Arc::clone(&state.engine);

    // Evaluate on a blocking thread under a read lock so refresh waits.
    // Post-planning evaluation is loop-free/terminating by design; the
    // wall-clock timeout is a boundary safeguard, not an engine mechanism.
    let eval_task = tokio::task::spawn_blocking(move || {
        let engine = engine.blocking_read();
        let selected = plan(&engine, &spec_name, &effective)?;
        let data = bind(&selected, data_values, &[]).map_err(request_error)?;
        let evaluation = Evaluation::run(&selected, data, &parsed_rules).map_err(request_error)?;
        let effective_from = selected.spec().declaration.effective_from().cloned();
        let payload = evaluation.json(include_explanations);
        Ok::<_, HttpError>((payload, effective_from))
    });

    let (payload, effective_from) = match tokio::time::timeout(state.eval_timeout, eval_task).await
    {
        Err(_) => {
            error!(
                "evaluation timed out after {}s",
                state.eval_timeout.as_secs()
            );
            return Err(http_error(
                StatusCode::SERVICE_UNAVAILABLE,
                format!(
                    "evaluation timed out after {}s",
                    state.eval_timeout.as_secs()
                ),
            ));
        }
        Ok(Err(join_error)) => match join_error.try_into_panic() {
            Ok(payload) => std::panic::resume_unwind(payload),
            Err(cancelled) => panic!("BUG: evaluation task cancelled: {cancelled}"),
        },
        Ok(Ok(result)) => result?,
    };

    let mut axum_response = Json(payload).into_response();
    let headers_mut = axum_response.headers_mut();
    for (k, v) in spec_response_headers(effective_from.as_ref()) {
        headers_mut.insert(k, v);
    }
    Ok(axum_response)
}

fn want_explain(state: &AppState, headers: &HeaderMap) -> Result<Explain, HttpError> {
    if !state.explain {
        return Ok(Explain::Nothing);
    }
    let text = |name: &str| {
        let Some(value) = headers.get(name) else {
            return Ok("");
        };
        value
            .to_str()
            .map(str::trim)
            .map_err(|_| invalid_header(name))
    };
    let explain = !text("x-explain")?.is_empty();
    let levels = text("x-explain-levels")?;
    Explain::from_text(
        explain,
        (!levels.is_empty()).then_some(levels),
        "x-explain-levels",
    )
    .map_err(engine_error)
}

// -----------------------------------------------------------------------
// File watcher (--watch mode)
// -----------------------------------------------------------------------

fn start_file_watcher(
    shared_engine: SharedEngine,
    workdir: PathBuf,
    fatal: tokio::sync::mpsc::UnboundedSender<anyhow::Error>,
) -> anyhow::Result<crate::workspace::WatchGuard> {
    let watch_dir = workdir.clone();
    let on_watch_event = move |watch_result: Result<(), crate::workspace::WorkspaceDiskError>| {
        match watch_result {
            Ok(()) => {}
            Err(error) => {
                if let Err(send_error) =
                    fatal.send(anyhow::anyhow!("workspace watch failed: {error}"))
                {
                    info!("server already stopped; {}", send_error.0);
                }
                return;
            }
        }
        info!("Detected .lemma file changes, refreshing...");
        let engine_clone = shared_engine.clone();
        let workdir_clone = workdir.clone();
        let fatal_clone = fatal.clone();

        // Spawn a dedicated OS thread for reloading. The notify
        // callback is synchronous, so we create a fresh tokio
        // runtime on a new thread to run the async reload.
        std::thread::spawn(move || {
            let runtime = match tokio::runtime::Runtime::new() {
                Ok(rt) => rt,
                Err(err) => {
                    if let Err(send_error) = fatal_clone.send(anyhow::anyhow!(
                        "failed to create tokio runtime for reload: {err}"
                    )) {
                        info!("server already stopped; {}", send_error.0);
                    }
                    return;
                }
            };

            if let Err(message) = runtime.block_on(refresh_workspace(&engine_clone, &workdir_clone))
            {
                warn!("{message}");
            }
        });
    };

    let (on_change, changes) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for watch_result in changes {
            on_watch_event(watch_result);
        }
    });

    let guard = crate::workspace::watch_lemma_workspace(watch_dir.clone(), on_change)
        .map_err(|error| anyhow::Error::msg(error.to_string()))?;

    info!("Watching {:?} for .lemma file changes", watch_dir);

    Ok(guard)
}

/// Compile outside the write lock so a rejected revision leaves readers on the last valid one.
async fn refresh_workspace(engine: &SharedEngine, workdir: &std::path::Path) -> Result<(), String> {
    let scratch = crate::workspace::compile_workspace(workdir).map_err(|error| {
        format!(
            "Refresh failed, previous engine kept.\n{}",
            crate::error_formatter::format_error(&error)
        )
    })?;
    let spec_count = crate::catalog::workspace_names(&scratch).len();
    *engine.write().await = scratch;
    info!("Refreshed engine with {} spec(s)", spec_count);
    Ok(())
}

#[cfg(test)]
mod refresh_tests {
    use super::*;
    use std::fs;

    fn write_lemma(dir: &std::path::Path, name: &str, body: &str) {
        fs::write(dir.join(name), body).expect("write lemma");
    }

    #[tokio::test]
    async fn broken_file_refresh_keeps_previously_loaded_specs() {
        let root = tempfile::tempdir().expect("tempdir");
        write_lemma(
            root.path(),
            "good.lemma",
            "spec good\ndata v: 1\nrule r: v\n",
        );
        let engine = Arc::new(RwLock::new(
            crate::workspace::compile_workspace(root.path()).expect("initial load"),
        ));
        assert!(engine.read().await.plan("good").is_ok());

        write_lemma(root.path(), "bad.lemma", "this is not valid lemma!!!\n");

        let err = refresh_workspace(&engine, root.path())
            .await
            .expect_err("cold load with bad file must fail");
        assert!(
            err.contains("bad.lemma") && err.contains("[parsing]"),
            "{err}"
        );
        assert!(err.contains("previous engine kept"), "got: {err}");
        assert!(
            engine.read().await.plan("good").is_ok(),
            "previous good spec must still be served after failed refresh"
        );
    }

    #[tokio::test]
    async fn failed_refresh_keeps_engine_when_disk_has_planning_errors() {
        let root = tempfile::tempdir().expect("tempdir");
        write_lemma(
            root.path(),
            "good.lemma",
            "spec good\ndata v: 1\nrule r: v\n",
        );
        let engine = Arc::new(RwLock::new(
            crate::workspace::compile_workspace(root.path()).expect("initial load"),
        ));

        write_lemma(
            root.path(),
            "broken.lemma",
            "spec broken\nuses missing: nonexistent\nrule r: 1\n",
        );
        let result = crate::workspace::compile_workspace(root.path());
        assert!(result.is_err(), "broken dependency must fail refresh");
        assert!(engine.read().await.plan("good").is_ok());

        let err = refresh_workspace(&engine, root.path())
            .await
            .expect_err("scratch cold load must also fail");
        assert!(err.contains("previous engine kept"));
        assert!(
            engine.read().await.plan("good").is_ok(),
            "must not wipe engine on scratch failure"
        );
    }

    #[tokio::test]
    async fn successful_scratch_swap_replaces_engine() {
        let root = tempfile::tempdir().expect("tempdir");
        write_lemma(root.path(), "a.lemma", "spec a\ndata v: 1\nrule r: v\n");
        let engine = Arc::new(RwLock::new(
            crate::workspace::compile_workspace(root.path()).expect("initial load"),
        ));

        fs::remove_file(root.path().join("a.lemma")).expect("remove a");
        write_lemma(root.path(), "b.lemma", "spec b\ndata v: 2\nrule r: v\n");
        refresh_workspace(&engine, root.path())
            .await
            .expect("scratch swap");
        assert!(engine.read().await.plan("a").is_err());
        assert!(engine.read().await.plan("b").is_ok());
    }
}
