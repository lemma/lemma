mod imp {
    use crate::mcp::{catalog, error::ToolError, tools};
    use anyhow::Result;
    use lemma_engine::parsing::source::SourceType;
    use lemma_engine::Engine;
    use serde::{Deserialize, Serialize};
    use std::fs;
    use std::io::{self, BufRead, Write};
    use std::path::{Component, Path, PathBuf};
    use std::time::Duration;
    use tracing::{debug, error, info};

    pub(crate) const PROTOCOL_VERSION: &str = "2026-07-28";
    /// Legacy handshake revision spoken via `initialize` (`2025-11-25` and earlier).
    pub(crate) const LEGACY_PROTOCOL_VERSION: &str = "2025-11-25";
    pub(crate) const UNSUPPORTED_PROTOCOL_VERSION: i32 = -32022;
    /// Streamable HTTP header/body mismatch (MCP 2026-07-28).
    pub(crate) const HEADER_MISMATCH: i32 = -32020;
    pub(crate) const SERVER_VERSION: &str = env!("CARGO_PKG_VERSION");

    /// Upper bound on a single JSON-RPC request body (stdio line or HTTP POST).
    /// Oversized input is rejected with a JSON-RPC error instead of being buffered
    /// unboundedly.

    #[derive(Debug, Deserialize)]
    pub(crate) struct McpRequest {
        pub(crate) jsonrpc: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) id: Option<serde_json::Value>,
        pub(crate) method: String,
        #[serde(default)]
        pub(crate) params: Option<serde_json::Value>,
    }

    #[derive(Debug, Serialize)]
    pub(crate) struct McpResponse {
        pub(crate) jsonrpc: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) id: Option<serde_json::Value>,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) result: Option<serde_json::Value>,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) error: Option<McpError>,
    }

    #[derive(Debug, Serialize, Clone)]
    pub(crate) struct McpError {
        pub(crate) code: i32,
        pub(crate) message: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) data: Option<serde_json::Value>,
    }

    impl McpError {
        pub(crate) fn parse_error(message: String) -> Self {
            Self {
                code: -32700,
                message,
                data: None,
            }
        }

        fn invalid_request(message: String) -> Self {
            Self {
                code: -32600,
                message,
                data: None,
            }
        }

        fn method_not_found(method: String) -> Self {
            Self {
                code: -32601,
                message: format!("Method not found: {method}"),
                data: None,
            }
        }

        fn invalid_params(message: String) -> Self {
            Self {
                code: -32602,
                message,
                data: None,
            }
        }

        pub(crate) fn internal_error(message: String) -> Self {
            Self {
                code: -32603,
                message,
                data: None,
            }
        }

        pub(crate) fn unsupported_protocol_version(requested: &str) -> Self {
            Self {
                code: UNSUPPORTED_PROTOCOL_VERSION,
                message: format!("Unsupported protocol version: {requested}"),
                data: Some(serde_json::json!({
                    "supported": [PROTOCOL_VERSION],
                    "requested": requested,
                })),
            }
        }

        pub(crate) fn header_mismatch(message: String) -> Self {
            Self {
                code: HEADER_MISMATCH,
                message,
                data: None,
            }
        }
    }

    pub(crate) fn requested_protocol_version(params: &Option<serde_json::Value>) -> Option<&str> {
        params
            .as_ref()
            .and_then(|value| value.get("_meta"))
            .and_then(|meta| meta.get("io.modelcontextprotocol/protocolVersion"))
            .and_then(|value| value.as_str())
    }

    pub(crate) fn error_response(id: Option<serde_json::Value>, error: McpError) -> McpResponse {
        McpResponse {
            jsonrpc: "2.0".to_string(),
            id,
            result: None,
            error: Some(error),
        }
    }

    fn server_info() -> serde_json::Value {
        serde_json::json!({
            "name": "lemma-mcp-server",
            "version": SERVER_VERSION
        })
    }

    fn with_server_meta(mut result: serde_json::Value) -> serde_json::Value {
        let meta = result
            .as_object_mut()
            .expect("BUG: MCP result must be an object")
            .entry("_meta")
            .or_insert_with(|| serde_json::json!({}));
        meta.as_object_mut()
            .expect("BUG: result _meta must be an object")
            .insert(
                "io.modelcontextprotocol/serverInfo".to_string(),
                server_info(),
            );
        result
    }

    fn text_content(text: String) -> serde_json::Value {
        serde_json::json!({
            "content": [{
                "type": "text",
                "text": text
            }]
        })
    }

    fn map_tool_result(result: Result<String, ToolError>) -> Result<serde_json::Value, McpError> {
        match result {
            Ok(text) => Ok(text_content(text)),
            Err(ToolError::Diagnostics { report, text }) => Ok(serde_json::json!({
                "structuredContent":report,
                "content": [{
                    "type": "text",
                    "text": text
                }],
                "isError": true
            })),
            Err(ToolError::InvalidArguments(message)) => Err(McpError::invalid_params(message)),
        }
    }

    /// Configuration for the MCP server.
    pub struct McpConfig {
        /// When true, write tools (`add_spec`, `update_spec`, `remove_spec`, `clear`, `install`)
        /// are advertised and allowed. When false (default), the server is read-only.
        pub write: bool,
        /// Wall-clock budget for handling a single request. Requests that
        /// exceed it get a JSON-RPC internal error; the worker finishes the
        /// stale request in the background and its late response is discarded.
        pub request_timeout: Duration,
        /// Largest request in bytes: a line on stdin, or an HTTP body.
        pub max_request_bytes: usize,
    }

    impl Default for McpConfig {
        fn default() -> Self {
            Self {
                write: false,
                request_timeout: Duration::from_secs(10),
                max_request_bytes: crate::DEFAULT_MAX_REQUEST_BYTES,
            }
        }
    }

    struct McpServer<T: crate::install::HttpTransport> {
        engine: Engine,
        config: McpConfig,
        /// Workspace directory for write persist (add / update / remove / clear / install).
        workdir: PathBuf,

        transport: T,
        /// Set after a successful legacy `initialize`. Process-scoped (stdio lifetime).
        legacy_session: bool,
    }

    /// Resolve `workdir/source_path` for relative source ids. Rejects absolute paths and `..`.
    fn validated_write_path(workdir: &Path, source_path: &Path) -> Result<PathBuf, McpError> {
        if source_path.as_os_str().is_empty() {
            return Err(McpError::invalid_params(
                "attribute path must be non-empty".to_string(),
            ));
        }
        if source_path.is_absolute() {
            return Err(McpError::invalid_params(
                "attribute must be a relative path within the workspace".to_string(),
            ));
        }
        for component in source_path.components() {
            match component {
                Component::Normal(_) | Component::CurDir => {}
                Component::ParentDir => {
                    return Err(McpError::invalid_params(
                        "attribute must not contain '..'".to_string(),
                    ));
                }
                _ => {
                    return Err(McpError::invalid_params(
                        "attribute must be a relative path within the workspace".to_string(),
                    ));
                }
            }
        }
        Ok(workdir.join(source_path))
    }

    /// Absolute Path sources (workspace load) must still resolve under workdir.
    fn absolute_path_under_workdir(
        workdir: &Path,
        source_path: &Path,
    ) -> Result<PathBuf, McpError> {
        let workdir_canon = fs::canonicalize(workdir).map_err(|e| {
            McpError::internal_error(format!(
                "Failed to resolve workspace {}: {e}",
                workdir.display()
            ))
        })?;
        if source_path
            .components()
            .any(|component| matches!(component, Component::ParentDir))
        {
            return Err(McpError::invalid_params(format!(
                "path {} must not contain '..'",
                source_path.display()
            )));
        }
        let path_canon = match fs::canonicalize(source_path) {
            Ok(canonical) => canonical,
            Err(error) if error.kind() == io::ErrorKind::NotFound => source_path.to_path_buf(),
            Err(error) => {
                return Err(McpError::invalid_params(format!(
                    "path {} cannot be resolved: {error}",
                    source_path.display()
                )));
            }
        };
        if !path_canon.starts_with(&workdir_canon) {
            return Err(McpError::invalid_params(format!(
                "path {} is outside the workspace",
                source_path.display()
            )));
        }
        Ok(path_canon)
    }

    /// Atomic write: temp file in same directory, fsync, rename.
    fn atomic_write(path: &Path, contents: &str) -> io::Result<()> {
        crate::install::atomic_write(path, contents)
    }

    impl<T: crate::install::HttpTransport> McpServer<T> {
        fn new(engine: Engine, config: McpConfig, workdir: PathBuf, transport: T) -> Self {
            Self {
                engine,
                config,
                workdir,

                transport,
                legacy_session: false,
            }
        }

        /// Disk path for this source. Always a concrete path — never optional skip.
        fn disk_path(&self, source_type: &SourceType) -> Result<PathBuf, McpError> {
            match source_type {
                SourceType::Path(source_path) => {
                    let path = source_path.as_ref();
                    if path.is_absolute() {
                        absolute_path_under_workdir(&self.workdir, path)
                    } else if self.workdir.is_file() {
                        let workdir_name = self.workdir.file_name().ok_or_else(|| {
                            McpError::invalid_params(
                                "single-file workspace path must have a file name".to_string(),
                            )
                        })?;
                        if path.as_os_str() != workdir_name {
                            return Err(McpError::invalid_params(format!(
                                "attribute '{}' does not match single-file workspace '{}'",
                                path.display(),
                                self.workdir.display()
                            )));
                        }
                        Ok(self.workdir.clone())
                    } else {
                        validated_write_path(&self.workdir, path)
                    }
                }
                SourceType::Dependency(id) if id == lemma_engine::STANDARD_BOOK => {
                    Err(McpError::invalid_params(
                        "cannot mutate the embedded standard library".to_string(),
                    ))
                }
                SourceType::Dependency(id) => {
                    Ok(crate::deps::dependency_cache_file(&self.workdir, id))
                }
                SourceType::Volatile => Err(McpError::invalid_params(
                    "volatile sources cannot be persisted".to_string(),
                )),
            }
        }

        fn formatted_persist_source(code: &str, source_type: &SourceType) -> String {
            lemma_engine::formatting::format_source(code, source_type.clone()).expect(
                "BUG: format_source must succeed after engine load/update accepted the source",
            )
        }

        /// JSON-RPC 2.0: requests with no `id` are notifications and MUST NOT
        /// receive a response (§4.1). Returns `None` for notifications, even
        /// on error, so the transport layer skips the write entirely.
        fn handle_request(&mut self, request: McpRequest) -> Option<McpResponse> {
            debug!("Handling request: method={}", request.method);

            let is_notification = request.id.is_none();

            if request.jsonrpc != "2.0" {
                if is_notification {
                    debug!("Dropping notification with bad jsonrpc version");
                    return None;
                }
                return Some(McpResponse {
                    jsonrpc: "2.0".to_string(),
                    id: request.id,
                    result: None,
                    error: Some(McpError::invalid_request(
                        "Invalid JSON-RPC version, expected '2.0'".to_string(),
                    )),
                });
            }

            if is_notification {
                debug!("Ignoring notification: {}", request.method);
                return None;
            }

            // Legacy `initialize` is not gated on `_meta`. It selects legacy
            // semantics for the rest of this stdio process.
            if request.method == "initialize" {
                return Some(match self.initialize(&request.params) {
                    Ok(result) => McpResponse {
                        jsonrpc: "2.0".to_string(),
                        id: request.id,
                        result: Some(result),
                        error: None,
                    },
                    Err(error) => McpResponse {
                        jsonrpc: "2.0".to_string(),
                        id: request.id,
                        result: None,
                        error: Some(error),
                    },
                });
            }

            match requested_protocol_version(&request.params) {
                Some(PROTOCOL_VERSION) => {}
                Some(other) => {
                    return Some(McpResponse {
                        jsonrpc: "2.0".to_string(),
                        id: request.id,
                        result: None,
                        error: Some(McpError::unsupported_protocol_version(other)),
                    });
                }
                None if self.legacy_session => {}
                None => {
                    return Some(McpResponse {
                        jsonrpc: "2.0".to_string(),
                        id: request.id,
                        result: None,
                        error: Some(McpError::invalid_params(
                            "Missing required _meta.io.modelcontextprotocol/protocolVersion (or call initialize for a legacy session)"
                                .to_string(),
                        )),
                    });
                }
            }

            let result = match request.method.as_str() {
                "server/discover" => self.discover(),
                "tools/list" => self.list_tools(),
                "tools/call" => self.call_tool(request.params),
                "resources/list" => self.list_resources(),
                "resources/read" => self.read_resource(request.params),
                _ => Err(McpError::method_not_found(request.method)),
            };

            Some(match result {
                Ok(result) => McpResponse {
                    jsonrpc: "2.0".to_string(),
                    id: request.id,
                    result: Some(with_server_meta(result)),
                    error: None,
                },
                Err(error) => McpResponse {
                    jsonrpc: "2.0".to_string(),
                    id: request.id,
                    result: None,
                    error: Some(error),
                },
            })
        }

        fn initialize(
            &mut self,
            params: &Option<serde_json::Value>,
        ) -> Result<serde_json::Value, McpError> {
            params
                .as_ref()
                .and_then(|value| value.get("protocolVersion"))
                .and_then(|value| value.as_str())
                .ok_or_else(|| {
                    McpError::invalid_params("Missing params.protocolVersion".to_string())
                })?;

            // `initialize` always negotiates legacy. Asking for the modern
            // revision (or any older legacy) still yields LEGACY_PROTOCOL_VERSION.
            self.legacy_session = true;

            Ok(serde_json::json!({
                "protocolVersion": LEGACY_PROTOCOL_VERSION,
                "capabilities": {
                    "tools": {},
                    "resources": {}
                },
                "serverInfo": server_info()
            }))
        }

        fn discover(&self) -> Result<serde_json::Value, McpError> {
            Ok(serde_json::json!({
                "resultType": "complete",
                "supportedVersions": [PROTOCOL_VERSION],
                "capabilities": {
                    "tools": {},
                    "resources": {}
                }
            }))
        }

        fn list_tools(&self) -> Result<serde_json::Value, McpError> {
            debug!("Listing tools");

            let mut catalog = serde_json::to_value(catalog::list_tools())
                .unwrap_or_else(|error| panic!("BUG: MCP tool catalog must serialize: {error}"));
            let tools = catalog
                .as_array_mut()
                .expect("BUG: catalog::list_tools serializes as an array");

            if self.config.write {
                tools.push(serde_json::json!({
                    "name": "add_spec",
                    "description": "Load Lemma source as one or more specs (persists). Prefer check first; check alone does not load. On failure returns structured diagnostics. After success, call source and present that formatted text in chat for user verify; do not paste the unformatted draft.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "code": {
                                "type": "string",
                                "description": "The complete Lemma code to add"
                            },
                            "attribute": {
                                "type": "string",
                                "description": "Source label (path or @owner/book), e.g. pricing.lemma"
                            }
                        },
                        "required": ["code", "attribute"]
                    }
                }));
                tools.push(serde_json::json!({
                    "name": "update_spec",
                    "description": "Replace identities in code for a source label (atomic upsert; Path/Dependency prune siblings). After success, call source and present that formatted text in chat for user verify; do not paste the unformatted draft.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "code": {
                                "type": "string",
                                "description": "The complete new Lemma source"
                            },
                            "attribute": {
                                "type": "string",
                                "description": "Source label (path or @owner/book), e.g. pricing.lemma"
                            },
                            "book": {
                                "type": "string",
                                "description": "When set, every staged spec book name must match"
                            }
                        },
                        "required": ["code", "attribute"]
                    }
                }));
                tools.push(serde_json::json!({
                    "name": "remove_spec",
                    "description": "Remove one spec version. Omit effective to remove the origin version; pass effective to remove that version.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "spec": {
                                "type": "string",
                                "description": "Name of the spec to remove"
                            },
                            "book": {
                                "type": "string",
                                "description": "Book qualifier when the spec is not in the default book"
                            },
                            "effective": {
                                "type": "string",
                                "description": "Effective datetime of the version to remove"
                            }
                        },
                        "required": ["spec"]
                    }
                }));
                tools.push(serde_json::json!({
                    "name": "clear",
                    "description": "Remove all specs.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {}
                    }
                }));
                tools.push(serde_json::json!({
                    "name": "install",
                    "description": "Download a book from LemmaBase (e.g. @iso/countries), persist under lemma_deps/, and load it. Pass force=true to overwrite an existing copy.",
                    "inputSchema": {
                        "type": "object",
                        "properties": {
                            "book": {
                                "type": "string",
                                "description": "LemmaBase book id, e.g. @iso/countries"
                            },
                            "force": {
                                "type": "boolean",
                                "description": "Overwrite if already present (default false)",
                                "default": false
                            }
                        },
                        "required": ["book"]
                    }
                }));
            }

            Ok(serde_json::json!({ "tools": catalog }))
        }

        fn list_resources(&self) -> Result<serde_json::Value, McpError> {
            Ok(serde_json::json!({ "resources": catalog::list_resources() }))
        }

        fn read_resource(
            &self,
            params: Option<serde_json::Value>,
        ) -> Result<serde_json::Value, McpError> {
            let params =
                params.ok_or_else(|| McpError::invalid_params("Missing params".to_string()))?;
            let uri = params["uri"]
                .as_str()
                .ok_or_else(|| McpError::invalid_params("Missing 'uri' field".to_string()))?;
            let text = catalog::read_resource(uri)
                .map_err(|error| McpError::invalid_params(error.to_string()))?;
            Ok(serde_json::json!({
                "contents": [{
                    "uri": uri,
                    "mimeType": "text/plain",
                    "text": text
                }]
            }))
        }

        fn call_tool(
            &mut self,
            params: Option<serde_json::Value>,
        ) -> Result<serde_json::Value, McpError> {
            let params =
                params.ok_or_else(|| McpError::invalid_params("Missing params".to_string()))?;

            let tool_name = params["name"]
                .as_str()
                .ok_or_else(|| McpError::invalid_params("Missing tool name".to_string()))?;

            let arguments = params
                .get("arguments")
                .ok_or_else(|| McpError::invalid_params("Missing arguments".to_string()))?;

            debug!("Calling tool: {}", tool_name);

            match tool_name {
                "add_spec" | "update_spec" | "remove_spec" | "clear" | "install"
                    if !self.config.write =>
                {
                    Err(McpError::invalid_params(
                        "Write tools are disabled. Start the server with --write to enable them."
                            .to_string(),
                    ))
                }
                "add_spec" => self.tool_add_spec(arguments),
                "update_spec" => self.tool_update_spec(arguments),
                "remove_spec" => self.tool_remove_spec(arguments),
                "clear" => self.tool_clear(),
                "install" => self.tool_install(arguments),
                "run" | "evaluate" => map_tool_result(tools::evaluate(&self.engine, arguments)),
                "specs" => map_tool_result(tools::specs(&self.engine, arguments)),
                "show" => map_tool_result(tools::show(&self.engine, arguments)),
                "source" => map_tool_result(tools::source(&self.engine, arguments)),
                "check" => map_tool_result(tools::check(arguments)),
                "guide" => map_tool_result(tools::guide(arguments)),
                other => Err(McpError::invalid_params(format!("unknown tool '{other}'"))),
            }
        }

        fn tool_add_spec(
            &mut self,
            args: &serde_json::Value,
        ) -> Result<serde_json::Value, McpError> {
            self.write_source(args, false)
        }

        fn tool_update_spec(
            &mut self,
            args: &serde_json::Value,
        ) -> Result<serde_json::Value, McpError> {
            self.write_source(args, true)
        }

        fn write_source(
            &mut self,
            args: &serde_json::Value,
            update: bool,
        ) -> Result<serde_json::Value, McpError> {
            let (code, origin) = Self::parse_code_and_source(args)?;
            let path = self.disk_path(&origin)?;
            let label = origin.to_string();
            let exists = self.engine.specs().any(|spec| spec.location.file == label);
            if !update && (exists || path.is_file()) {
                return map_tool_result(Err(ToolError::diagnostics(
                    lemma_engine::Error::DuplicateDocument { path: label },
                    &[],
                )));
            }
            let mut candidate = self.engine.clone();
            let doc = (label.as_str(), code);
            let result = if exists {
                candidate.replace(&label, code)
            } else {
                match &origin {
                    SourceType::Dependency(id) => candidate.load_in(id, doc),
                    _ => candidate.load(doc),
                }
                .and_then(|()| candidate.validate().map_err(lemma_engine::Error::Multiple))
            };
            if let Err(error) = result {
                return map_tool_result(Err(ToolError::compilation(
                    crate::workspace::CompilationFailure::rejected(&candidate, error, &label, code),
                )));
            }
            if let Some(book) = args["book"]
                .as_str()
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                if candidate
                    .specs()
                    .filter(|s| s.location.file == label)
                    .any(|s| s.book.as_deref() != Some(book))
                {
                    return Err(McpError::invalid_params(format!(
                        "Source does not declare book '{book}'"
                    )));
                }
            }
            let formatted = Self::formatted_persist_source(code, &origin);
            if formatted != code {
                if let Err(error) = candidate.replace(&label, &formatted) {
                    return map_tool_result(Err(ToolError::compilation(
                        crate::workspace::CompilationFailure::rejected(
                            &candidate, error, &label, &formatted,
                        ),
                    )));
                }
            }
            atomic_write(&path, &formatted).map_err(|error| {
                McpError::internal_error(format!(
                    "Failed to persist source to {}: {error}",
                    path.display()
                ))
            })?;
            self.engine = candidate;
            Ok(text_content(
                if update {
                    "Spec updated successfully."
                } else {
                    "Spec added successfully."
                }
                .into(),
            ))
        }

        fn tool_remove_spec(
            &mut self,
            args: &serde_json::Value,
        ) -> Result<serde_json::Value, McpError> {
            let spec = args["spec"]
                .as_str()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| McpError::invalid_params("Missing 'spec' field".to_string()))?;

            let book = args["book"]
                .as_str()
                .map(str::trim)
                .filter(|s| !s.is_empty());

            let effective = match tools::resolve_effective(args) {
                Ok(date) => date,
                Err(error) => return map_tool_result(Err(error)),
            };
            let target: lemma_engine::SpecName = match book {
                Some(book) => (book, spec).into(),
                None => spec.into(),
            };
            let selected = match self.engine.declaration(target, &effective) {
                Ok(selected) => selected,
                Err(error) => return map_tool_result(Err(ToolError::diagnostics(error, &[]))),
            };
            let label = &selected.location.file;
            let source_type = selected
                .declaration
                .source_type
                .as_ref()
                .expect("BUG: parsed declaration has a source");
            let path = self.disk_path(source_type)?;
            let mut candidate = self.engine.clone();
            let mut parsed = lemma_engine::parsing::parse(
                &selected.source,
                source_type.clone(),
                &lemma_engine::ResourceLimits::representation(),
            )
            .expect("BUG: active source must parse");
            parsed.books.retain(|_, specs| {
                specs.retain(|declaration| {
                    declaration.start_line != selected.declaration.start_line
                });
                !specs.is_empty()
            });
            let siblings = !parsed.books.is_empty();
            let remaining = lemma_engine::formatting::format_parse_result(&parsed);
            let result = if siblings {
                candidate.replace(label, &remaining)
            } else {
                candidate.remove(label)
            };
            if let Err(error) = result {
                return map_tool_result(Err(ToolError::compilation(
                    crate::workspace::CompilationFailure::rejected(
                        &candidate, error, label, &remaining,
                    ),
                )));
            }
            if siblings {
                atomic_write(&path, &remaining)
            } else {
                fs::remove_file(&path)
            }
            .map_err(|e| {
                McpError::internal_error(format!(
                    "Failed to persist remove to {}: {e}",
                    path.display()
                ))
            })?;
            self.engine = candidate;
            info!("Spec '{spec}' removed");

            Ok(serde_json::json!({
                "content": [{
                    "type": "text",
                    "text": format!("Spec '{spec}' removed.")
                }]
            }))
        }

        fn tool_clear(&mut self) -> Result<serde_json::Value, McpError> {
            for path in Self::workspace_lemma_files(&self.workdir)? {
                match fs::remove_file(&path) {
                    Ok(()) => {}
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => {
                        return Err(McpError::internal_error(format!(
                            "Failed to delete {}: {e}",
                            path.display()
                        )));
                    }
                }
            }

            self.engine = Engine::new();
            info!("Engine cleared");

            Ok(serde_json::json!({
                "content": [{
                    "type": "text",
                    "text": "Removed all specs."
                }]
            }))
        }

        /// Every `.lemma` file under `workdir` (or `workdir` itself when it is a file).
        fn workspace_lemma_files(workdir: &Path) -> Result<Vec<PathBuf>, McpError> {
            if workdir.is_file() {
                return Ok(vec![workdir.to_path_buf()]);
            }
            if !workdir.is_dir() {
                return Ok(Vec::new());
            }
            let mut paths = Vec::new();
            for entry in walkdir::WalkDir::new(workdir) {
                let entry = entry.map_err(|e| {
                    McpError::internal_error(format!("Failed to walk workspace during clear: {e}"))
                })?;
                if entry.file_type().is_file()
                    && entry.path().extension().and_then(|s| s.to_str()) == Some("lemma")
                {
                    paths.push(entry.path().to_path_buf());
                }
            }
            Ok(paths)
        }

        fn tool_install(
            &mut self,
            args: &serde_json::Value,
        ) -> Result<serde_json::Value, McpError> {
            let book = args["book"]
                .as_str()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| McpError::invalid_params("Missing 'book' field".to_string()))?;

            let force = match args.get("force") {
                None => false,
                Some(v) => v.as_bool().ok_or_else(|| {
                    McpError::invalid_params("'force' must be a boolean".to_string())
                })?,
            };

            let outcome = crate::install::install_registry_dependency(
                &self.workdir,
                book,
                force,
                &self.transport,
            );

            let (relative_path, freshly_written) = match outcome {
                Ok(crate::install::InstallOutcome::AlreadyUpToDate { relative_path, .. }) => {
                    (relative_path, false)
                }
                Ok(crate::install::InstallOutcome::Written { relative_path, .. }) => {
                    (relative_path, true)
                }
                Err(
                    crate::install::InstallError::Plan(load_err)
                    | crate::install::InstallError::UnparseableRegistry(load_err)
                    | crate::install::InstallError::UnparseableCache(load_err),
                ) => {
                    return map_tool_result(Err(ToolError::compilation(load_err)));
                }
                Err(crate::install::InstallError::Registry(error)) => {
                    return Err(McpError::internal_error(format!(
                        "LemmaBase error for {book}: {error}"
                    )));
                }
                Err(
                    error @ (crate::install::InstallError::Conflict { .. }
                    | crate::install::InstallError::Io(_)
                    | crate::install::InstallError::Workspace(_)),
                ) => {
                    return Err(McpError::invalid_params(error.to_string()));
                }
            };

            self.engine = match crate::workspace::compile_workspace(&self.workdir) {
                Ok(engine) => engine,
                Err(error) => match error.downcast::<crate::workspace::CompilationFailure>() {
                    Ok(failure) => return map_tool_result(Err(ToolError::compilation(failure))),
                    Err(error) => return Err(McpError::internal_error(error.to_string())),
                },
            };
            let message = if freshly_written {
                format!("Installed {} -> {}", book, relative_path.display())
            } else {
                format!(
                    "Already up to date: {} -> {}",
                    book,
                    relative_path.display()
                )
            };
            info!("{message}");
            Ok(serde_json::json!({
                "content": [{ "type": "text", "text": message }]
            }))
        }

        fn parse_code_and_source(args: &serde_json::Value) -> Result<(&str, SourceType), McpError> {
            let code = args["code"]
                .as_str()
                .ok_or_else(|| McpError::invalid_params("Missing 'code' field".to_string()))?;

            if code.trim().is_empty() {
                return Err(McpError::invalid_params(
                    "Lemma source cannot be empty".to_string(),
                ));
            }

            let attribute = args["attribute"]
                .as_str()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| McpError::invalid_params("Missing 'attribute' field".to_string()))?;

            let source_type =
                SourceType::from_binding_label(attribute).map_err(McpError::invalid_params)?;

            Ok((code, source_type))
        }
    }

    /// Result of reading one stdin line under a byte cap.
    enum CappedLine {
        Eof,
        Line(String),
        /// Line exceeded the cap; its bytes were consumed up to and including
        /// the terminating newline so the stream stays in sync.
        TooLong,
        /// Line was within the cap but is not valid UTF-8.
        InvalidUtf8,
    }

    /// Read one `\n`-terminated line, buffering at most `cap` bytes. Oversized
    /// lines are drained (not buffered) and reported as `TooLong`. A trailing
    /// `\r` is stripped, matching `BufRead::lines`.
    fn read_line_capped(reader: &mut impl BufRead, cap: usize) -> io::Result<CappedLine> {
        let mut buf: Vec<u8> = Vec::new();
        let mut over_cap = false;
        loop {
            let (consume_len, line_done) = {
                let available = reader.fill_buf()?;
                if available.is_empty() {
                    if buf.is_empty() && !over_cap {
                        return Ok(CappedLine::Eof);
                    }
                    (0, true)
                } else if let Some(pos) = available.iter().position(|&b| b == b'\n') {
                    if !over_cap {
                        if buf.len() + pos > cap {
                            over_cap = true;
                        } else {
                            buf.extend_from_slice(&available[..pos]);
                        }
                    }
                    (pos + 1, true)
                } else {
                    if !over_cap {
                        if buf.len() + available.len() > cap {
                            over_cap = true;
                        } else {
                            buf.extend_from_slice(available);
                        }
                    }
                    (available.len(), false)
                }
            };
            reader.consume(consume_len);
            if line_done {
                if over_cap {
                    return Ok(CappedLine::TooLong);
                }
                if buf.last() == Some(&b'\r') {
                    buf.pop();
                }
                return match String::from_utf8(buf) {
                    Ok(s) => Ok(CappedLine::Line(s)),
                    Err(_) => Ok(CappedLine::InvalidUtf8),
                };
            }
        }
    }

    /// One work item for the sequential MCP worker. Reply channel is oneshot:
    /// if the caller times out and drops the receiver, a late send fails and
    /// the worker continues to the next request.
    struct McpWork {
        request: McpRequest,
        reply: std::sync::mpsc::Sender<Option<McpResponse>>,
    }

    /// Handle to the sequential MCP worker that owns `Engine`.
    #[derive(Clone)]
    pub(crate) struct McpDispatcher {
        work_tx: std::sync::mpsc::Sender<McpWork>,
        request_timeout: Duration,
    }

    impl McpDispatcher {
        pub(crate) fn spawn(engine: Engine, config: McpConfig, workdir: PathBuf) -> Self {
            let request_timeout = config.request_timeout;

            let transport = crate::install::ReqwestTransport::new();
            let (work_tx, work_rx) = std::sync::mpsc::channel::<McpWork>();
            std::thread::spawn(move || {
                let mut server = McpServer::new(engine, config, workdir, transport);
                for work in work_rx {
                    let response = server.handle_request(work.request);
                    if let Err(late) = work.reply.send(response) {
                        debug!("MCP request already timed out; dropped reply {:?}", late.0);
                    }
                }
            });
            Self {
                work_tx,
                request_timeout,
            }
        }

        /// Dispatch a parsed request to the worker and wait up to `request_timeout`.
        /// On timeout: drop the oneshot receiver (late worker reply discarded) and
        /// return a JSON-RPC timeout error for requests; `None` for notifications.
        pub(crate) fn dispatch(
            &self,
            request: McpRequest,
        ) -> Result<Option<McpResponse>, anyhow::Error> {
            let request_id = request.id.clone();
            let is_notification = request_id.is_none();
            let (reply_tx, reply_rx) = std::sync::mpsc::channel();
            self.work_tx
                .send(McpWork {
                    request,
                    reply: reply_tx,
                })
                .map_err(|_| anyhow::anyhow!("BUG: MCP worker thread exited"))?;
            match reply_rx.recv_timeout(self.request_timeout) {
                Ok(response) => Ok(response),
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    // Drop reply_rx by leaving this scope; worker late send fails.
                    error!(
                        "request timed out after {}s",
                        self.request_timeout.as_secs()
                    );
                    Ok(if is_notification {
                        None
                    } else {
                        Some(error_response(
                            request_id,
                            McpError::internal_error(format!(
                                "Request timed out after {}s",
                                self.request_timeout.as_secs()
                            )),
                        ))
                    })
                }
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    anyhow::bail!("BUG: MCP worker thread exited mid-request")
                }
            }
        }
    }

    pub fn start_server(engine: Engine, config: McpConfig, workdir: &Path) -> Result<()> {
        tracing_subscriber::fmt()
            .with_env_filter(
                tracing_subscriber::EnvFilter::try_from_default_env()
                    .unwrap_or_else(|_| "lemma_mcp=info".into()),
            )
            .with_writer(io::stderr)
            .init();

        info!("Starting Lemma MCP server v{}", SERVER_VERSION);
        info!("Protocol version: {}", PROTOCOL_VERSION);
        if config.write {
            info!("Write mode enabled (--write)");
        } else {
            info!("Read-only mode (default)");
        }

        let max_request_bytes = config.max_request_bytes;
        let dispatcher = McpDispatcher::spawn(engine, config, workdir.to_path_buf());

        let mut stdin = io::stdin().lock();
        let mut stdout = io::stdout();

        loop {
            let line = match read_line_capped(&mut stdin, max_request_bytes)? {
                CappedLine::Eof => break,
                CappedLine::Line(line) => line,
                CappedLine::TooLong => {
                    error!("stdin line exceeds {} bytes, rejected", max_request_bytes);
                    let response = error_response(
                        None,
                        McpError::parse_error(format!(
                            "Request line exceeds {max_request_bytes} bytes"
                        )),
                    );
                    writeln!(stdout, "{}", serde_json::to_string(&response)?)?;
                    stdout.flush()?;
                    continue;
                }
                CappedLine::InvalidUtf8 => {
                    error!("stdin line is not valid UTF-8, rejected");
                    let response = error_response(
                        None,
                        McpError::parse_error("Request line is not valid UTF-8".to_string()),
                    );
                    writeln!(stdout, "{}", serde_json::to_string(&response)?)?;
                    stdout.flush()?;
                    continue;
                }
            };

            if line.trim().is_empty() {
                continue;
            }

            debug!("Received: {}", line);

            // Parse error responds with id: null (JSON-RPC 2.0 §4.2). For
            // any successfully-parsed notification, handle_request returns
            // None and we MUST NOT write anything back.
            let response = match serde_json::from_str::<McpRequest>(&line) {
                Ok(request) => dispatcher.dispatch(request)?,
                Err(e) => {
                    error!("Parse error: {}", e);
                    Some(error_response(
                        None,
                        McpError::parse_error(format!("Parse error: {e}")),
                    ))
                }
            };

            if let Some(response) = response {
                let response_json = serde_json::to_string(&response)?;
                writeln!(stdout, "{}", response_json)?;
                stdout.flush()?;
                debug!("Sent response");
            } else {
                debug!("No response (notification)");
            }
        }

        info!("MCP server shutting down");
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        use crate::fixture_transport::FixtureTransport;
        fn server() -> McpServer<FixtureTransport> {
            McpServer::new(
                Engine::new(),
                McpConfig::default(),
                std::env::temp_dir(),
                FixtureTransport,
            )
        }

        fn write_server(workdir: PathBuf) -> McpServer<FixtureTransport> {
            McpServer::new(
                Engine::new(),
                McpConfig {
                    write: true,
                    ..McpConfig::default()
                },
                workdir,
                FixtureTransport,
            )
        }

        fn request_meta() -> serde_json::Value {
            serde_json::json!({
                "io.modelcontextprotocol/protocolVersion": PROTOCOL_VERSION,
                "io.modelcontextprotocol/clientInfo": {
                    "name": "lemma-mcp-test",
                    "version": "0"
                },
                "io.modelcontextprotocol/clientCapabilities": {}
            })
        }

        fn parse(line: &str) -> McpRequest {
            let mut value: serde_json::Value =
                serde_json::from_str(line).expect("test fixture must be valid JSON-RPC");
            if value.get("id").is_some() {
                let params = value
                    .as_object_mut()
                    .expect("request object")
                    .entry("params")
                    .or_insert_with(|| serde_json::json!({}));
                if let Some(params) = params.as_object_mut() {
                    params.entry("_meta").or_insert_with(request_meta);
                }
            }
            serde_json::from_value(value).expect("test fixture must be valid JSON-RPC")
        }

        /// Deserialize the wire JSON as sent. Does not inject `_meta`.
        fn parse_as_sent(line: &str) -> McpRequest {
            serde_json::from_str(line).expect("test fixture must be valid JSON-RPC")
        }

        fn assert_legacy_initialize_result(resp: &McpResponse, expected_id: serde_json::Value) {
            assert_eq!(resp.id, Some(expected_id));
            assert!(
                resp.error.is_none(),
                "initialize must not error: {:?}",
                resp.error
            );
            let result = resp.result.as_ref().expect("InitializeResult");
            let negotiated = result["protocolVersion"].as_str().expect("protocolVersion");
            assert_eq!(
                negotiated, "2025-11-25",
                "initialize must negotiate legacy 2025-11-25, got: {negotiated}"
            );
            assert!(result["capabilities"]["tools"].is_object());
            assert!(result["capabilities"]["resources"].is_object());
            assert_eq!(result["serverInfo"]["name"], "lemma-mcp-server");
            assert!(result["serverInfo"]["version"]
                .as_str()
                .is_some_and(|v| !v.is_empty()));
        }

        #[test]
        fn initialize_without_meta_returns_legacy_result() {
            let mut s = server();
            let req = parse_as_sent(
                r#"{"jsonrpc":"2.0","id":0,"method":"initialize","params":{"protocolVersion":"2025-11-25","capabilities":{},"clientInfo":{"name":"lemma-mcp-test","version":"0"}}}"#,
            );
            let resp = s
                .handle_request(req)
                .expect("initialize must yield response");
            assert_legacy_initialize_result(&resp, serde_json::json!(0));
            assert_eq!(
                resp.result.as_ref().unwrap()["protocolVersion"],
                "2025-11-25"
            );
        }

        #[test]
        fn initialize_with_modern_meta_still_returns_legacy_result() {
            let mut s = server();
            let req = parse_as_sent(
                r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2026-07-28","capabilities":{},"clientInfo":{"name":"lemma-mcp-test","version":"0"},"_meta":{"io.modelcontextprotocol/protocolVersion":"2026-07-28","io.modelcontextprotocol/clientCapabilities":{},"io.modelcontextprotocol/clientInfo":{"name":"lemma-mcp-test","version":"0"}}}}"#,
            );
            let resp = s
                .handle_request(req)
                .expect("initialize must yield response");
            assert_legacy_initialize_result(&resp, serde_json::json!(1));
        }

        #[test]
        fn notification_returns_no_response() {
            let mut s = server();
            let req = parse(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
            assert!(s.handle_request(req).is_none());
        }

        #[test]
        fn notification_with_unknown_method_still_silent() {
            let mut s = server();
            let req = parse(r#"{"jsonrpc":"2.0","method":"some/random/notification"}"#);
            assert!(s.handle_request(req).is_none());
        }

        #[test]
        fn notification_with_bad_jsonrpc_version_silent() {
            let mut s = server();
            let req = parse(r#"{"jsonrpc":"1.0","method":"notifications/initialized"}"#);
            assert!(s.handle_request(req).is_none());
        }

        #[test]
        fn request_with_id_gets_response() {
            let mut s = server();
            let req = parse(r#"{"jsonrpc":"2.0","id":1,"method":"server/discover"}"#);
            let resp = s.handle_request(req).expect("request must yield response");
            assert_eq!(resp.id, Some(serde_json::json!(1)));
            assert!(resp.result.is_some());
            assert!(resp.error.is_none());
        }

        #[test]
        fn request_with_unknown_method_returns_method_not_found() {
            let mut s = server();
            let req = parse(r#"{"jsonrpc":"2.0","id":7,"method":"does/not/exist"}"#);
            let resp = s.handle_request(req).expect("request must yield response");
            assert_eq!(resp.id, Some(serde_json::json!(7)));
            assert_eq!(resp.error.as_ref().expect("error expected").code, -32601);
        }

        #[test]
        fn request_with_bad_jsonrpc_version_returns_invalid_request() {
            let mut s = server();
            let req = parse(r#"{"jsonrpc":"1.0","id":2,"method":"server/discover"}"#);
            let resp = s.handle_request(req).expect("request must yield response");
            assert_eq!(resp.error.as_ref().expect("error expected").code, -32600);
        }

        #[test]
        fn discover_advertises_tools_and_resources() {
            let mut s = server();
            let req = parse(r#"{"jsonrpc":"2.0","id":1,"method":"server/discover"}"#);
            let resp = s.handle_request(req).expect("request must yield response");
            let result = resp.result.expect("result expected");
            assert_eq!(result["supportedVersions"][0], PROTOCOL_VERSION);
            assert!(result["capabilities"]["tools"].is_object());
            assert!(result["capabilities"]["resources"].is_object());
            assert_eq!(
                result["_meta"]["io.modelcontextprotocol/serverInfo"]["name"],
                "lemma-mcp-server"
            );
        }

        fn tools_call(id: u64, name: &str, arguments: serde_json::Value) -> McpRequest {
            McpRequest {
                jsonrpc: "2.0".to_string(),
                id: Some(serde_json::json!(id)),
                method: "tools/call".to_string(),
                params: Some(serde_json::json!({
                    "name": name,
                    "arguments": arguments,
                    "_meta": request_meta(),
                })),
            }
        }

        #[test]
        fn install_writes_file_and_loads() {
            let dir = tempfile::tempdir().unwrap();
            let mut s = write_server(dir.path().to_path_buf());
            let resp = s
                .handle_request(tools_call(
                    1,
                    "install",
                    serde_json::json!({ "book": "@iso/countries" }),
                ))
                .expect("response");
            let text = resp.result.as_ref().unwrap()["content"][0]["text"]
                .as_str()
                .unwrap();
            assert!(text.contains("Installed @iso/countries"), "got: {text}");
            let dep_path = dir.path().join("lemma_deps/@iso/countries.lemma");
            assert!(dep_path.exists(), "must write {}", dep_path.display());
            assert!(fs::read_to_string(&dep_path)
                .unwrap()
                .contains("spec alpha2"));

            let specs = s
                .handle_request(tools_call(2, "specs", serde_json::json!({ "all": true })))
                .expect("specs");
            let specs_text = specs.result.as_ref().unwrap()["content"][0]["text"]
                .as_str()
                .unwrap();
            assert!(
                specs_text.contains("@iso/countries") && specs_text.contains("alpha2"),
                "got: {specs_text}"
            );
        }

        #[test]
        fn install_force_must_be_bool() {
            let dir = tempfile::tempdir().unwrap();
            let mut s = write_server(dir.path().to_path_buf());
            for bad in [serde_json::json!("true"), serde_json::json!(1)] {
                let resp = s
                    .handle_request(tools_call(
                        1,
                        "install",
                        serde_json::json!({ "book": "@iso/countries", "force": bad }),
                    ))
                    .expect("response");
                let err = resp.error.as_ref().expect("invalid_params");
                assert_eq!(err.code, -32602);
                assert!(err.message.contains("force"), "got: {}", err.message);
            }
        }

        #[test]
        fn install_skips_unchanged() {
            let dir = tempfile::tempdir().unwrap();
            let mut s = write_server(dir.path().to_path_buf());
            let first = s
                .handle_request(tools_call(
                    1,
                    "install",
                    serde_json::json!({ "book": "@iso/countries" }),
                ))
                .expect("response");
            assert!(first.result.as_ref().unwrap()["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("Installed"));

            let second = s
                .handle_request(tools_call(
                    2,
                    "install",
                    serde_json::json!({ "book": "@iso/countries" }),
                ))
                .expect("response");
            let skip = second.result.as_ref().unwrap()["content"][0]["text"]
                .as_str()
                .unwrap();
            assert!(skip.contains("Already up to date"), "got: {skip}");
        }

        #[test]
        fn install_missing_registry_spec_errors() {
            let dir = tempfile::tempdir().unwrap();
            let mut s = write_server(dir.path().to_path_buf());
            let resp = s
                .handle_request(tools_call(
                    1,
                    "install",
                    serde_json::json!({ "book": "@org/does-not-exist" }),
                ))
                .expect("response");
            let err = resp.error.as_ref().expect("registry miss");
            assert!(
                err.message.contains("@org/does-not-exist")
                    || err.message.contains("LemmaBase error"),
                "got: {}",
                err.message
            );
            assert!(!dir
                .path()
                .join("lemma_deps/@org/does-not-exist.lemma")
                .exists());
        }

        #[test]
        fn install_non_at_id_reaches_registry() {
            let dir = tempfile::tempdir().unwrap();
            let mut s = write_server(dir.path().to_path_buf());
            let resp = s
                .handle_request(tools_call(
                    1,
                    "install",
                    serde_json::json!({ "book": "not-a-registry-id" }),
                ))
                .expect("response");
            let err = resp.error.as_ref().expect("registry miss");
            assert!(
                err.message.contains("LemmaBase error")
                    || err.message.contains("must start with '@'")
                    || err.message.contains("not-a-registry-id"),
                "got: {}",
                err.message
            );
        }

        #[test]
        fn install_identical_content_elsewhere_conflicts_without_force() {
            let dir = tempfile::tempdir().unwrap();
            let fixture = fs::read_to_string(
                PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("..")
                    .join("engine")
                    .join("tests")
                    .join("registry_fixtures")
                    .join("@iso")
                    .join("countries.lemma"),
            )
            .unwrap();
            let other = dir.path().join("lemma_deps/@other/copy.lemma");
            fs::create_dir_all(other.parent().unwrap()).unwrap();
            fs::write(&other, &fixture).unwrap();

            let mut s = write_server(dir.path().to_path_buf());
            let resp = s
                .handle_request(tools_call(
                    1,
                    "install",
                    serde_json::json!({ "book": "@iso/countries" }),
                ))
                .expect("response");
            let err = resp.error.expect("overlapping foreign copy must conflict");
            assert!(
                err.message.contains("already exists") || err.message.contains("force"),
                "got: {}",
                err.message
            );
            assert!(!dir.path().join("lemma_deps/@iso/countries.lemma").exists());
        }

        fn read_all_capped(input: &[u8], cap: usize) -> Vec<CappedLine> {
            let mut reader = io::BufReader::with_capacity(8, input);
            let mut out = Vec::new();
            loop {
                let line = read_line_capped(&mut reader, cap).expect("in-memory read");
                let eof = matches!(line, CappedLine::Eof);
                out.push(line);
                if eof {
                    break;
                }
            }
            out
        }

        #[test]
        fn capped_reader_returns_lines_within_cap() {
            let lines = read_all_capped(b"hello\nworld\n", 100);
            assert!(matches!(&lines[0], CappedLine::Line(s) if s == "hello"));
            assert!(matches!(&lines[1], CappedLine::Line(s) if s == "world"));
            assert!(matches!(lines[2], CappedLine::Eof));
        }

        #[test]
        fn capped_reader_strips_trailing_cr() {
            let lines = read_all_capped(b"hello\r\n", 100);
            assert!(matches!(&lines[0], CappedLine::Line(s) if s == "hello"));
        }

        #[test]
        fn capped_reader_handles_final_line_without_newline() {
            let lines = read_all_capped(b"no newline", 100);
            assert!(matches!(&lines[0], CappedLine::Line(s) if s == "no newline"));
            assert!(matches!(lines[1], CappedLine::Eof));
        }

        #[test]
        fn capped_reader_rejects_over_cap_line_and_resyncs() {
            let mut input = vec![b'x'; 50];
            input.push(b'\n');
            input.extend_from_slice(b"ok\n");
            let lines = read_all_capped(&input, 10);
            assert!(matches!(lines[0], CappedLine::TooLong));
            assert!(
                matches!(&lines[1], CappedLine::Line(s) if s == "ok"),
                "stream must stay in sync after an oversized line"
            );
        }

        #[test]
        fn capped_reader_rejects_over_cap_line_at_eof_without_newline() {
            let input = vec![b'x'; 50];
            let lines = read_all_capped(&input, 10);
            assert!(matches!(lines[0], CappedLine::TooLong));
            assert!(matches!(lines[1], CappedLine::Eof));
        }

        #[test]
        fn capped_reader_reports_invalid_utf8() {
            let lines = read_all_capped(&[0xff, 0xfe, b'\n'], 100);
            assert!(matches!(lines[0], CappedLine::InvalidUtf8));
        }

        #[test]
        fn capped_reader_line_exactly_at_cap_is_accepted() {
            let mut input = vec![b'x'; 10];
            input.push(b'\n');
            let lines = read_all_capped(&input, 10);
            assert!(matches!(&lines[0], CappedLine::Line(s) if s.len() == 10));
        }

        #[test]
        fn disk_path_single_file_prefix_writes_workdir_file() {
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("tax.lemma");
            fs::write(&file, "spec tax\ndata rate: 0.1\nrule amount: rate * 100\n").unwrap();

            let mut s = write_server(file.clone());
            let resp = s
                .handle_request(tools_call(
                    1,
                    "update_spec",
                    serde_json::json!({
                        "attribute": "tax.lemma",
                        "code": "spec tax\ndata rate: 0.2\nrule amount: rate * 100\n"
                    }),
                ))
                .expect("response");
            assert!(
                resp.error.is_none(),
                "single-file update_spec must succeed: {:?}",
                resp.error
            );
            let on_disk = fs::read_to_string(&file).expect("tax.lemma");
            assert!(
                on_disk.contains("0.2"),
                "must write the workdir file itself, not tax.lemma/tax.lemma; got: {on_disk}"
            );
            assert!(
                !file.join("tax.lemma").exists(),
                "must not create nested tax.lemma/tax.lemma"
            );
        }

        #[test]
        fn validated_write_path_accepts_relative_file() {
            let workdir = Path::new("/tmp/lemma-workspace");
            let path = validated_write_path(workdir, Path::new("pricing.lemma"))
                .expect("relative path must be accepted");
            assert_eq!(path, PathBuf::from("/tmp/lemma-workspace/pricing.lemma"));
        }

        #[test]
        fn validated_write_path_rejects_parent_dir() {
            let err = validated_write_path(Path::new("/tmp/ws"), Path::new("../escape.lemma"))
                .expect_err(".. must be rejected");
            assert!(err.message.contains(".."));
        }

        #[test]
        fn validated_write_path_rejects_absolute() {
            let err = validated_write_path(Path::new("/tmp/ws"), Path::new("/etc/passwd"))
                .expect_err("absolute path must be rejected");
            assert!(err.message.contains("relative"));
        }

        #[test]
        fn atomic_write_round_trip() {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("out.lemma");
            atomic_write(&path, "spec x\ndata a: 1\n").unwrap();
            assert_eq!(fs::read_to_string(&path).unwrap(), "spec x\ndata a: 1\n");
            assert!(
                !dir.path().join(".out.lemma.tmp").exists(),
                "temp file must be cleaned up"
            );
        }
    }
}

pub use imp::start_server;
pub use imp::McpConfig;
pub(crate) use imp::{
    error_response, requested_protocol_version, McpDispatcher, McpError, McpRequest, McpResponse,
    HEADER_MISMATCH, LEGACY_PROTOCOL_VERSION, PROTOCOL_VERSION, SERVER_VERSION,
    UNSUPPORTED_PROTOCOL_VERSION,
};
