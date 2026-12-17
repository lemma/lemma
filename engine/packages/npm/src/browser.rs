//! Browser transport for the shared Lemma language server.

use crate::lsp::server::LemmaLanguageServer;
use futures::stream::{StreamExt, TryStreamExt};
use tokio_util::compat::{FuturesAsyncReadCompatExt, FuturesAsyncWriteCompatExt};
use tower_lsp_server::{LspService, Server};
use wasm_bindgen::{prelude::*, JsCast};
use wasm_bindgen_futures::stream::JsStream;

#[wasm_bindgen]
pub struct ServerConfig {
    into_server: js_sys::AsyncIterator,
    from_server: web_sys::WritableStream,
}

#[wasm_bindgen]
impl ServerConfig {
    #[wasm_bindgen(constructor)]
    pub fn new(into_server: js_sys::AsyncIterator, from_server: web_sys::WritableStream) -> Self {
        Self {
            into_server,
            from_server,
        }
    }
}

/// Read LSP frames from an async iterator and write replies to a browser stream.
#[wasm_bindgen]
pub async fn serve(config: ServerConfig) -> Result<(), JsValue> {
    console_error_panic_hook::set_once();
    let input = JsStream::from(config.into_server)
        .map(|item| {
            item.map_err(|_| std::io::Error::from(std::io::ErrorKind::Other))?
                .dyn_into::<js_sys::Uint8Array>()
                .map(|bytes| bytes.to_vec())
                .map_err(|_| std::io::Error::from(std::io::ErrorKind::InvalidData))
        })
        .into_async_read();
    let stream = wasm_streams::WritableStream::from_raw(config.from_server.unchecked_into());
    let output = stream.try_into_async_write().map_err(|err| err.0)?;
    let (service, messages) = LspService::new(LemmaLanguageServer::new);
    Server::new(input.compat(), output.compat_write(), messages)
        .serve(service)
        .await;
    Ok(())
}
