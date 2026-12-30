//! Load, run, and format-check every ```lemma fence in repo markdown and text files.
//!
//! Consecutive ```lemma fences separated only by whitespace load as one
//! workspace source (so multi-spec examples may stay in separate visual blocks).
//! Format checks each visual fence on its own via `lemma format` / `format_lemma_fences_in_text`.

use lemma_cli::doc_fences::{
    extract_lemma_fences, format_lemma_fences_in_text, group_whitespace_adjacent_fences, LemmaFence,
};
use lemma_engine::{Data, Engine, SpecName};

use std::path::{Path, PathBuf};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..")
}

fn collect_markdown_and_text_files(root: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    // `.parents(false)`: only this repo's ignore rules. Parent dirs (e.g. a
    // Cursor worktree under `~/.cursor/` with a blanket `*` gitignore) must
    // not hide every markdown file from the walk.
    for entry in ignore::WalkBuilder::new(root)
        .hidden(true)
        .git_ignore(true)
        .git_global(false)
        .git_exclude(false)
        .require_git(false)
        .parents(false)
        .build()
    {
        let entry = entry.unwrap_or_else(|e| panic!("walk {}: {e}", root.display()));
        let path = entry.path();
        let is_md = path.extension().is_some_and(|e| e == "md");
        let is_txt = path.extension().is_some_and(|e| e == "txt");
        if path.is_file() && (is_md || is_txt) {
            files.push(path.to_path_buf());
        }
    }
    files.sort();
    files
}

fn load_fences(content: &str) -> Vec<LemmaFence> {
    group_whitespace_adjacent_fences(content, extract_lemma_fences(content))
}

fn fence_label(path: &Path, line: usize) -> String {
    format!("{}:{line}", path.display())
}

fn evaluate_fence(path: &Path, fence: &LemmaFence) -> anyhow::Result<()> {
    let label = fence_label(path, fence.line);
    let mut engine = Engine::with_tests();
    engine.load((label.as_str(), fence.content.as_str()))?;
    lemma_cli::install::resolve(&mut engine, &FixtureTransport)?;
    if engine.test_specs().next().is_some() {
        for test in engine.run_tests(None)? {
            if let Some(failure) = test.failure {
                anyhow::bail!(
                    "{}.{} at line {} in the code block failed\n{}",
                    test.spec,
                    test.name,
                    test.line,
                    failure.explanation
                );
            }
        }
    }
    for spec in engine.specs().filter(|spec| spec.dependency.is_none()) {
        let name = spec.declaration.name.as_str();
        let target: SpecName = match spec.book.as_deref() {
            Some(book) => (book, name).into(),
            None => name.into(),
        };
        let date = spec
            .declaration
            .effective_from()
            .cloned()
            .unwrap_or_else(lemma_cli::openapi::now);
        let plan = engine.plan(target)?;
        plan.evaluate(&date.to_string(), &date.to_string(), Data::new())?;
    }
    Ok(())
}

#[test]
fn all_lemma_fences_load_and_run() {
    let root = workspace_root();
    let files = collect_markdown_and_text_files(&root);
    let mut failures = Vec::new();
    for path in files {
        let content = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        for fence in load_fences(&content) {
            if let Err(error) = evaluate_fence(&path, &fence) {
                failures.push(format!("{}:{}: {error}", path.display(), fence.line));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn all_lemma_fences_are_formatted() {
    let root = workspace_root();
    let files = collect_markdown_and_text_files(&root);
    for path in files {
        let content = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        if !content.contains("```lemma") {
            continue;
        }
        let formatted = format_lemma_fences_in_text(&content).unwrap_or_else(|e| {
            panic!(
                "{}:{}: format ```lemma fence failed: {}",
                path.display(),
                e.fence_line,
                e.error
            )
        });
        assert_eq!(
            content,
            formatted,
            "{} has unformatted ```lemma fences; run `lemma format`",
            path.display()
        );
    }
}

#[test]
fn consecutive_whitespace_separated_fences_group() {
    let file = "\
```lemma
spec a
data x: 1
```

```lemma
spec b
uses a
rule r: a.x
```

prose here

```lemma
spec c
data y: 2
```
";
    let groups = load_fences(file);
    assert_eq!(groups.len(), 2, "got {} groups", groups.len());
    assert!(groups[0].content.contains("spec a") && groups[0].content.contains("spec b"));
    assert!(groups[1].content.contains("spec c"));
    assert!(!groups[1].content.contains("spec a"));
}

#[path = "../support/fixture_transport.rs"]
mod fixture_transport;
use fixture_transport::FixtureTransport;
