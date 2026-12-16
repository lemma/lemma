use std::io::{self, Write};

use lemma_engine::{compile, ResourceLimits, Selection};
use lemma_wasm_smoke::{verify, verify_large, LARGE, LIMITS};

fn main() {
    let large = std::env::args().nth(1).as_deref() == Some("--large");
    let bytes = compile(
        "payroll.lemma",
        "spec adjustment
data bonus: number
spec payroll
uses award: adjustment
rule award_amount: award.bonus
data hours: number
data extras: adjustment list
rule pay: hours * 20
rule bonuses: extras -> sum bonus
rule repeated: extras -> with extras
rule doubled: repeated -> sum bonus
rule kept: extras -> top 4294967296 -> count",
        Selection {
            repository: None,
            name: "payroll",
            instant: 0,
        },
        if large { LARGE } else { LIMITS },
        &ResourceLimits::default(),
    )
    .expect("compile payroll")
    .into_bytes()
    .expect("encode payroll");
    if large {
        verify_large(&bytes);
    } else {
        verify(&bytes);
    }
    io::stdout()
        .write_all(&bytes)
        .expect("write payroll artifact");
}
