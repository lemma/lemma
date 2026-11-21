//! The intermediate program both evaluators are built from.
//!
//! Definition 0 is the root; definition 1 (`INNER`) is the definition the root applies.
//! Parameter, result and binder indices are positions in these lists, so the Rust
//! and the Lean program built from one `Program` agree on every index.

use std::fmt::Write as _;

/// The definition the root applies and projects.
pub const INNER: usize = 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ty {
    Num,
    Bool,
    /// An instance of `INNER`.
    Inner,
}

impl Ty {
    pub fn name(self) -> &'static str {
        match self {
            Ty::Num => "number",
            Ty::Bool => "bool",
            Ty::Inner => "inner",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpKind {
    Add,
    Sub,
    Mul,
    Div,
    Gt,
    Lt,
    Ge,
    Le,
    Is,
    IsNot,
    Not,
}

impl OpKind {
    pub fn symbol(self) -> &'static str {
        match self {
            OpKind::Add => "+",
            OpKind::Sub => "-",
            OpKind::Mul => "*",
            OpKind::Div => "/",
            OpKind::Gt => ">",
            OpKind::Lt => "<",
            OpKind::Ge => ">=",
            OpKind::Le => "<=",
            OpKind::Is => "is",
            OpKind::IsNot => "is not",
            OpKind::Not => "not",
        }
    }

    pub fn lean_name(self) -> &'static str {
        match self {
            OpKind::Add => "add",
            OpKind::Sub => "sub",
            OpKind::Mul => "mul",
            OpKind::Div => "div",
            OpKind::Gt => "gt",
            OpKind::Lt => "lt",
            OpKind::Ge => "ge",
            OpKind::Le => "le",
            OpKind::Is => "is",
            OpKind::IsNot => "is_not",
            OpKind::Not => "not",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FoldKind {
    Sum,
    Avg,
    Product,
    Min,
    Max,
    Count,
    Any,
    All,
}

impl FoldKind {
    pub fn name(self) -> &'static str {
        match self {
            FoldKind::Sum => "sum",
            FoldKind::Avg => "avg",
            FoldKind::Product => "product",
            FoldKind::Min => "min",
            FoldKind::Max => "max",
            FoldKind::Count => "count",
            FoldKind::Any => "any",
            FoldKind::All => "all",
        }
    }
}

/// A list operator with a binder: `map`, `fold`, `filter` and `find`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListOp {
    Map,
    Fold(FoldKind),
    Filter,
    Find,
}

impl ListOp {
    pub fn name(self) -> &'static str {
        match self {
            ListOp::Map => "map",
            ListOp::Fold(kind) => kind.name(),
            ListOp::Filter => "filter",
            ListOp::Find => "find",
        }
    }
}

#[derive(Debug, Clone)]
pub enum Expr {
    Num(i64, i64),
    Bool(bool),
    Veto(Option<String>),
    Param {
        def: usize,
        index: usize,
    },
    Result {
        def: usize,
        index: usize,
    },
    Bound(usize),
    Op(OpKind, Vec<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Choose(Box<Expr>, Vec<(Expr, Expr)>),
    IsVeto(Box<Expr>),
    /// An application of `def`, named `name` in the key paths.
    Apply {
        def: usize,
        name: String,
        args: Vec<(usize, Expr)>,
    },
    Project(Box<Expr>, String),
    /// A list literal; the element type types the empty list.
    List(Vec<Expr>, Ty),
    Binding {
        op: ListOp,
        list: Box<Expr>,
        binder: usize,
        body: Box<Expr>,
    },
    First(Box<Expr>),
    Last(Box<Expr>),
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: Ty,
    pub default: Option<Expr>,
    pub minimum: Option<i64>,
    pub maximum: Option<i64>,
}

#[derive(Debug, Clone)]
pub struct ResultDecl {
    pub name: String,
    pub ty: Ty,
    pub body: Expr,
}

#[derive(Debug, Clone)]
pub struct Def {
    pub name: String,
    pub params: Vec<Param>,
    pub results: Vec<ResultDecl>,
}

#[derive(Debug, Clone)]
pub struct Program {
    pub defs: Vec<Def>,
    pub binders: Vec<String>,
}

impl Program {
    /// The program as readable text, one declaration per line.
    pub fn render(&self) -> String {
        let mut out = String::new();
        for def in &self.defs {
            writeln!(out, "spec {}", def.name).expect("BUG: writing to a String");
            for param in &def.params {
                let mut line = format!("  data {}: {}", param.name, param.ty.name());
                if let Some(minimum) = param.minimum {
                    write!(line, " -> minimum {minimum}").expect("BUG: writing to a String");
                }
                if let Some(maximum) = param.maximum {
                    write!(line, " -> maximum {maximum}").expect("BUG: writing to a String");
                }
                if let Some(default) = &param.default {
                    write!(line, " -> default {}", self.expr(default))
                        .expect("BUG: writing to a String");
                }
                writeln!(out, "{line}").expect("BUG: writing to a String");
            }
            for result in &def.results {
                writeln!(
                    out,
                    "  rule {}: {} = {}",
                    result.name,
                    result.ty.name(),
                    self.expr(&result.body)
                )
                .expect("BUG: writing to a String");
            }
        }
        out
    }

    pub fn expr(&self, expr: &Expr) -> String {
        let list = |items: &[Expr]| {
            items
                .iter()
                .map(|item| self.expr(item))
                .collect::<Vec<_>>()
                .join(", ")
        };
        match expr {
            Expr::Num(numer, 1) => numer.to_string(),
            Expr::Num(numer, denom) => format!("{numer}/{denom}"),
            Expr::Bool(value) => value.to_string(),
            Expr::Veto(None) => "veto".to_string(),
            Expr::Veto(Some(message)) => format!("veto \"{message}\""),
            Expr::Param { def, index } => self.defs[*def].params[*index].name.clone(),
            Expr::Result { def, index } => self.defs[*def].results[*index].name.clone(),
            Expr::Bound(binder) => self.binders[*binder].clone(),
            Expr::Op(OpKind::Not, operands) => format!("(not {})", list(operands)),
            Expr::Op(op, operands) => match operands.as_slice() {
                [left, right] => {
                    format!("({} {} {})", self.expr(left), op.symbol(), self.expr(right))
                }
                _ => panic!(
                    "BUG: binary operator {op:?} with {} operands",
                    operands.len()
                ),
            },
            Expr::And(operands) => format!("and({})", list(operands)),
            Expr::Or(operands) => format!("or({})", list(operands)),
            Expr::Choose(default, branches) => {
                let mut text = self.expr(default);
                for (condition, body) in branches {
                    write!(
                        text,
                        " unless {} then {}",
                        self.expr(condition),
                        self.expr(body)
                    )
                    .expect("BUG: writing to a String");
                }
                format!("({text})")
            }
            Expr::IsVeto(operand) => format!("({} is veto)", self.expr(operand)),
            Expr::Apply { def, name, args } => format!(
                "{}@{}({})",
                self.defs[*def].name,
                name,
                args.iter()
                    .map(|(index, arg)| format!(
                        "{}: {}",
                        self.defs[*def].params[*index].name,
                        self.expr(arg)
                    ))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Expr::Project(record, field) => format!("{}.{field}", self.expr(record)),
            Expr::List(elements, ty) if elements.is_empty() => format!("[]: {}", ty.name()),
            Expr::List(elements, _) => format!("[{}]", list(elements)),
            Expr::Binding {
                op,
                list,
                binder,
                body,
            } => format!(
                "{}({} in {} => {})",
                op.name(),
                self.binders[*binder],
                self.expr(list),
                self.expr(body)
            ),
            Expr::First(list) => format!("first({})", self.expr(list)),
            Expr::Last(list) => format!("last({})", self.expr(list)),
        }
    }
}
