//! Portable Core programs. Lists carry their own lengths. No field in the
//! payload declares an allocation capacity. Derived indexes are rebuilt on load.
use super::{
    Artifact, Declaration, DefinitionSource, ExecutionPlan, Identity, LoadError, Sources, Span,
};
use crate::verified::{
    ir::{
        annotations::{AnnNode, Annotations, MemberAnn, SizeAnn, UnitRank},
        program::{
            Argument, Branch, Definition, Exprs, Factor, MeasureDecl, Member, Node, Program, Table,
            UnitRow,
        },
        syntax::{Direction, Elem, KeyPart, Meas, Op, Part, RangeOf, Ty},
    },
    math::{
        naturals::{is_trimmed, is_zero, Natural},
        rationals::{parts, ratio},
    },
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

const FORMAT: u32 = 3;
const FORMAT_2_FIRST_MESSAGE: usize = 17;
const CORE: &str = env!("CARGO_PKG_VERSION");

#[derive(Debug)]
pub enum CodecError {
    Encoding(serde_json::Error),
    Compatibility,
    Unsupported,
    TooLarge,
    DuplicateLabel,
    InvalidRational,
    Admission(LoadError),
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    format: u32,
    core: String,
    root: usize,
    source: Span,
    messages: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    calendar_subjects: Vec<(String, (usize, String))>,
    selection: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    selection_window: Option<(u64, u64)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    inherited: Vec<(usize, usize)>,
    measures: Vec<Span>,
    derived: Vec<(usize, Vec<(usize, i64)>)>,
    sizes: Vec<(usize, usize, usize, usize)>,
    unit_ranks: Vec<(usize, usize, usize, usize)>,
    definitions: Vec<DefinitionData>,
    expressions: Vec<Expression>,
    annotations: Vec<Evidence>,
    members: Vec<(usize, usize, usize)>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct DefinitionData {
    key: Vec<usize>,
    identity: Identity,
    span: Span,
    members: Vec<(usize, usize, Kind, usize)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    row_arguments: Vec<(usize, Vec<(usize, usize)>)>,
    declarations: Vec<(usize, Declaration)>,
    applications: Vec<(usize, String)>,
    tables: Vec<UnitTable>,
    sizes: Vec<((usize, usize), Declaration)>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct UnitTable {
    measure: usize,
    rows: Vec<(usize, usize)>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    rank: usize,
    parts: Vec<usize>,
    layer: usize,
}

#[derive(Serialize, Deserialize)]
enum KeyKind {
    Number,
    Boolean,
    Text,
    Ratio,
    Dimension(Vec<(usize, i64)>),
}
#[derive(Serialize, Deserialize)]
enum Kind {
    Keyed(Vec<usize>, Vec<(bool, KeyKind)>),
    Dimension(Vec<(usize, i64)>),
    NumberRange,
    RatioRange,
    NumberRanges,
    RatioRanges,
    DimensionRanges(Vec<(usize, i64)>),
    DimensionRange(Vec<(usize, i64)>),
    Text,
    Boolean,
    Number,
    Ratio,
    Instance(Vec<usize>),
    Rows(Vec<usize>),
    OwnRow(usize),
    OwnRows(usize),
    Numbers,
    Texts,
    Booleans,
    Ratios,
    Amounts(Vec<(usize, i64)>),
}
impl Kind {
    fn encode(ty: Ty) -> Result<Self, CodecError> {
        match ty {
            Ty::Keyed(ds, parts) => Ok(Self::Keyed(
                ds,
                parts
                    .into_iter()
                    .map(|k| {
                        let (range, p) = match k {
                            KeyPart::Plain(p) => (false, p),
                            KeyPart::Range(p) => (true, p),
                        };
                        let kind = match p {
                            Part::Boolean => KeyKind::Boolean,
                            Part::Text => KeyKind::Text,
                            Part::Number => KeyKind::Number,
                            Part::Measure(Meas::Ratio) => KeyKind::Ratio,
                            Part::Measure(Meas::Dimension(d)) => KeyKind::Dimension(d),
                        };
                        (range, kind)
                    })
                    .collect(),
            )),
            Ty::Elem(Elem::Range(RangeOf::Measure(Meas::Dimension(dim)))) => {
                Ok(Self::DimensionRange(dim))
            }
            Ty::Elem(Elem::Range(RangeOf::Measure(Meas::Ratio))) => Ok(Self::RatioRange),
            Ty::List(Elem::Range(RangeOf::Number)) => Ok(Self::NumberRanges),
            Ty::List(Elem::Range(RangeOf::Measure(Meas::Ratio))) => Ok(Self::RatioRanges),
            Ty::List(Elem::Range(RangeOf::Measure(Meas::Dimension(dim)))) => {
                Ok(Self::DimensionRanges(dim))
            }
            Ty::Elem(Elem::Range(RangeOf::Number)) => Ok(Self::NumberRange),
            Ty::Elem(Elem::Measure(Meas::Dimension(dim))) => Ok(Self::Dimension(dim)),
            Ty::Elem(Elem::Boolean) => Ok(Self::Boolean),
            Ty::Elem(Elem::Text) => Ok(Self::Text),
            Ty::Elem(Elem::Number) => Ok(Self::Number),
            Ty::Elem(Elem::Measure(Meas::Ratio)) => Ok(Self::Ratio),
            Ty::List(Elem::Measure(Meas::Dimension(dim))) => Ok(Self::Amounts(dim)),
            Ty::List(Elem::Number) => Ok(Self::Numbers),
            Ty::List(Elem::Text) => Ok(Self::Texts),
            Ty::List(Elem::Boolean) => Ok(Self::Booleans),
            Ty::List(Elem::Measure(Meas::Ratio)) => Ok(Self::Ratios),
            Ty::List(Elem::Inst(ids)) => Ok(Self::Rows(ids)),
            Ty::Elem(Elem::Inst(ids)) => Ok(Self::Instance(ids)),
            Ty::Elem(Elem::Row(d)) => Ok(Self::OwnRow(d)),
            Ty::List(Elem::Row(d)) => Ok(Self::OwnRows(d)),
        }
    }
    fn decode(self) -> Ty {
        Ty::Elem(match self {
            Self::Keyed(ds, parts) => {
                return Ty::Keyed(
                    ds,
                    parts
                        .into_iter()
                        .map(|(range, k)| {
                            let p = match k {
                                KeyKind::Boolean => Part::Boolean,
                                KeyKind::Text => Part::Text,
                                KeyKind::Number => Part::Number,
                                KeyKind::Ratio => Part::Measure(Meas::Ratio),
                                KeyKind::Dimension(d) => Part::Measure(Meas::Dimension(d)),
                            };
                            if range {
                                KeyPart::Range(p)
                            } else {
                                KeyPart::Plain(p)
                            }
                        })
                        .collect(),
                )
            }
            Self::DimensionRange(dim) => Elem::Range(RangeOf::Measure(Meas::Dimension(dim))),
            Self::RatioRange => Elem::Range(RangeOf::Measure(Meas::Ratio)),
            Self::NumberRanges => return Ty::List(Elem::Range(RangeOf::Number)),
            Self::RatioRanges => return Ty::List(Elem::Range(RangeOf::Measure(Meas::Ratio))),
            Self::DimensionRanges(dim) => {
                return Ty::List(Elem::Range(RangeOf::Measure(Meas::Dimension(dim))))
            }
            Self::NumberRange => Elem::Range(RangeOf::Number),
            Self::Dimension(dim) => Elem::Measure(Meas::Dimension(dim)),
            Self::Boolean => Elem::Boolean,
            Self::Text => Elem::Text,
            Self::Number => Elem::Number,
            Self::Ratio => Elem::Measure(Meas::Ratio),
            Self::Amounts(dim) => return Ty::List(Elem::Measure(Meas::Dimension(dim))),
            Self::Numbers => return Ty::List(Elem::Number),
            Self::Texts => return Ty::List(Elem::Text),
            Self::Booleans => return Ty::List(Elem::Boolean),
            Self::Ratios => return Ty::List(Elem::Measure(Meas::Ratio)),
            Self::OwnRow(d) => Elem::Row(d),
            Self::OwnRows(d) => return Ty::List(Elem::Row(d)),
            Self::Rows(ids) => return Ty::List(Elem::Inst(ids)),
            Self::Instance(ids) => Elem::Inst(ids),
        })
    }
}

#[derive(Serialize, Deserialize)]
enum Operation {
    Abs,
    Sqrt,
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    Log,
    Exp,
    Floor,
    Ceil,
    Round,
    ToNumber,
    TextLength,
    Not,
    Is,
    Le,
    Lt,
    Ge,
    Gt,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    ToRatio,
}

#[derive(Serialize, Deserialize)]
enum Expression {
    Violate(usize, Vec<usize>, Kind),
    SelfInstance,
    Unit(Vec<(usize, usize, usize, i64)>),
    Member(usize, usize),
    Range(usize, usize),
    Upper(usize),
    Lower(usize),
    Append(usize, usize),
    And(Vec<usize>),
    Or(Vec<usize>),
    Choose(usize, Vec<(usize, usize)>, Kind),
    Boolean(bool),
    Text(Vec<u32>),
    Number(bool, Vec<u32>, Vec<u32>),
    Given(usize, Option<usize>),
    Name(usize),
    Binder(usize),
    Instances(Vec<usize>, Vec<usize>),
    OwnRows(Vec<usize>, usize),
    Sum(usize, usize),
    TypedSum(usize, usize, Kind),
    Product(usize, usize),
    Filter(usize, usize),
    Top(usize, usize),
    Find(usize, usize),
    Any(usize, usize),
    All(usize, usize),
    Index(usize),
    Unique(usize),
    Lookup(usize, Vec<usize>),
    Values(Vec<usize>, Kind),
    First(usize),
    Last(usize),
    Sort(usize, usize, bool),
    Map(usize, usize),
    Project(usize, usize, Vec<usize>, Kind),
    Apply(usize, usize, Vec<(usize, usize)>),
    Prim(Operation, Vec<usize>),
    IsVeto(usize),
}

impl Expression {
    fn encode(n: Node) -> Result<Self, CodecError> {
        Ok(match n {
            Node::Violate(l, vs, t) => Self::Violate(l, vs, Kind::encode(t)?),
            Node::SelfInstance => Self::SelfInstance,
            Node::Unit(fs) => Self::Unit(
                fs.into_iter()
                    .map(|f| (f.instance, f.measure, f.unit, f.exponent))
                    .collect(),
            ),
            Node::Choose(d, bs, t) => Self::Choose(
                d,
                bs.into_iter().map(|b| (b.condition, b.value)).collect(),
                Kind::encode(t)?,
            ),
            Node::Number(q) => {
                let p = parts(&q);
                Self::Number(
                    p.is_negative(),
                    p.numerator().limbs.clone(),
                    p.denominator().limbs.clone(),
                )
            }
            Node::Given(l, f) => Self::Given(l, f),
            Node::Boolean(v) => Self::Boolean(v),
            Node::Text(v) => Self::Text(v),
            Node::And(v) => Self::And(v),
            Node::Or(v) => Self::Or(v),
            Node::Append(a, b) => Self::Append(a, b),
            Node::Lower(v) => Self::Lower(v),
            Node::IsVeto(v) => Self::IsVeto(v),
            Node::Upper(v) => Self::Upper(v),
            Node::Range(a, b) => Self::Range(a, b),
            Node::Member(a, b) => Self::Member(a, b),
            Node::Product(l, b) => Self::Product(l, b),
            Node::Filter(l, b) => Self::Filter(l, b),
            Node::Top(l, b) => Self::Top(l, b),
            Node::Find(l, b) => Self::Find(l, b),
            Node::Any(l, b) => Self::Any(l, b),
            Node::All(l, b) => Self::All(l, b),
            Node::Index(l) => Self::Index(l),
            Node::Unique(l) => Self::Unique(l),
            Node::Lookup(l, k) => Self::Lookup(l, k),
            Node::First(l) => Self::First(l),
            Node::Last(l) => Self::Last(l),
            Node::Sort(l, b, d) => Self::Sort(l, b, matches!(d, Direction::Desc)),
            Node::Map(l, b) => Self::Map(l, b),
            Node::Binder(k) => Self::Binder(k),
            Node::List(items, Elem::Row(d)) => Self::OwnRows(items, d),
            Node::List(items, Elem::Inst(ds)) => Self::Instances(items, ds),
            Node::List(items, e) => Self::Values(items, Kind::encode(Ty::Elem(e))?),
            Node::Sum(l, b, Elem::Number) => Self::Sum(l, b),
            Node::Sum(l, b, ty) => Self::TypedSum(l, b, Kind::encode(Ty::Elem(ty))?),
            Node::Name(l) => Self::Name(l),
            Node::Project(e, l, defs, t) => Self::Project(e, l, defs, Kind::encode(t)?),
            Node::Apply(d, l, args) => {
                Self::Apply(d, l, args.into_iter().map(|a| (a.label, a.expr)).collect())
            }
            Node::Prim(op, ids) => Self::Prim(
                match op {
                    Op::Add => Operation::Add,
                    Op::Sub => Operation::Sub,
                    Op::Mul => Operation::Mul,
                    Op::Div => Operation::Div,
                    Op::Mod => Operation::Mod,
                    Op::Gt => Operation::Gt,
                    Op::Ge => Operation::Ge,
                    Op::Lt => Operation::Lt,
                    Op::Le => Operation::Le,
                    Op::Is => Operation::Is,
                    Op::Not => Operation::Not,
                    Op::Pow => Operation::Pow,
                    Op::ToRatio => Operation::ToRatio,
                    Op::Abs => Operation::Abs,
                    Op::Sqrt => Operation::Sqrt,
                    Op::Sin => Operation::Sin,
                    Op::Cos => Operation::Cos,
                    Op::Tan => Operation::Tan,
                    Op::Asin => Operation::Asin,
                    Op::Acos => Operation::Acos,
                    Op::Atan => Operation::Atan,
                    Op::Log => Operation::Log,
                    Op::Exp => Operation::Exp,
                    Op::Floor => Operation::Floor,
                    Op::Ceil => Operation::Ceil,
                    Op::Round => Operation::Round,
                    Op::ToNumber => Operation::ToNumber,
                    Op::TextLength => Operation::TextLength,
                },
                ids,
            ),
            _ => return Err(CodecError::Unsupported),
        })
    }

    fn decode(self) -> Result<Node, CodecError> {
        Ok(match self {
            Self::Violate(l, vs, t) => Node::Violate(l, vs, t.decode()),
            Self::SelfInstance => Node::SelfInstance,
            Self::Unit(fs) => Node::Unit(
                fs.into_iter()
                    .map(|(instance, measure, unit, exponent)| Factor {
                        instance,
                        measure,
                        unit,
                        exponent,
                    })
                    .collect(),
            ),
            Self::Choose(d, bs, t) => Node::Choose(
                d,
                bs.into_iter()
                    .map(|(condition, value)| Branch { condition, value })
                    .collect(),
                t.decode(),
            ),
            Self::Number(sign, a, b) => {
                let num = Natural { limbs: a };
                let den = Natural { limbs: b };
                if !is_trimmed(&num)
                    || !is_trimmed(&den)
                    || is_zero(&den)
                    || (sign && is_zero(&num))
                {
                    return Err(CodecError::InvalidRational);
                }
                Node::Number(ratio(sign, num, den))
            }
            Self::Given(l, f) => Node::Given(l, f),
            Self::Boolean(v) => Node::Boolean(v),
            Self::Text(v) => Node::Text(v),
            Self::And(v) => Node::And(v),
            Self::Or(v) => Node::Or(v),
            Self::Append(a, b) => Node::Append(a, b),
            Self::Lower(v) => Node::Lower(v),
            Self::IsVeto(v) => Node::IsVeto(v),
            Self::Upper(v) => Node::Upper(v),
            Self::Range(a, b) => Node::Range(a, b),
            Self::Member(a, b) => Node::Member(a, b),
            Self::Product(l, b) => Node::Product(l, b),
            Self::Filter(l, b) => Node::Filter(l, b),
            Self::Top(l, b) => Node::Top(l, b),
            Self::Find(l, b) => Node::Find(l, b),
            Self::Any(l, b) => Node::Any(l, b),
            Self::All(l, b) => Node::All(l, b),
            Self::Index(l) => Node::Index(l),
            Self::Unique(l) => Node::Unique(l),
            Self::Lookup(l, k) => Node::Lookup(l, k),
            Self::First(l) => Node::First(l),
            Self::Last(l) => Node::Last(l),
            Self::Sort(l, b, desc) => Node::Sort(
                l,
                b,
                if desc {
                    Direction::Desc
                } else {
                    Direction::Asc
                },
            ),
            Self::Map(l, b) => Node::Map(l, b),
            Self::Binder(k) => Node::Binder(k),
            Self::OwnRows(items, d) => Node::List(items, Elem::Row(d)),
            Self::Instances(items, ds) => Node::List(items, Elem::Inst(ds)),
            Self::Values(items, t) => {
                let Ty::Elem(e) = t.decode() else {
                    return Err(CodecError::Unsupported);
                };
                Node::List(items, e)
            }
            Self::TypedSum(l, b, t) => {
                let Ty::Elem(e) = t.decode() else {
                    return Err(CodecError::Unsupported);
                };
                Node::Sum(l, b, e)
            }
            Self::Sum(l, b) => Node::Sum(l, b, Elem::Number),
            Self::Name(l) => Node::Name(l),
            Self::Project(e, l, defs, t) => Node::Project(e, l, defs, t.decode()),
            Self::Apply(d, l, args) => Node::Apply(
                d,
                l,
                args.into_iter()
                    .map(|(label, expr)| Argument { label, expr })
                    .collect(),
            ),
            Self::Prim(op, ids) => Node::Prim(
                match op {
                    Operation::Add => Op::Add,
                    Operation::Sub => Op::Sub,
                    Operation::Mul => Op::Mul,
                    Operation::Div => Op::Div,
                    Operation::Mod => Op::Mod,
                    Operation::Gt => Op::Gt,
                    Operation::Ge => Op::Ge,
                    Operation::Lt => Op::Lt,
                    Operation::Le => Op::Le,
                    Operation::Is => Op::Is,
                    Operation::Not => Op::Not,
                    Operation::Pow => Op::Pow,
                    Operation::ToRatio => Op::ToRatio,
                    Operation::Abs => Op::Abs,
                    Operation::Sqrt => Op::Sqrt,
                    Operation::Sin => Op::Sin,
                    Operation::Cos => Op::Cos,
                    Operation::Tan => Op::Tan,
                    Operation::Asin => Op::Asin,
                    Operation::Acos => Op::Acos,
                    Operation::Atan => Op::Atan,
                    Operation::Log => Op::Log,
                    Operation::Exp => Op::Exp,
                    Operation::Floor => Op::Floor,
                    Operation::Ceil => Op::Ceil,
                    Operation::Round => Op::Round,
                    Operation::ToNumber => Op::ToNumber,
                    Operation::TextLength => Op::TextLength,
                },
                ids,
            ),
        })
    }
}

fn indexed<K: Ord, T>(entries: Vec<(K, T)>) -> Result<BTreeMap<K, T>, CodecError> {
    let mut result = BTreeMap::new();
    for (i, v) in entries {
        if result.insert(i, v).is_some() {
            return Err(CodecError::DuplicateLabel);
        }
    }
    Ok(result)
}

impl Artifact {
    /// Encode the unprepared tables. Admission is always repeated at the reader.
    pub fn into_bytes(self) -> Result<Vec<u8>, CodecError> {
        let p = self.program;
        let a = self.annotations;
        let s = self.sources;
        if p.measures.len() != s.measures.len() || p.definitions.len() != s.definitions.len() {
            return Err(CodecError::Unsupported);
        }
        let mut definitions = Vec::new();
        for (def, src) in p.definitions.into_iter().zip(s.definitions) {
            let mut members = Vec::new();
            let mut row_arguments = Vec::new();
            for m in def.members {
                if !m.row_arguments.is_empty() {
                    row_arguments.push((m.label, m.row_arguments));
                }
                members.push((m.label, m.about, Kind::encode(m.ty)?, m.expr));
            }
            definitions.push(DefinitionData {
                key: def.key,
                row_arguments,
                tables: def
                    .tables
                    .into_iter()
                    .map(|t| UnitTable {
                        measure: t.measure,
                        rows: t.rows.into_iter().map(|u| (u.name, u.size)).collect(),
                    })
                    .collect(),
                sizes: src.sizes.into_iter().collect(),
                identity: src.identity,
                span: src.span,
                members,
                declarations: src.members.into_iter().collect(),
                applications: src.applications.into_iter().collect(),
            })
        }
        let doc = Document {
            format: FORMAT,
            core: CORE.into(),
            root: p.root,
            source: s.program,
            messages: s.messages,
            calendar_subjects: s.calendar_subjects.into_iter().collect(),
            selection: s.selection,
            selection_window: s.selection_window,
            inherited: s.inherited.into_iter().collect(),
            measures: s.measures,
            derived: p
                .measures
                .into_iter()
                .enumerate()
                .filter_map(|(i, m)| match m {
                    MeasureDecl::Own => None,
                    MeasureDecl::Derived(fs) => Some((i, fs)),
                })
                .collect(),
            sizes: a
                .sizes
                .into_iter()
                .map(|s| (s.definition, s.measure, s.unit, s.root))
                .collect(),
            unit_ranks: a
                .unit_ranks
                .into_iter()
                .map(|s| (s.definition, s.measure, s.unit, s.rank))
                .collect(),
            definitions,
            expressions: p
                .exprs
                .nodes
                .into_iter()
                .map(Expression::encode)
                .collect::<Result<_, _>>()?,
            annotations: a
                .nodes
                .into_iter()
                .map(|n| Evidence {
                    rank: n.rank,
                    parts: n.parts,
                    layer: n.layer,
                })
                .collect(),
            members: a
                .members
                .into_iter()
                .map(|m| (m.definition, m.label, m.root))
                .collect(),
        };
        serde_json::to_vec(&doc).map_err(CodecError::Encoding)
    }
}

impl ExecutionPlan {
    /// Check the host byte ceiling before decoding any tables, then validate
    /// the program and admit it once, exactly as for an in-memory artifact.
    pub fn from_bytes(bytes: &[u8], max_bytes: usize) -> Result<Self, CodecError> {
        if bytes.len() > max_bytes {
            return Err(CodecError::TooLarge);
        }
        let doc: Document = serde_json::from_slice(bytes).map_err(CodecError::Encoding)?;
        if !matches!(doc.format, 2 | FORMAT) || doc.core != CORE {
            return Err(CodecError::Compatibility);
        }
        let mut definitions = Vec::new();
        let count = doc.inherited.len();
        let inherited = doc
            .inherited
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>();
        if inherited.len() != count {
            return Err(CodecError::DuplicateLabel);
        }
        let mut sources = Sources {
            program: doc.source,
            messages: doc.messages,
            calendar_subjects: indexed(doc.calendar_subjects)?,
            selection: doc.selection,
            selection_window: doc.selection_window,
            inherited,
            definitions: vec![],
            measures: doc.measures,
        };
        for def in doc.definitions {
            let mut arguments = indexed(def.row_arguments)?;
            definitions.push(Definition {
                members: def
                    .members
                    .into_iter()
                    .map(|(label, about, t, expr)| Member {
                        row_arguments: arguments.remove(&label).unwrap_or_default(),
                        label,
                        about,
                        ty: t.decode(),
                        expr,
                    })
                    .collect(),
                key: def.key,
                tables: def
                    .tables
                    .into_iter()
                    .map(|t| Table {
                        measure: t.measure,
                        rows: t
                            .rows
                            .into_iter()
                            .map(|(name, size)| UnitRow { name, size })
                            .collect(),
                    })
                    .collect(),
            });
            if !arguments.is_empty() {
                return Err(CodecError::Unsupported);
            }
            sources.definitions.push(DefinitionSource {
                identity: def.identity,
                span: def.span,
                members: indexed(def.declarations)?,
                applications: indexed(def.applications)?,
                sizes: indexed(def.sizes)?,
            });
        }
        let mut measures: Vec<_> = sources.measures.iter().map(|_| MeasureDecl::Own).collect();
        for (i, pairs) in indexed(doc.derived)? {
            *measures.get_mut(i).ok_or(CodecError::Unsupported)? = MeasureDecl::Derived(pairs);
        }
        let program = Program {
            root: doc.root,
            definitions,
            measures,
            exprs: Exprs {
                nodes: doc
                    .expressions
                    .into_iter()
                    .map(|mut expression| {
                        // Format 2 assigned authored messages the IDs now used by strict bounds.
                        if doc.format == 2 {
                            if let Expression::Violate(label, ..) = &mut expression {
                                if let Some(index) = label.checked_sub(FORMAT_2_FIRST_MESSAGE) {
                                    *label = super::goal::FIRST_MESSAGE
                                        .checked_add(index)
                                        .ok_or(CodecError::Unsupported)?;
                                }
                            }
                        }
                        expression.decode()
                    })
                    .collect::<Result<_, _>>()?,
                slots: vec![],
            },
        };
        let annotations = Annotations {
            nodes: doc
                .annotations
                .into_iter()
                .map(|n| AnnNode {
                    rank: n.rank,
                    parts: n.parts,
                    layer: n.layer,
                })
                .collect(),
            members: doc
                .members
                .into_iter()
                .map(|(definition, label, root)| MemberAnn {
                    definition,
                    label,
                    root,
                })
                .collect(),
            sizes: doc
                .sizes
                .into_iter()
                .map(|(definition, measure, unit, root)| SizeAnn {
                    definition,
                    measure,
                    unit,
                    root,
                })
                .collect(),
            unit_ranks: doc
                .unit_ranks
                .into_iter()
                .map(|(definition, measure, unit, rank)| UnitRank {
                    definition,
                    measure,
                    unit,
                    rank,
                })
                .collect(),
        };
        Artifact {
            program,
            annotations,
            sources,
        }
        .load()
        .map_err(CodecError::Admission)
    }
}
