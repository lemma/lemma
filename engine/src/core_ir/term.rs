//! Terms, definitions and programs (`CORE.md` sections 4 and 5).

use std::collections::HashMap;

use crate::computation::rational::RationalInteger;
use crate::planning::semantics::SemanticDateTime;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct DefId(pub(super) usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct TermId(pub(super) usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct BinderId(pub(super) usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct ImplicitId(pub(super) usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct FamilyId(pub(super) usize);

/// A source location. Terms built directly in tests may have none.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct CoreSpan {
    pub(super) line: usize,
    pub(super) col: usize,
}

impl std::fmt::Display for CoreSpan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Type {
    Bool,
    Number,
    Ratio,
    Measure(FamilyId),
    Text,
    Date,
    List(Box<Type>),
    Instance(DefId),
    /// The type of `veto`: unifies with every type.
    Never,
}

impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Type::Bool => write!(f, "boolean"),
            Type::Number => write!(f, "number"),
            Type::Ratio => write!(f, "ratio"),
            Type::Measure(family) => write!(f, "measure#{}", family.0),
            Type::Text => write!(f, "text"),
            Type::Date => write!(f, "date"),
            Type::List(element) => write!(f, "{element} list"),
            Type::Instance(def) => write!(f, "instance#{}", def.0),
            Type::Never => write!(f, "veto"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Literal {
    Bool(bool),
    Number(RationalInteger),
    Ratio(RationalInteger),
    Text(String),
    Date(SemanticDateTime),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Op {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum FoldKind {
    Sum,
    Avg,
    Product,
    Min,
    Max,
    Count,
    Any,
    All,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Term {
    Literal(Literal),
    /// `magnitude unit`, with the scale read from `owner` (an instance) or from
    /// the enclosing instance when `owner` is `None`.
    MeasureLiteral {
        magnitude: RationalInteger,
        family: FamilyId,
        unit: usize,
        owner: Option<TermId>,
    },
    Param {
        def: DefId,
        index: usize,
    },
    Result {
        def: DefId,
        index: usize,
    },
    Bound(BinderId),
    Implicit(ImplicitId),
    Project {
        record: TermId,
        field: String,
    },
    /// Application. `name` is the path segment of the instance (`CORE.md` 7.2).
    Apply {
        def: DefId,
        name: String,
        args: Vec<(usize, TermId)>,
    },
    /// The instances of a list parameter of instance type, one per request row.
    Rows {
        def: DefId,
        param: usize,
    },
    Op {
        op: Op,
        operands: Vec<TermId>,
    },
    And(Vec<TermId>),
    Or(Vec<TermId>),
    As {
        operand: TermId,
        unit: usize,
    },
    InUnit {
        operand: TermId,
        unit: usize,
    },
    Choose {
        default: TermId,
        branches: Vec<(TermId, TermId)>,
    },
    Veto(Option<String>),
    IsVeto(TermId),
    ListLiteral(Vec<TermId>),
    Map {
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    Fold {
        kind: FoldKind,
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    Filter {
        list: TermId,
        binder: BinderId,
        body: TermId,
    },
    First(TermId),
    Last(TermId),
}

#[derive(Debug, Clone)]
pub(super) enum Predicate {
    Minimum(TermId),
    Maximum(TermId),
    Options(Vec<TermId>),
}

#[derive(Debug, Clone)]
pub(super) struct ParamDecl {
    pub(super) name: String,
    pub(super) ty: Type,
    pub(super) default: Option<TermId>,
    pub(super) predicates: Vec<Predicate>,
    pub(super) term: TermId,
}

#[derive(Debug, Clone)]
pub(super) struct ResultDecl {
    pub(super) name: String,
    pub(super) body: Option<TermId>,
    /// Required when the result is read through a self-list (structural recursion).
    pub(super) declared: Option<Type>,
    pub(super) term: TermId,
}

#[derive(Debug, Clone)]
pub(super) struct Def {
    pub(super) name: String,
    pub(super) params: Vec<ParamDecl>,
    pub(super) results: Vec<ResultDecl>,
    pub(super) providers: Vec<(ImplicitId, TermId)>,
}

#[derive(Debug, Clone)]
pub(super) enum Scale {
    Literal(RationalInteger),
    /// A term of the owner definition, evaluated per instance.
    Term(TermId),
}

#[derive(Debug, Clone)]
pub(super) struct Family {
    pub(super) owner: DefId,
    pub(super) units: Vec<(String, Scale)>,
}

#[derive(Debug, Clone)]
pub(super) enum RootBinding {
    /// The request's effective date. Never rebound (`CORE.md` 1.7).
    Now,
    /// The version instant: the request's date at the root, rebound per element of a versions list.
    Effective,
    /// A global instance: an application evaluated at the root (`CORE.md` 5.5).
    Global(TermId),
}

#[derive(Debug, Clone)]
pub(super) struct ImplicitDecl {
    pub(super) ty: Type,
    pub(super) root: RootBinding,
}

#[derive(Debug, Clone)]
pub(super) struct Program {
    pub(super) terms: Vec<Term>,
    pub(super) spans: Vec<Option<CoreSpan>>,
    pub(super) defs: Vec<Def>,
    pub(super) families: Vec<Family>,
    pub(super) implicits: Vec<ImplicitDecl>,
    pub(super) binders: Vec<String>,
}

impl Program {
    pub(super) fn term(&self, id: TermId) -> &Term {
        &self.terms[id.0]
    }

    pub(super) fn span(&self, id: TermId) -> Option<CoreSpan> {
        self.spans[id.0]
    }

    pub(super) fn def(&self, id: DefId) -> &Def {
        &self.defs[id.0]
    }

    pub(super) fn result_body(&self, def: DefId, index: usize) -> TermId {
        self.defs[def.0].results[index]
            .body
            .expect("BUG: every result has a body after ProgramBuilder::finish")
    }
}

/// Builds core programs. Terms are hash-consed by structure and span.
pub(super) struct ProgramBuilder {
    program: Program,
    interned: HashMap<(Term, Option<CoreSpan>), TermId>,
    span: Option<CoreSpan>,
}

impl ProgramBuilder {
    pub(super) fn new() -> Self {
        ProgramBuilder {
            program: Program {
                terms: Vec::new(),
                spans: Vec::new(),
                defs: Vec::new(),
                families: Vec::new(),
                implicits: Vec::new(),
                binders: Vec::new(),
            },
            interned: HashMap::new(),
            span: None,
        }
    }

    /// Continues building from an existing program, keeping its terms and their ids.
    pub(super) fn from_program(program: Program) -> Self {
        let interned = program
            .terms
            .iter()
            .zip(&program.spans)
            .enumerate()
            .map(|(index, (term, span))| ((term.clone(), *span), TermId(index)))
            .collect();
        ProgramBuilder {
            program,
            interned,
            span: None,
        }
    }

    /// Interns a term with an explicit span, for rewrites that keep source locations.
    pub(super) fn term_at(&mut self, term: Term, span: Option<CoreSpan>) -> TermId {
        let saved = self.span;
        self.span = span;
        let id = self.term(term);
        self.span = saved;
        id
    }

    pub(super) fn program(&self) -> &Program {
        &self.program
    }

    pub(super) fn program_mut(&mut self) -> &mut Program {
        &mut self.program
    }

    pub(super) fn finish(self) -> Program {
        for def in &self.program.defs {
            for result in &def.results {
                assert!(
                    result.body.is_some(),
                    "BUG: result '{}' of '{}' was declared without a body",
                    result.name,
                    def.name
                );
            }
        }
        self.program
    }

    /// Spans apply to the terms built after this call.
    pub(super) fn at(&mut self, line: usize, col: usize) {
        self.span = Some(CoreSpan { line, col });
    }

    pub(super) fn term(&mut self, term: Term) -> TermId {
        let key = (term, self.span);
        if let Some(id) = self.interned.get(&key) {
            return *id;
        }
        let id = TermId(self.program.terms.len());
        self.program.terms.push(key.0.clone());
        self.program.spans.push(key.1);
        self.interned.insert(key, id);
        id
    }

    pub(super) fn term_count(&self) -> usize {
        self.program.terms.len()
    }

    pub(super) fn def(&mut self, name: &str) -> DefId {
        self.program.defs.push(Def {
            name: name.to_string(),
            params: Vec::new(),
            results: Vec::new(),
            providers: Vec::new(),
        });
        DefId(self.program.defs.len() - 1)
    }

    pub(super) fn param(
        &mut self,
        def: DefId,
        name: &str,
        ty: Type,
        default: Option<TermId>,
        predicates: Vec<Predicate>,
    ) -> TermId {
        let index = self.program.defs[def.0].params.len();
        let term = self.term(Term::Param { def, index });
        self.program.defs[def.0].params.push(ParamDecl {
            name: name.to_string(),
            ty,
            default,
            predicates,
            term,
        });
        term
    }

    /// Declares a result; its body is set with `define`.
    pub(super) fn result(&mut self, def: DefId, name: &str) -> TermId {
        let index = self.program.defs[def.0].results.len();
        let term = self.term(Term::Result { def, index });
        self.program.defs[def.0].results.push(ResultDecl {
            name: name.to_string(),
            body: None,
            declared: None,
            term,
        });
        term
    }

    pub(super) fn define(&mut self, result: TermId, body: TermId) {
        let Term::Result { def, index } = self.program.terms[result.0].clone() else {
            panic!("BUG: define expects a result term");
        };
        self.program.defs[def.0].results[index].body = Some(body);
    }

    pub(super) fn declare_type(&mut self, result: TermId, ty: Type) {
        let Term::Result { def, index } = self.program.terms[result.0].clone() else {
            panic!("BUG: declare_type expects a result term");
        };
        self.program.defs[def.0].results[index].declared = Some(ty);
    }

    pub(super) fn provide(&mut self, def: DefId, implicit: ImplicitId, binding: TermId) {
        self.program.defs[def.0].providers.push((implicit, binding));
    }

    pub(super) fn family(&mut self, owner: DefId) -> FamilyId {
        self.program.families.push(Family {
            owner,
            units: Vec::new(),
        });
        FamilyId(self.program.families.len() - 1)
    }

    pub(super) fn unit(&mut self, family: FamilyId, name: &str, scale: Scale) -> usize {
        let units = &mut self.program.families[family.0].units;
        units.push((name.to_string(), scale));
        units.len() - 1
    }

    pub(super) fn now(&mut self) -> ImplicitId {
        self.program.implicits.push(ImplicitDecl {
            ty: Type::Date,
            root: RootBinding::Now,
        });
        ImplicitId(self.program.implicits.len() - 1)
    }

    pub(super) fn effective(&mut self) -> ImplicitId {
        self.program.implicits.push(ImplicitDecl {
            ty: Type::Date,
            root: RootBinding::Effective,
        });
        ImplicitId(self.program.implicits.len() - 1)
    }

    /// The global instance of `def`; its open parameters are keyed `global.<name>.<param>`.
    pub(super) fn global(&mut self, def: DefId) -> ImplicitId {
        let name = self.program.defs[def.0].name.clone();
        let root = self.term(Term::Apply {
            def,
            name: format!("global.{name}"),
            args: Vec::new(),
        });
        self.program.implicits.push(ImplicitDecl {
            ty: Type::Instance(def),
            root: RootBinding::Global(root),
        });
        ImplicitId(self.program.implicits.len() - 1)
    }

    pub(super) fn binder(&mut self, name: &str) -> BinderId {
        self.program.binders.push(name.to_string());
        BinderId(self.program.binders.len() - 1)
    }

    pub(super) fn number(&mut self, numer: i64, denom: i64) -> TermId {
        self.term(Term::Literal(Literal::Number(
            crate::computation::rational::rational_new(numer, denom),
        )))
    }

    pub(super) fn percent(&mut self, numer: i64, denom: i64) -> TermId {
        self.term(Term::Literal(Literal::Ratio(
            crate::computation::rational::rational_new(numer, denom * 100),
        )))
    }

    pub(super) fn boolean(&mut self, value: bool) -> TermId {
        self.term(Term::Literal(Literal::Bool(value)))
    }

    pub(super) fn text(&mut self, value: &str) -> TermId {
        self.term(Term::Literal(Literal::Text(value.to_string())))
    }

    pub(super) fn date(&mut self, iso: &str) -> TermId {
        self.term(Term::Literal(Literal::Date(parse_date(iso))))
    }

    pub(super) fn measure(
        &mut self,
        numer: i64,
        denom: i64,
        family: FamilyId,
        unit: usize,
        owner: Option<TermId>,
    ) -> TermId {
        self.term(Term::MeasureLiteral {
            magnitude: crate::computation::rational::rational_new(numer, denom),
            family,
            unit,
            owner,
        })
    }

    pub(super) fn op(&mut self, op: Op, operands: Vec<TermId>) -> TermId {
        self.term(Term::Op { op, operands })
    }

    pub(super) fn and(&mut self, operands: Vec<TermId>) -> TermId {
        self.term(Term::And(operands))
    }

    pub(super) fn or(&mut self, operands: Vec<TermId>) -> TermId {
        self.term(Term::Or(operands))
    }

    pub(super) fn choose(&mut self, default: TermId, branches: Vec<(TermId, TermId)>) -> TermId {
        self.term(Term::Choose { default, branches })
    }

    pub(super) fn veto(&mut self, message: Option<&str>) -> TermId {
        self.term(Term::Veto(message.map(str::to_string)))
    }

    pub(super) fn is_veto(&mut self, operand: TermId) -> TermId {
        self.term(Term::IsVeto(operand))
    }

    pub(super) fn implicit(&mut self, implicit: ImplicitId) -> TermId {
        self.term(Term::Implicit(implicit))
    }

    pub(super) fn project(&mut self, record: TermId, field: &str) -> TermId {
        self.term(Term::Project {
            record,
            field: field.to_string(),
        })
    }

    pub(super) fn apply(&mut self, def: DefId, name: &str, args: Vec<(usize, TermId)>) -> TermId {
        self.term(Term::Apply {
            def,
            name: name.to_string(),
            args,
        })
    }

    pub(super) fn rows(&mut self, param: TermId) -> TermId {
        let Term::Param { def, index } = self.program.terms[param.0].clone() else {
            panic!("BUG: rows expects a parameter term");
        };
        self.term(Term::Rows { def, param: index })
    }

    pub(super) fn as_unit(&mut self, operand: TermId, unit: usize) -> TermId {
        self.term(Term::As { operand, unit })
    }

    pub(super) fn in_unit(&mut self, operand: TermId, unit: usize) -> TermId {
        self.term(Term::InUnit { operand, unit })
    }

    pub(super) fn list(&mut self, elements: Vec<TermId>) -> TermId {
        self.term(Term::ListLiteral(elements))
    }

    pub(super) fn bound(&mut self, binder: BinderId) -> TermId {
        self.term(Term::Bound(binder))
    }

    pub(super) fn map(&mut self, list: TermId, binder: BinderId, body: TermId) -> TermId {
        self.term(Term::Map { list, binder, body })
    }

    pub(super) fn fold(
        &mut self,
        kind: FoldKind,
        list: TermId,
        binder: BinderId,
        body: TermId,
    ) -> TermId {
        self.term(Term::Fold {
            kind,
            list,
            binder,
            body,
        })
    }

    pub(super) fn filter(&mut self, list: TermId, binder: BinderId, body: TermId) -> TermId {
        self.term(Term::Filter { list, binder, body })
    }

    pub(super) fn first(&mut self, list: TermId) -> TermId {
        self.term(Term::First(list))
    }

    pub(super) fn last(&mut self, list: TermId) -> TermId {
        self.term(Term::Last(list))
    }
}

pub(super) fn parse_date(iso: &str) -> SemanticDateTime {
    let parsed: crate::parsing::ast::DateTimeValue = iso
        .parse()
        .expect("BUG: core test dates are valid ISO dates");
    crate::planning::semantics::date_time_to_semantic(&parsed)
}
