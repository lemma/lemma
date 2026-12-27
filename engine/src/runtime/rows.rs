//! A supplied list selects request rows for the entire request, independent of
//! input order. Without a replacement each written row has its own application.
use super::row_index::RowIndex;
use super::source::{copy_name, PathBuffers};
use super::{ExecutionPlan, Input, LoadError, RequestError, Response, Segment};
use crate::verified::plan::{occurrences::Direct, premises::TableBuffer, types::copy_slice};
use crate::verified::{
    eval::{
        context::Ctx,
        heap::Seg,
        request::{ReqVal, Request},
        storage::{append, Stop, Storage},
    },
    ir::program::{Argument, Node, Program},
};

/// The caller paths of a request, in a tree: a path stores only its last step. The root is the
/// first node. A request to a plan that delivers every path as it is has no nodes.
#[derive(Default)]
pub(super) struct Replacements {
    nodes: Vec<CallerPath>,
    /// The node of a step by its parent, the hash of its segment and the number of earlier
    /// steps of that parent with the same hash.
    steps: RowIndex<(usize, usize, usize), usize>,
}

struct CallerPath {
    /// The parent and the last segment, or none for the root.
    step: Option<(usize, Segment)>,
    supplied: bool,
}

/// What an instance path leads to, when it goes through a row.
#[derive(Clone, Copy)]
enum Place {
    /// A row of this definition.
    Row(usize),
    /// A member of a row, by its definition and label.
    Field(usize, usize),
}

/// A path of the input during delivery.
struct Delivery {
    /// Its caller path, or none when it has no caller path.
    caller: Option<usize>,
    /// Whether its caller path extends that of its prefix.
    below: bool,
    /// Its place in the input as given.
    given: Option<Place>,
}

enum RowSource<'a> {
    Request(&'a Replacements),
    /// Prefix lengths of the enclosing supplied arrays in an input schema.
    #[cfg(feature = "compiler")]
    Template(&'a [usize]),
}

impl Replacements {
    const ROOT: usize = 0;

    /// The node of a step, or the free key for a new one.
    fn find(&self, parent: usize, part: &Segment) -> Result<usize, (usize, usize, usize)> {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut hasher = DefaultHasher::new();
        match part {
            Segment::Application(name) => (0, name).hash(&mut hasher),
            Segment::Member(name) => (1, name).hash(&mut hasher),
            Segment::Position(position) => (2, position).hash(&mut hasher),
        }
        let mut key = (parent, hasher.finish() as usize, 0);
        while let Some(&node) = self.steps.get(&key) {
            if matches!(&self.nodes[node].step, Some((_, known)) if known == part) {
                return Ok(node);
            }
            key.2 += 1;
        }
        Err(key)
    }

    fn add(
        &mut self,
        parent: usize,
        part: Segment,
        host: &mut impl Storage,
    ) -> Result<usize, Stop> {
        match self.find(parent, &part) {
            Ok(node) => Ok(node),
            Err(key) => {
                let node = CallerPath {
                    step: Some((parent, part)),
                    supplied: false,
                };
                let node = append(host, &mut self.nodes, node)?;
                self.steps.insert(host, key, node)?;
                Ok(node)
            }
        }
    }

    fn supplied(&self, node: usize) -> bool {
        self.nodes.get(node).is_some_and(|path| path.supplied)
    }

    /// The caller path of a node below another one.
    fn path(
        &self,
        above: usize,
        node: usize,
        host: &mut impl Storage,
    ) -> Result<Vec<Segment>, Stop> {
        let mut path = Vec::new();
        let mut at = node;
        while at != above {
            let (parent, part) = self.nodes[at]
                .step
                .as_ref()
                .expect("BUG: a caller path extends the path above it");
            let part = match part {
                Segment::Application(name) => Segment::Application(copy_name(name, host)?),
                Segment::Member(name) => Segment::Member(copy_name(name, host)?),
                Segment::Position(position) => Segment::Position(*position),
            };
            append(host, &mut path, part)?;
            at = *parent;
        }
        path.reverse();
        Ok(path)
    }
}

fn member_key(
    prefix: &[Seg],
    label: usize,
    host: &mut impl Storage,
) -> Result<Vec<Seg>, RequestError> {
    let count = prefix
        .len()
        .checked_add(1)
        .ok_or(RequestError::IndexOverflow)?;
    let mut path = host.fresh(count)?;
    path.extend_from_slice(prefix);
    path.push(Seg::Label(label));
    Ok(path)
}

/// Supply a generated member of the instance that holds the member at `beside`.
fn supply_beside(
    input: &mut Input,
    beside: usize,
    label: usize,
    value: ReqVal,
    host: &mut impl Storage,
) -> Result<(), RequestError> {
    let suffix = &input.paths[beside];
    let key = member_key(&suffix[..suffix.len() - 1], label, host)?;
    let prefix = input.prefix(beside);
    let path = input.paths.len();
    input.try_supply(key, value, host)?;
    input.try_prefix(path, prefix, host)
}

fn copy_amount(
    number: &crate::verified::math::rationals::Rational,
    host: &mut impl Storage,
) -> Result<ReqVal, RequestError> {
    use crate::verified::math::{
        naturals::Natural,
        rationals::{Parts, Rational},
    };
    Ok(ReqVal::Num(match number {
        Rational::Small(n) => Rational::Small(*n),
        Rational::Large(q) => Rational::Large(Parts {
            negative: q.is_negative(),
            numerator: Natural {
                limbs: copy_slice(&q.numerator().limbs, host)?,
            },
            denominator: Natural {
                limbs: copy_slice(&q.denominator().limbs, host)?,
            },
        }),
    }))
}

pub(super) struct WrittenRow {
    pub owner: usize,
    pub list: usize,
    pub position: usize,
    parent: Option<usize>,
}

struct AmountInput {
    measure: usize,
    unit: usize,
    flag: usize,
    coefficient: usize,
}

#[derive(Default)]
pub(super) struct Rows {
    variants: bool,
    pub selection_key: Option<usize>,
    pub family: Option<usize>,
    pub inherited: RowIndex<(usize, usize), Vec<u64>>,
    pub cells: RowIndex<(usize, usize, usize), usize>,
    pub cell_positions: RowIndex<(usize, usize), (usize, usize)>,
    pub children: RowIndex<(usize, usize), usize>,
    offsets: RowIndex<(usize, usize), usize>,
    amounts: RowIndex<(usize, usize), Vec<AmountInput>>,
    supplied: RowIndex<(usize, usize), usize>,
    pub private_inputs: RowIndex<(usize, usize), Option<usize>>,
    pub alternatives: RowIndex<(usize, usize), Vec<usize>>,
    pub mapped: RowIndex<(usize, usize), (usize, usize)>,
    pub alias: RowIndex<(usize, usize), usize>,
    sealed: RowIndex<(usize, usize), Vec<Vec<Segment>>>,
    pub fixed: RowIndex<(usize, usize, usize), usize>,
    inherited_lists: RowIndex<(usize, usize), usize>,
    defaults: RowIndex<(usize, usize), usize>,
    views: RowIndex<(usize, usize), usize>,
    forward: RowIndex<(usize, usize, usize), usize>,
    pub reverse: RowIndex<(usize, usize), WrittenRow>,
    nested: RowIndex<(usize, usize, usize), Vec<(usize, usize)>>,
}

fn decimal_id(s: &str, id: usize) -> bool {
    !s.starts_with('+') && (s.len() == 1 || !s.starts_with('0')) && s.parse::<usize>() == Ok(id)
}

// A binding seals its path and each list leading to a numbered row.
fn seals_path(paths: &[Vec<Segment>], tail: &[Segment]) -> bool {
    if paths
        .binary_search_by(|path| path.as_slice().cmp(tail))
        .is_ok()
    {
        return true;
    }
    let first = Segment::Position(1);
    let at = paths.partition_point(|path| {
        path.iter()
            .cmp(tail.iter().chain(std::iter::once(&first)))
            .is_lt()
    });
    paths.get(at).is_some_and(|path| {
        path.starts_with(tail) && matches!(path.get(tail.len()), Some(Segment::Position(_)))
    })
}

impl Rows {
    /// Record the paths of its row that an application fills.
    fn seal(
        &mut self,
        sources: &super::Sources,
        application: (usize, usize),
        target: usize,
        args: &[Argument],
        host: &mut impl Storage,
    ) -> Result<(), LoadError> {
        for arg in args {
            let name = &sources.definitions[target].members[&arg.label].name;
            let Some((_, suffix)) = name.strip_prefix("#bound").and_then(|n| n.split_once('/'))
            else {
                continue;
            };
            let path = super::source::checked_segments(suffix, host)?
                .ok_or(LoadError::Representation("invalid numbered binding"))?;
            let sealed = self.sealed.group(host, application)?;
            append(host, sealed, path)?;
        }
        Ok(())
    }

    pub fn ancestry(&self, d: usize, app: usize) -> impl Iterator<Item = &WrittenRow> {
        std::iter::successors(self.reverse.get(&(d, app)), move |row| {
            self.reverse.get(&(d, row.parent?))
        })
    }

    pub fn nested(&self, key: (usize, usize, usize), pos: usize) -> Option<&usize> {
        let rows = self.nested.get(&key)?;
        let i = rows.binary_search_by_key(&pos, |pair| pair.0).ok()?;
        Some(&rows[i].1)
    }

    fn nested_rows(
        &mut self,
        p: &Program,
        d: usize,
        item: usize,
        host: &mut impl Storage,
    ) -> Result<(), LoadError> {
        // Applications in a list argument share the caller's
        // physical instance. Public paths retain every row.
        let mut pending = Vec::new();
        append(host, &mut pending, item)?;
        while let Some(expr) = pending.pop() {
            let Node::Apply(owner, parent, args) = &p.exprs.nodes[expr] else {
                unreachable!("BUG: written row is an application")
            };
            for arg in args {
                let Node::List(children, _) = &p.exprs.nodes[arg.expr] else {
                    continue;
                };
                for (i, &child) in children.iter().enumerate() {
                    let Node::Apply(_, id, _) = p.exprs.nodes[child] else {
                        continue;
                    };
                    if self.reverse.contains_key(&(d, id)) {
                        continue;
                    }
                    let positions = self.nested.group(host, (d, *parent, arg.label))?;
                    append(host, positions, (i + 1, id))?;
                    self.reverse.insert(
                        host,
                        (d, id),
                        WrittenRow {
                            owner: *owner,
                            list: arg.label,
                            position: i + 1,
                            parent: Some(*parent),
                        },
                    )?;
                    append(host, &mut pending, child)?;
                }
            }
        }
        Ok(())
    }

    // Build the caller-path index from the admitted choice expressions.
    // Artifact metadata identifies the aliases but carries no second timeline.
    fn index_selections(
        &mut self,
        p: &Program,
        sources: &super::Sources,
        host: &mut impl Storage,
    ) -> Result<(), LoadError> {
        use crate::verified::{
            ir::syntax::Op,
            math::rationals::{from_i64, multiply, small_integer, Exact},
        };
        let invalid = || LoadError::Representation("inconsistent effective input");
        let Some(key) = self.selection_key else {
            return if sources.inherited.is_empty() {
                Ok(())
            } else {
                Err(invalid())
            };
        };
        if sources.selection_window.is_none() {
            return Err(invalid());
        }
        let nodes = &p.exprs.nodes;
        let mut selectors = Vec::new();
        append(host, &mut selectors, (p.root, key))?;
        if let Some(label) = self.family {
            let member = p.definitions[p.root]
                .members
                .iter()
                .find(|m| m.label == label)
                .ok_or_else(invalid)?;
            let Node::Choose(base, arms, _) = &nodes[member.expr] else {
                return Err(invalid());
            };
            for id in std::iter::once(*base).chain(arms.iter().map(|b| b.value)) {
                let Node::Apply(target, _, args) = &nodes[id] else {
                    return Err(invalid());
                };
                for arg in args {
                    if matches!(nodes[arg.expr],Node::Name(k) if k==key) {
                        append(host, &mut selectors, (*target, arg.label))?;
                    }
                }
            }
        }
        selectors.sort_unstable_by_key(|pair| pair.0);
        if selectors.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(invalid());
        }
        for (d, selector) in selectors {
            for member in &p.definitions[d].members {
                let site = (d, member.label);
                if !sources.inherited.contains(&site) {
                    // A missing site would route input to a different
                    // application than the one the program evaluates.
                    if let Node::Choose(base, arms, _) = &nodes[member.expr] {
                        if matches!(nodes[*base], Node::Apply(..)) && arms.iter().any(|arm| {
                            matches!(&nodes[arm.condition], Node::Prim(Op::Ge, args)
                                if matches!(args.first(), Some(&id) if matches!(nodes[id], Node::Name(l) if l==selector)))
                        }) {
                            return Err(invalid());
                        }
                    }
                    continue;
                }
                let Node::Choose(base, arms, _) = &nodes[member.expr] else {
                    return Err(invalid());
                };
                if arms.is_empty() || !matches!(nodes[*base], Node::Apply(..)) {
                    return Err(invalid());
                }
                let mut starts = Vec::new();
                for arm in arms {
                    let Node::Prim(Op::Ge, args) = &nodes[arm.condition] else {
                        return Err(invalid());
                    };
                    let [left, right] = args.as_slice() else {
                        return Err(invalid());
                    };
                    if !matches!(nodes[*left],Node::Name(l) if l==selector)
                        || !matches!(nodes[arm.value], Node::Apply(..))
                    {
                        return Err(invalid());
                    }
                    let Node::Prim(Op::Mul, parts) = &nodes[*right] else {
                        return Err(invalid());
                    };
                    let [number, unit] = parts.as_slice() else {
                        return Err(invalid());
                    };
                    let (Node::Number(seconds), Node::Unit(factors)) =
                        (&nodes[*number], &nodes[*unit])
                    else {
                        return Err(invalid());
                    };
                    if !matches!(factors.as_slice(),[f] if f.measure==0 && f.unit==0 && f.exponent==1 && matches!(nodes[f.instance],Node::SelfInstance))
                    {
                        return Err(invalid());
                    }
                    // An integral u64 microsecond count divided by one million
                    // has a reduced numerator at most u64::MAX and a denominator
                    // dividing one million. This keeps conversion in the small representation.
                    if !matches!(seconds,crate::verified::math::rationals::Rational::Small(x)
                        if u64::try_from(x.numerator).is_ok() && x.denominator <= 1_000_000)
                    {
                        return Err(invalid());
                    }
                    let Exact::Value(us) = multiply(seconds, &from_i64(1_000_000)) else {
                        return Err(invalid());
                    };
                    let start = small_integer(&us)
                        .and_then(|n| u64::try_from(n).ok())
                        .ok_or_else(invalid)?;
                    if start >= super::END_OF_DATES
                        || starts.last().is_some_and(|&prev| prev >= start)
                    {
                        return Err(invalid());
                    }
                    append(host, &mut starts, start)?;
                }
                self.inherited.insert(host, site, starts)?;
            }
        }
        if self.inherited.len() != sources.inherited.len() {
            return Err(invalid());
        }
        Ok(())
    }

    pub fn new(
        p: &Program,
        sources: &super::Sources,
        host: &mut impl Storage,
    ) -> Result<Self, LoadError> {
        let mut rows = Self {
            variants: sources
                .definitions
                .iter()
                .any(|d| d.identity.name.starts_with(super::VARIANT_PREFIX)),
            ..Self::default()
        };
        for (d, def) in p.definitions.iter().enumerate() {
            let mut selections = Vec::new();
            for m in &def.members {
                if matches!(p.exprs.nodes[m.expr], Node::Given(..)) {
                    if let Some(child) = Ctx::row_definition(&m.ty) {
                        rows.children.insert(host, (d, m.label), child)?;
                    }
                }
                let name = &sources.definitions[d].members[&m.label].name;
                if name == "#root"
                    && d == p.root
                    && (!sources.inherited.contains(&(d, m.label))
                        || rows.family.replace(m.label).is_some())
                {
                    return Err(LoadError::Representation("invalid family selection"));
                }
                if name == "#effective" {
                    if d != p.root
                        || sources.definitions[d].members[&m.label].temporal
                            != super::Temporal::Date
                        || rows.selection_key.replace(m.label).is_some()
                        || !matches!(p.exprs.nodes[m.expr], Node::Given(label, Some(_)) if label == m.label)
                    {
                        return Err(LoadError::Representation("invalid effective input"));
                    }
                    rows.private_inputs.insert(host, (d, m.label), None)?;
                } else if let Some(target) = name.strip_prefix("#offset") {
                    let invalid = || LoadError::Representation("invalid UTC offset input");
                    let list = target.starts_with('s');
                    let label = target
                        .strip_prefix('s')
                        .unwrap_or(target)
                        .parse::<usize>()
                        .map_err(|_| invalid())?;
                    if !matches!(p.exprs.nodes[m.expr], Node::Given(_, Some(_)))
                        || !sources.definitions[d].members.get(&label).is_some_and(|c| {
                            if list {
                                use crate::verified::ir::syntax::{Ty,Elem,RangeOf,Meas};
                                matches!(crate::verified::plan::measures::member_ty(p,d,label),
                                    Some(Ty::List(Elem::Measure(Meas::Dimension(dim))) | Ty::Elem(Elem::Range(RangeOf::Measure(Meas::Dimension(dim))))) if dim.as_slice()==[(0,1)])
                                    && matches!(m.ty,Ty::List(Elem::Number))
                            } else { matches!(c.temporal, super::Temporal::Date | super::Temporal::Time) }
                        })
                        || rows.offsets.insert(host,(d, label), m.label)?.is_some()
                    {
                        return Err(invalid());
                    }
                    rows.private_inputs
                        .insert(host, (d, m.label), Some(label))?;
                } else if let Some(target) = name.strip_prefix("#amount.") {
                    let invalid = || LoadError::Representation("invalid amount input");
                    let mut parts = target
                        .split('.')
                        .map(|s| s.parse::<usize>().map_err(|_| invalid()));
                    let [label, measure, unit, coefficient] =
                        [(); 4].map(|()| parts.next().ok_or_else(invalid).and_then(|v| v));
                    let (label, measure, unit, coefficient) =
                        (label?, measure?, unit?, coefficient?);
                    if parts.next().is_some()
                        || !matches!(p.exprs.nodes[m.expr],Node::Given(_,Some(v)) if matches!(p.exprs.nodes[v],Node::Boolean(_)) || matches!(p.exprs.nodes[v],Node::Name(k) if sources.definitions[d].members.get(&k).is_some_and(|s| s.name.strip_prefix("#bound").is_some_and(|id| decimal_id(id,k)))))
                        || !sources.definitions[d]
                            .members
                            .get(&coefficient)
                            .is_some_and(|c| {
                                c.name
                                    .strip_prefix("#override")
                                    .is_some_and(|id| decimal_id(id, coefficient))
                            })
                        || sources.definitions[d]
                            .members
                            .get(&label)
                            .is_none_or(|c| c.name.starts_with('#'))
                    {
                        return Err(invalid());
                    }
                    let amounts = rows.amounts.group(host, (d, label))?;
                    append(
                        host,
                        amounts,
                        AmountInput {
                            measure,
                            unit,
                            coefficient,
                            flag: m.label,
                        },
                    )?;
                    rows.private_inputs
                        .insert(host, (d, m.label), Some(label))?;
                } else if let Some(target) = name.strip_prefix("#written") {
                    let invalid = || LoadError::Representation("invalid written field");
                    let field = target.parse::<usize>().map_err(|_| invalid())?;
                    let source = def
                        .members
                        .iter()
                        .find(|source| source.label == field)
                        .ok_or_else(invalid)?;
                    let Node::Given(_, Some(read)) = p.exprs.nodes[source.expr] else {
                        return Err(invalid());
                    };
                    if !matches!(p.exprs.nodes[m.expr], Node::Given(..))
                        || !matches!(p.exprs.nodes[read], Node::Name(port) if port == m.label)
                    {
                        return Err(invalid());
                    }
                    rows.private_inputs
                        .insert(host, (d, m.label), Some(field))?;
                    rows.defaults.insert(host, (d, field), m.label)?;
                } else if let Some(target) = name.strip_prefix("#size") {
                    let invalid = || LoadError::Representation("invalid list size check");
                    let label = target.parse::<usize>().map_err(|_| invalid())?;
                    if !matches!(p.exprs.nodes[m.expr], Node::Choose(..))
                        || !def.members.iter().any(|source| {
                            source.label == label
                                && matches!(p.exprs.nodes[source.expr], Node::Given(..))
                                && matches!(source.ty, crate::verified::ir::syntax::Ty::List(_))
                        })
                    {
                        return Err(invalid());
                    }
                    rows.private_inputs
                        .insert(host, (d, m.label), Some(label))?;
                } else if let Some(target) = name.strip_prefix("#complete") {
                    append(host, &mut selections, (target, m.expr))?;
                } else if let Some(target) = name.strip_prefix("#supplied") {
                    let invalid = || LoadError::Representation("invalid history supply marker");
                    let label = target.parse::<usize>().map_err(|_| invalid())?;
                    // Versioned fields can have a written default for the presence
                    // marker itself. Its port must still default to false.
                    let unsupplied = |v: usize| {
                        match p.exprs.nodes[v] {
                        Node::Boolean(false) => true,
                        Node::Name(port) => def.members.iter().any(|source| {
                            source.label == port
                                && sources.definitions[d].members[&port].name.strip_prefix("#written")
                                    .is_some_and(|id| decimal_id(id, m.label))
                                && matches!(p.exprs.nodes[source.expr], Node::Given(_, Some(fallback))
                                    if matches!(p.exprs.nodes[fallback], Node::Boolean(false)))
                        }),
                        _ => false,
                    }
                    };
                    if !matches!(p.exprs.nodes[m.expr], Node::Given(_, Some(v)) if unsupplied(v))
                        || !def.members.iter().any(|source| {
                            source.label == label
                                && matches!(p.exprs.nodes[source.expr], Node::Given(..))
                        })
                        || (sources.definitions[d].members[&label].name.starts_with('#')
                            && !sources.definitions[d].members[&label]
                                .name
                                .starts_with("#cell"))
                        || rows.supplied.insert(host, (d, label), m.label)?.is_some()
                    {
                        return Err(invalid());
                    }
                    rows.private_inputs
                        .insert(host, (d, m.label), Some(label))?;
                } else if matches!(p.exprs.nodes[m.expr], Node::Given(..))
                    && (name.starts_with("#change")
                        || name.starts_with("#override")
                        || name.starts_with("#bound"))
                {
                    // An inherited list is projected from the named instance.
                    // Its own written rows live there.
                    if name.starts_with("#override") {
                        if let Node::Given(_, Some(read)) = p.exprs.nodes[m.expr] {
                            if let Node::Name(list) = p.exprs.nodes[read] {
                                rows.inherited_lists.insert(host, (d, list), m.label)?;
                            }
                        }
                    }
                    rows.private_inputs.insert(host, (d, m.label), None)?;
                }
                let applications = |expr: usize| {
                    let (base, arms) = match &p.exprs.nodes[expr] {
                        Node::Choose(base, branches, _) => (*base, branches.as_slice()),
                        _ => (expr, &[][..]),
                    };
                    std::iter::once(base)
                        .chain(arms.iter().map(|b| b.value))
                        .filter_map(|id| {
                            if let Node::Apply(target, app, _) = p.exprs.nodes[id] {
                                Some((app, target))
                            } else {
                                None
                            }
                        })
                };
                if let Node::Map(list, body) = p.exprs.nodes[m.expr] {
                    if let Node::Name(label) = p.exprs.nodes[list] {
                        for (app, target) in applications(body) {
                            rows.mapped.insert(host, (d, app), (label, target))?;
                        }
                    }
                }
                if matches!(p.exprs.nodes[m.expr], Node::Choose(..)) {
                    let mut apps = Vec::new();
                    for (app, _) in applications(m.expr) {
                        append(host, &mut apps, app)?;
                        rows.alias.insert(host, (d, app), m.label)?;
                    }
                    if !apps.is_empty() {
                        rows.alternatives.insert(host, (d, m.label), apps)?;
                    }
                }
                // A rule can append a sequence of written rows to a caller's
                // list. Their application names count only written positions,
                // independent of the number of rows supplied at evaluation.
                let mut lists = Vec::new();
                let mut base = m.expr;
                while let Node::Append(left, right) = p.exprs.nodes[base] {
                    append(host, &mut lists, right)?;
                    base = left;
                }
                let mut position = 0;
                for list in std::iter::once(base).chain(lists.into_iter().rev()) {
                    if let Node::List(items, _) = &p.exprs.nodes[list] {
                        for &item in items {
                            if let Node::Apply(target, app, ref args) = p.exprs.nodes[item] {
                                rows.seal(sources, (d, app), target, args, host)?;
                                position += 1;
                                rows.fixed.insert(host, (d, m.label, position), app)?;
                                rows.reverse.insert(
                                    host,
                                    (d, app),
                                    WrittenRow {
                                        owner: d,
                                        list: m.label,
                                        position,
                                        parent: None,
                                    },
                                )?;
                                rows.nested_rows(p, d, item, host)?;
                            } else if let Node::Choose(..) = p.exprs.nodes[item] {
                                // A row with a version for each date has a position too.
                                position += 1;
                            }
                        }
                    }
                }
                let Node::Given(_, Some(fallback)) = p.exprs.nodes[m.expr] else {
                    continue;
                };
                let Node::List(items, _) = &p.exprs.nodes[fallback] else {
                    continue;
                };
                for (i, &item) in items.iter().enumerate() {
                    if let Node::Name(label) = p.exprs.nodes[item] {
                        if sources.definitions[d].members[&label]
                            .name
                            .strip_prefix("#cell")
                            .and_then(|name| name.split_once('_'))
                            .is_some_and(|(list, pos)| {
                                decimal_id(list, m.label) && decimal_id(pos, i + 1)
                            })
                        {
                            rows.cells.insert(host, (d, m.label, i + 1), label)?;
                            rows.cell_positions
                                .insert(host, (d, label), (m.label, i + 1))?;
                            rows.private_inputs
                                .insert(host, (d, label), Some(m.label))?;
                        }
                    }
                    if let Node::Apply(target, app, ref args) = p.exprs.nodes[item] {
                        rows.seal(sources, (d, app), target, args, host)?;
                        rows.forward.insert(host, (d, m.label, i + 1), app)?;
                        rows.reverse.insert(
                            host,
                            (d, app),
                            WrittenRow {
                                owner: d,
                                list: m.label,
                                position: i + 1,
                                parent: None,
                            },
                        )?;
                    }
                }
            }
            // A key scan may use a subset of the written arguments. Deliver
            // caller fields to the complete application, including on sealed
            // inputs, so intake sees every binding made by the author.
            for (target, expr) in selections {
                let invalid = || LoadError::Representation("invalid written row selection");
                let label = target.parse::<usize>().map_err(|_| invalid())?;
                let Node::Choose(base, arms, _) = &p.exprs.nodes[expr] else {
                    return Err(invalid());
                };
                let [arm] = arms.as_slice() else {
                    return Err(invalid());
                };
                if !matches!(p.exprs.nodes[arm.value], Node::Name(l) if l==label)
                    || !matches!(p.exprs.nodes[arm.condition], Node::Name(l) if rows.supplied.get(&(d,label))==Some(&l))
                {
                    return Err(invalid());
                }
                let Node::List(items, _) = &p.exprs.nodes[*base] else {
                    return Err(invalid());
                };
                if items.is_empty() || rows.forward.contains_key(&(d, label, items.len() + 1)) {
                    return Err(invalid());
                }
                for (i, &item) in items.iter().enumerate() {
                    let Node::Apply(owner, app, _) = p.exprs.nodes[item] else {
                        return Err(invalid());
                    };
                    let position = i + 1;
                    if rows.children.get(&(d, label)) != Some(&owner) {
                        return Err(invalid());
                    }
                    let slot = rows
                        .forward
                        .get_mut(&(d, label, position))
                        .ok_or_else(invalid)?;
                    let narrow = std::mem::replace(slot, app);
                    rows.views.insert(host, (d, app), narrow)?;
                    rows.reverse.insert(
                        host,
                        (d, app),
                        WrittenRow {
                            owner: d,
                            list: label,
                            position,
                            parent: None,
                        },
                    )?;
                }
            }
        }
        for paths in rows.sealed.values_mut() {
            paths.sort_unstable();
            paths.dedup();
        }
        rows.index_selections(p, sources, host)?;
        Ok(rows)
    }
}

impl ExecutionPlan {
    #[cfg(feature = "compiler")]
    pub(crate) fn cell_list(&self, key: (usize, usize)) -> Option<usize> {
        self.rows.cell_positions.get(&key).map(|p| p.0)
    }

    /// Labels captured from the list owner on each supplied row.
    #[cfg(feature = "compiler")]
    pub(crate) fn bound_row_inputs(
        &self,
        (d, list): (usize, usize),
    ) -> std::collections::BTreeSet<usize> {
        Ctx::new(&self.prepared, &Request::new())
            .member(d, list)
            .expect("BUG: the input schema refers to a planned list")
            .row_arguments
            .iter()
            .map(|&(label, _)| label)
            .collect()
    }

    /// Test the concrete application, since two positions of the same
    /// row definition can bind different fields.
    #[cfg(feature = "compiler")]
    pub(crate) fn written_input(
        &self,
        key: Vec<Seg>,
        path: &[Segment],
        supplied_lists: &[usize],
    ) -> bool {
        matches!(key.last(), Some(Seg::Label(_)))
            && self
                .route_rows(None, key, path, RowSource::Template(supplied_lists))
                .is_some()
    }

    /// The definition of the rows of a supplied list at this key, when the key of every row is
    /// the key of the list followed by the position. A path below a row then follows its key.
    #[cfg(feature = "compiler")]
    pub(crate) fn plain_row(
        &self,
        start: Option<usize>,
        key: &[Seg],
        list: (usize, usize),
    ) -> Option<usize> {
        self.keeps_rows(start, key)
            .then(|| self.row_below(list, 1))
            .flatten()
    }

    /// The segments of the delivered paths of an input, and the caller paths it has.
    #[cfg(all(test, feature = "compiler"))]
    pub(crate) fn delivered_size(&self, instant: u64, mut input: Input) -> (usize, usize) {
        let given = self
            .deliver(
                instant,
                &mut input,
                &mut super::storage::Allocation::Growing,
            )
            .expect("BUG: the input is valid");
        (input.paths.iter().map(Vec::len).sum(), given.nodes.len())
    }

    // A key scan reads its own applications of the written rows. Data supplied for a
    // row reaches both, so the scan and every other reader see the same values.
    fn views(
        &self,
        start: Option<usize>,
        key: &[Seg],
        host: &mut (impl PathBuffers + TableBuffer<Seg>),
    ) -> Result<Vec<Vec<Seg>>, Stop> {
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        let mut keys: Vec<Vec<Seg>> = Vec::new();
        let mut d = Some(start.unwrap_or(ctx.program.root));
        for (i, &s) in key.iter().enumerate() {
            let Some(owner) = d else { break };
            match s {
                Seg::Application(id) => {
                    if let Some(&narrow) = self.rows.views.get(&(owner, id)) {
                        let known = keys.len();
                        for source in 0..=known {
                            let mut view: Vec<Seg> = host.fresh(key.len())?;
                            view.extend_from_slice(if source == known {
                                key
                            } else {
                                keys[source].as_slice()
                            });
                            view[i] = Seg::Application(narrow);
                            host.put(&mut keys, view)?;
                        }
                    }
                    d = ctx.applied_definition(owner, id);
                }
                Seg::Label(list) => {
                    if matches!(key.get(i + 1), Some(Seg::Position(_))) {
                        d = self.rows.children.get(&(owner, list)).copied();
                    }
                }
                Seg::Position(_) => {}
            }
        }
        Ok(keys)
    }

    pub(super) fn deliver(
        &self,
        instant: u64,
        input: &mut Input,
        host: &mut impl Storage,
    ) -> Result<Replacements, RequestError> {
        let mut given = Replacements::default();
        if self.rows.private_inputs.is_empty()
            && self.rows.forward.is_empty()
            && self.rows.alternatives.is_empty()
        {
            return Ok(given);
        }
        input.check_prefixes()?;
        // Delivery must never make an invalid reference in caller data valid.
        for (i, value) in input.values.iter().enumerate() {
            if matches!(value, ReqVal::Amount(_, fs) if fs.iter().any(|f| f.path >= input.paths.len()))
            {
                return Err(RequestError::InvalidValue(i));
            }
        }
        let paths = self.caller_paths(input, &mut given, host)?;
        for &(i, value) in &input.entries {
            if value >= input.values.len() {
                return Err(RequestError::InvalidValue(value));
            }
            let caller = paths
                .get(i)
                .and_then(|path| path.caller)
                .ok_or(RequestError::InvalidPath(i))?;
            given.nodes[caller].supplied = true;
        }
        if !self.rows.cells.is_empty()
            && given.nodes.iter().any(|path| {
                path.supplied
                    && matches!(&path.step, Some((parent, Segment::Position(_)))
                        if given.supplied(*parent))
            })
        {
            return Err(RequestError::Intake);
        }
        let mut places: Vec<Option<Place>> = Vec::new();
        let mut more = Vec::new();
        for (i, path) in paths.iter().enumerate() {
            let caller = path.caller.ok_or(RequestError::InvalidPath(i))?;
            let above = input
                .prefix(i)
                .filter(|_| path.below)
                .and_then(|prefix| Some((prefix, paths[prefix].caller?, places[prefix]?)));
            if let Some((_, parent, above)) = above {
                if let Some((part, place)) = self.deliver_step(above, parent, caller, &given) {
                    input.paths[i].clear();
                    input.paths[i].push(part);
                    append(host, &mut places, Some(place))?;
                    continue;
                }
            }
            // Without the row above it a path starts at the root.
            let (prefix, start) = match above {
                Some((prefix, node, Place::Row(d))) => (Some(prefix), Some((d, node))),
                _ => (None, None),
            };
            let key = given.path(
                start.map_or(Replacements::ROOT, |(_, node)| node),
                caller,
                host,
            )?;
            let mut keys = self.resolve_below(start.map(|(d, _)| d), &key, instant);
            let first = input.paths.len();
            let mut replaced = false;
            let mut sealed = false;
            while let Some(candidate) = keys.next_on(host)? {
                sealed |= self.enters_sealed(start.map(|(d, _)| d), &candidate);
                let Some(translated) = self.replace_rows(start, candidate, &key, &given) else {
                    continue;
                };
                if !self.rows.views.is_empty() {
                    for view in self.views(start.map(|(d, _)| d), &translated, host)? {
                        let copy = append(host, &mut input.paths, view)?;
                        input.try_prefix(copy, prefix, host)?;
                    }
                }
                if replaced {
                    let copy = append(host, &mut input.paths, translated)?;
                    input.try_prefix(copy, prefix, host)?;
                } else {
                    input.paths[i] = translated;
                    if let Some(known) = input.prefixes.get_mut(i) {
                        *known = prefix;
                    }
                    replaced = true;
                }
            }
            if !replaced {
                return Err(RequestError::InvalidPath(i));
            }
            // The paths below a path with one key follow it, unless a sealed path can reject them.
            let place = if input.paths.len() == first && !sealed {
                self.place_at(start.map(|(d, _)| d), &input.paths[i])
            } else {
                None
            };
            append(host, &mut places, place)?;
            if input.paths.len() > first {
                append(host, &mut more, (i, first..input.paths.len()))?;
            }
        }
        if !more.is_empty() {
            let entries = std::mem::take(&mut input.entries);
            for (p, v) in entries {
                append(host, &mut input.entries, (p, v))?;
                if let Ok(at) = more.binary_search_by_key(&p, |(path, _)| *path) {
                    for i in more[at].1.clone() {
                        append(host, &mut input.entries, (i, v))?;
                    }
                }
            }
        }
        if !self.rows.offsets.is_empty() {
            for i in 0..input.entries.len() {
                let (p, v) = input.entries[i];
                let Some((d, field)) = self.field_at(input, &places, p) else {
                    continue;
                };
                if let Some(&label) = self.rows.offsets.get(&(d, field)) {
                    let value = input.clock_offsets(v, host)?;
                    supply_beside(input, p, label, value, host)?;
                }
            }
        }
        if !self.rows.amounts.is_empty() {
            for i in 0..input.entries.len() {
                let (p, v) = input.entries[i];
                let Some((d, field)) = self.field_at(input, &places, p) else {
                    continue;
                };
                let Some(ports) = self.rows.amounts.get(&(d, field)) else {
                    continue;
                };
                for port in ports {
                    let magnitude = match &input.values[v] {
                        ReqVal::Amount(n, fs) if matches!(fs.as_slice(),[f] if f.measure==port.measure && f.unit==port.unit && f.exponent==1) => {
                            Some(copy_amount(n, host)?)
                        }
                        _ => None,
                    };
                    let flag = ReqVal::Bool(magnitude.is_some());
                    supply_beside(input, p, port.flag, flag, host)?;
                    if let Some(value) = magnitude {
                        supply_beside(input, p, port.coefficient, value, host)?;
                    }
                }
            }
        }
        if !self.rows.supplied.is_empty() {
            for i in 0..input.entries.len() {
                let p = input.entries[i].0;
                let Some((d, field)) = self.field_at(input, &places, p) else {
                    continue;
                };
                if let Some(&marker) = self.rows.supplied.get(&(d, field)) {
                    let value = ReqVal::Bool(true);
                    supply_beside(input, p, marker, value, host)?;
                }
            }
        }
        Ok(given)
    }

    /// The caller path of every path of the input. A step below a row adds one node.
    fn caller_paths(
        &self,
        input: &Input,
        given: &mut Replacements,
        host: &mut impl Storage,
    ) -> Result<Vec<Delivery>, RequestError> {
        let root = CallerPath {
            step: None,
            supplied: false,
        };
        append(host, &mut given.nodes, root)?;
        let mut paths: Vec<Delivery> = Vec::new();
        for i in 0..input.paths.len() {
            let above = input.prefix(i).and_then(|prefix| {
                let prefix = &paths[prefix];
                prefix.caller.zip(prefix.given)
            });
            if let Some((parent, place)) = above {
                if let Some((part, place)) = self.caller_step(place, &input.paths[i], host)? {
                    let path = Delivery {
                        caller: Some(given.add(parent, part, host)?),
                        below: true,
                        given: Some(place),
                    };
                    append(host, &mut paths, path)?;
                    continue;
                }
            }
            let full;
            let (mut caller, start, path) = match above {
                Some((parent, Place::Row(d))) => (parent, Some(d), &input.paths[i]),
                _ => {
                    full = input.full_path(i, host)?;
                    (Replacements::ROOT, None, &full)
                }
            };
            let path = match self.input_path(start, path, host)? {
                Some((key, reached, _)) => {
                    for part in key {
                        caller = given.add(caller, part, host)?;
                    }
                    Delivery {
                        caller: Some(caller),
                        below: start.is_some(),
                        given: self.place_at(start, &reached),
                    }
                }
                None => Delivery {
                    caller: None,
                    below: false,
                    given: None,
                },
            };
            append(host, &mut paths, path)?;
        }
        Ok(paths)
    }

    /// The caller segment and the place of one step from a row or a field.
    fn caller_step(
        &self,
        above: Place,
        step: &[Seg],
        host: &mut impl Storage,
    ) -> Result<Option<(Segment, Place)>, Stop> {
        Ok(match (above, step) {
            (Place::Row(d), &[Seg::Label(label)])
                if !self.rows.cell_positions.contains_key(&(d, label)) =>
            {
                match self.sources.definitions[d].members.get(&label) {
                    Some(member) => Some((
                        Segment::Member(copy_name(&member.name, host)?),
                        Place::Field(d, label),
                    )),
                    None => None,
                }
            }
            (Place::Field(d, list), &[Seg::Position(position)]) => self
                .row_below((d, list), position)
                .map(|row| (Segment::Position(position), Place::Row(row))),
            _ => None,
        })
    }

    /// The delivered segment and place of one step of a caller path, as `resolve_keys` and
    /// `route_rows` find them for the whole path. None leaves the path to them.
    fn deliver_step(
        &self,
        above: Place,
        parent: usize,
        caller: usize,
        given: &Replacements,
    ) -> Option<(Seg, Place)> {
        let (_, part) = given.nodes[caller]
            .step
            .as_ref()
            .filter(|(node, _)| *node == parent)?;
        match (above, part) {
            (Place::Row(d), Segment::Member(name)) => {
                let label = self.public_member(d, name)?;
                Some((Seg::Label(label), Place::Field(d, label)))
            }
            (Place::Field(d, list), &Segment::Position(position)) if given.supplied(parent) => {
                let row = self.row_below((d, list), position)?;
                Some((Seg::Position(position), Place::Row(row)))
            }
            _ => None,
        }
    }

    /// The definition of a row of a list of a row, when the row has no application or cell.
    fn row_below(&self, (d, list): (usize, usize), position: usize) -> Option<usize> {
        let key = (d, list, position);
        if position == 0 || self.rows.cells.contains_key(&key) || self.rows.fixed.contains_key(&key)
        {
            return None;
        }
        self.rows.children.get(&(d, list)).copied()
    }

    /// The place of a key, when the paths below it have the same key below their row.
    fn place_at(&self, start: Option<usize>, key: &[Seg]) -> Option<Place> {
        match key {
            [.., Seg::Position(_)] => self.site_below(start, key).map(Place::Row),
            [prefix @ .., Seg::Label(label)] if self.keeps_rows(start, key) => self
                .site_below(start, prefix)
                .map(|d| Place::Field(d, *label)),
            _ => None,
        }
    }

    /// Whether the rows of the list at this key follow it. The rows that an application of a
    /// written row passes on have applications of their own.
    fn keeps_rows(&self, start: Option<usize>, key: &[Seg]) -> bool {
        match key {
            [prefix @ .., Seg::Application(id), Seg::Label(label)] => self
                .site_below(start, prefix)
                .is_some_and(|caller| !self.rows.nested.contains_key(&(caller, *id, *label))),
            [.., Seg::Label(_)] => true,
            _ => false,
        }
    }

    /// Whether a key goes through an application that seals some of its paths.
    fn enters_sealed(&self, start: Option<usize>, key: &[Seg]) -> bool {
        !self.rows.sealed.is_empty()
            && key
                .iter()
                .enumerate()
                .any(|(i, part)| match (*part, &key[..i]) {
                    (Seg::Application(id), above) => self
                        .site_below(start, above)
                        .is_none_or(|d| self.rows.sealed.contains_key(&(d, id))),
                    (Seg::Position(position), [above @ .., Seg::Label(list)]) => {
                        self.site_below(start, above).is_none_or(|d| {
                            self.rows
                                .forward
                                .get(&(d, *list, position))
                                .is_some_and(|&app| self.rows.sealed.contains_key(&(d, app)))
                        })
                    }
                    _ => false,
                })
    }

    /// The definition and label of the member that a delivered path leads to.
    fn field_at(
        &self,
        input: &Input,
        places: &[Option<Place>],
        path: usize,
    ) -> Option<(usize, usize)> {
        let start = match input.prefix(path) {
            Some(prefix) => match places[prefix]? {
                Place::Row(d) => Some(d),
                Place::Field(..) => return None,
            },
            None => None,
        };
        let (Seg::Label(label), prefix) = input.paths[path].split_last()? else {
            return None;
        };
        Some((self.site_below(start, prefix)?, *label))
    }

    /// Definition reached by a concrete instance path.
    pub fn site_at(&self, prefix: &[Seg]) -> Option<usize> {
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        ctx.site_of(prefix)
    }

    /// Definition reached by a key below a row of this definition, or from the root.
    pub(crate) fn site_below(&self, start: Option<usize>, key: &[Seg]) -> Option<usize> {
        let Some(mut d) = start else {
            return self.site_at(key);
        };
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        let mut parts = key.iter();
        while let Some(&part) = parts.next() {
            d = match part {
                Seg::Application(id) => ctx.applied_definition(d, id)?,
                Seg::Label(list) => match parts.next() {
                    Some(&Seg::Position(position)) if position >= 1 => ctx.row_site(d, list)?,
                    _ => return None,
                },
                Seg::Position(_) => return None,
            };
        }
        Some(d)
    }

    /// Resolve a unique named unit at a concrete instance path.
    pub fn unit_at(&self, prefix: &[Seg], name: &str) -> Option<(usize, usize)> {
        self.unit_of(self.site_at(prefix)?, name)
    }

    /// Resolve a unique named unit of a definition.
    pub(crate) fn unit_of(&self, d: usize, name: &str) -> Option<(usize, usize)> {
        let mut units = self.sources.definitions[d]
            .sizes
            .iter()
            .filter(|(_, declaration)| declaration.name.eq_ignore_ascii_case(name));
        let (&unit, _) = units.next()?;
        units.next().is_none().then_some(unit)
    }

    fn delivery_keys<'a>(
        &'a self,
        path: &'a [Segment],
        given: &'a Replacements,
        instant: u64,
    ) -> impl Iterator<Item = Vec<Seg>> + 'a {
        self.resolve_keys(path, instant)
            .filter_map(move |key| self.replace_rows(None, key, path, given))
    }

    /// `start` is the definition and the caller path of the row above the key, if any.
    fn replace_rows(
        &self,
        start: Option<(usize, usize)>,
        key: Vec<Seg>,
        path: &[Segment],
        given: &Replacements,
    ) -> Option<Vec<Seg>> {
        if self.rows.forward.is_empty() && self.rows.cells.is_empty() && self.rows.sealed.is_empty()
        {
            return Some(key);
        }
        self.route_rows(start, key, path, RowSource::Request(given))
    }

    fn route_rows(
        &self,
        start: Option<(usize, usize)>,
        mut key: Vec<Seg>,
        path: &[Segment],
        source: RowSource<'_>,
    ) -> Option<Vec<Seg>> {
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        let (mut d, above) = start.unwrap_or((ctx.program.root, Replacements::ROOT));
        // The caller path leaves out the application of the selected version.
        let family = usize::from(start.is_none() && self.rows.family.is_some());
        let mut owner = d;
        let mut written = 0;
        let follows_source = |owner, app, d, list| {
            ctx.application_binds(owner, app, list)
                || self
                    .rows
                    .inherited_lists
                    .get(&(d, list))
                    .is_some_and(|&port| ctx.application_binds(owner, app, port))
        };
        let mut fixed_rows = 0;
        // The caller path followed so far, and its length.
        let mut caller = (Some(above), 0);
        for i in 0..key.len() {
            let s = key[i];
            match s {
                Seg::Application(id) => {
                    // A fixed row application consumes a list name and position in the caller path.
                    fixed_rows += (2 * self.rows.ancestry(d, id).count()).saturating_sub(1);
                    if let Some(sealed) = self.rows.sealed.get(&(d, id)) {
                        let after = i + 1 + fixed_rows - family;
                        let tail = path.get(after..)?;
                        if seals_path(sealed, tail) {
                            return None;
                        }
                    }
                    owner = d;
                    d = ctx.applied_definition(d, id)?;
                }
                Seg::Position(pos) => {
                    let Seg::Label(list) = key[written - 1] else {
                        unreachable!("BUG: a row follows a list")
                    };
                    let end = i + fixed_rows - family;
                    let supplied = match source {
                        RowSource::Request(given) => {
                            let node = path[caller.1..end]
                                .iter()
                                .fold(caller.0, |node, part| given.find(node?, part).ok());
                            caller = (node, end);
                            // Leave absent positions on the request path so
                            // intake can identify the first missing row.
                            node.is_some_and(|node| given.supplied(node))
                                || !self.rows.forward.contains_key(&(d, list, pos))
                        }
                        // Without a request, only an open list with no written
                        // rows or an enclosing schema array uses the template.
                        // Written applications start at one and are contiguous.
                        #[cfg(feature = "compiler")]
                        RowSource::Template(arrays) => {
                            arrays.binary_search(&end).is_ok()
                                || !self.rows.forward.contains_key(&(d, list, 1))
                        }
                    };
                    if !supplied {
                        if let [.., Seg::Application(app)] = &key[..written - 1] {
                            if follows_source(owner, *app, d, list) {
                                return None;
                            }
                        }
                    }
                    owner = d;
                    if !supplied {
                        let &app = self.rows.forward.get(&(d, list, pos))?;
                        if let Some(sealed) = self.rows.sealed.get(&(d, app)) {
                            if seals_path(sealed, path.get(end + 1..)?) {
                                return None;
                            }
                        }
                        d = ctx.applied_definition(d, app)?;
                        key[written - 1] = Seg::Application(app);
                        continue;
                    }
                    d = *self.rows.children.get(&(d, list))?;
                }
                Seg::Label(label) => {
                    fixed_rows += self.sources.definitions[d]
                        .members
                        .get(&label)?
                        .extra_segments();
                    // The translated prefix already identifies the owner.
                    // Check each list on the way to the terminal field.
                    #[cfg(feature = "compiler")]
                    if let RowSource::Template(_) = source {
                        let sealed = match &key[..written] {
                            [.., Seg::Application(app)] => {
                                ctx.application_binds(owner, *app, label)
                            }
                            [.., Seg::Label(list), Seg::Position(_)] => {
                                ctx.row_binds(owner, *list, label)
                            }
                            _ => false,
                        };
                        if sealed {
                            return None;
                        }
                    }
                    if let Some(&(list, _)) = self.rows.cell_positions.get(&(d, label)) {
                        if let [.., Seg::Application(app)] = &key[..written] {
                            if follows_source(owner, *app, d, list) {
                                return None;
                            }
                        }
                    }
                }
            }
            key[written] = s;
            written += 1;
        }
        key.truncate(written);
        Some(key)
    }
}

impl<P: std::ops::Deref<Target = ExecutionPlan>> Response<P> {
    /// A concrete row's selector is part of the stored key, but not its public spelling.
    fn selected_path<'a>(&self, path: &'a [Segment]) -> std::borrow::Cow<'a, [Segment]> {
        use crate::verified::eval::heap::Draft;
        if !self.plan.rows.variants {
            return std::borrow::Cow::Borrowed(path);
        }
        let mut result = Vec::new();
        for (i, part) in path.iter().enumerate() {
            result.push(part.clone());
            if !matches!(part, Segment::Position(_))
                || i + 1 == path.len()
                || matches!(&path[i+1], Segment::Member(name) if name=="spec")
            {
                continue;
            }
            let Some(row) = self
                .plan
                .delivery_keys(&result, &self.replacements, self.instant)
                .next()
            else {
                continue;
            };
            let Some(site) = self.plan.site_at(&row) else {
                continue;
            };
            let def = &self.plan.sources.definitions[site];
            if !def.identity.name.starts_with(super::VARIANT_PREFIX) {
                continue;
            }
            let Some(label) = def.label("spec") else {
                continue;
            };
            let key = row
                .into_iter()
                .chain([Seg::Label(label)])
                .try_fold(0, |above, step| {
                    self.heap.find(Draft::PathPush(above, step))
                });
            if let Some(ReqVal::Text(tag)) = key
                .and_then(|k| self.request.lookup(k))
                .and_then(|v| self.request.values.get(v))
            {
                if let Some(name) = def
                    .members
                    .values()
                    .find(|field| field.name.chars().map(u32::from).eq(tag.iter().copied()))
                {
                    result.push(Segment::Application(name.name.clone()));
                }
            }
        }
        std::borrow::Cow::Owned(result)
    }

    /// Key used by the dependency graphs for this request, including written rows.
    pub fn key(&self, path: &[Segment]) -> Option<Vec<Seg>> {
        let path = self.selected_path(path);
        let mut keys = self
            .plan
            .delivery_keys(&path, &self.replacements, self.instant);
        keys.next()
    }

    /// Physical graph keys of one path across selectable versions.
    pub fn keys(&self, path: &[Segment]) -> Vec<Vec<Seg>> {
        let path = self.selected_path(path);
        let mut keys: Vec<_> = self
            .plan
            .delivery_keys(&path, &self.replacements, self.instant)
            .collect();
        let rows = &self.plan.rows;
        if !rows.views.is_empty() {
            for i in 0..keys.len() {
                let views = self
                    .plan
                    .views(None, &keys[i], &mut Direct)
                    .unwrap_or_else(|_| {
                        unreachable!("BUG: a direct path buffer cannot refuse a write")
                    });
                keys.extend(views);
            }
        }
        for index in [&rows.supplied, &rows.defaults] {
            if index.is_empty() {
                continue;
            }
            for i in 0..keys.len() {
                let Some((Seg::Label(field), prefix)) = keys[i].split_last() else {
                    continue;
                };
                if let Some(&label) = self
                    .plan
                    .site_at(prefix)
                    .and_then(|d| index.get(&(d, *field)))
                {
                    let mut key = prefix.to_vec();
                    key.push(Seg::Label(label));
                    keys.push(key);
                }
            }
        }
        keys
    }
}
