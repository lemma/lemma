//! A supplied list selects request rows for the entire request, independent of
//! input order. Without a replacement each written row has its own application.
use super::row_index::RowIndex;
use super::{ExecutionPlan, Input, LoadError, RequestError, Response, Segment};
use crate::verified::plan::{premises::TableBuffer, types::copy_slice};
use crate::verified::{
    eval::{
        context::Ctx,
        heap::Seg,
        request::{ReqVal, Request},
        storage::{append, Storage},
    },
    ir::program::{Node, Program},
};

/// Request paths are collected once, then searched by prefix throughout execution.
#[derive(Default)]
pub(super) struct Replacements(Vec<Vec<Segment>>);

enum RowSource<'a> {
    Request(&'a Replacements),
    /// Prefix lengths of the enclosing supplied arrays in an input schema.
    #[cfg(feature = "compiler")]
    Template(&'a [usize]),
}

impl Replacements {
    fn contains(&self, key: &[Segment]) -> bool {
        self.0
            .binary_search_by(|path| path.as_slice().cmp(key))
            .is_ok()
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
        let mut rows = Self::default();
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
                } else if let Some(target) = name.strip_prefix("#complete") {
                    append(host, &mut selections, (target, m.expr))?;
                } else if let Some(target) = name.strip_prefix("#supplied") {
                    let invalid = || LoadError::Representation("invalid history supply marker");
                    let label = target.parse::<usize>().map_err(|_| invalid())?;
                    if !matches!(p.exprs.nodes[m.expr], Node::Given(_, Some(v)) if matches!(p.exprs.nodes[v], Node::Boolean(false)))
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
                                for arg in args {
                                    let name =
                                        &sources.definitions[target].members[&arg.label].name;
                                    if let Some((_, suffix)) =
                                        name.strip_prefix("#bound").and_then(|n| n.split_once('/'))
                                    {
                                        let path = super::source::checked_segments(suffix, host)?
                                            .ok_or(LoadError::Representation(
                                            "invalid numbered binding",
                                        ))?;
                                        let sealed = rows.sealed.group(host, (d, app))?;
                                        append(host, sealed, path)?;
                                    }
                                }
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
                    if let Node::Apply(_, app, _) = p.exprs.nodes[item] {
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
                    *slot = app;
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
                .route_rows(key, path, RowSource::Template(supplied_lists))
                .is_some()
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
        input.expand_prefixes(host)?;
        // Expansion must never make an invalid reference in caller data valid.
        for (i, value) in input.values.iter().enumerate() {
            if matches!(value, ReqVal::Amount(_, fs) if fs.iter().any(|f| f.path >= input.paths.len()))
            {
                return Err(RequestError::InvalidValue(i));
            }
        }
        for &(i, value) in &input.entries {
            if value >= input.values.len() {
                return Err(RequestError::InvalidValue(value));
            }
            let path = input.paths.get(i).ok_or(RequestError::InvalidPath(i))?;
            let key = self
                .input_path(path, host)?
                .ok_or(RequestError::InvalidPath(i))?;
            append(host, &mut given.0, key)?;
        }
        given.0.sort_unstable();
        given.0.dedup();
        if !self.rows.cells.is_empty() {
            for key in &given.0 {
                if let Some((Segment::Position(_), parent)) = key.split_last() {
                    if given.contains(parent) {
                        return Err(RequestError::Intake);
                    }
                }
            }
        }
        let n = input.paths.len();
        let mut more = Vec::new();
        for i in 0..n {
            let path = &mut input.paths[i];
            let key = self
                .input_path(path, host)?
                .ok_or(RequestError::InvalidPath(i))?;
            let mut keys = self.resolve_keys(&key, instant);
            let first = input.paths.len();
            let mut replaced = false;
            while let Some(candidate) = keys.next_on(host)? {
                let Some(translated) = self.replace_rows(candidate, &key, &given) else {
                    continue;
                };
                if replaced {
                    append(host, &mut input.paths, translated)?;
                } else {
                    input.paths[i] = translated;
                    replaced = true;
                }
            }
            if !replaced {
                return Err(RequestError::InvalidPath(i));
            }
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
                let Some((Seg::Label(field), prefix)) = input.paths[p].split_last() else {
                    continue;
                };
                if let Some(&label) = self
                    .site_at(prefix)
                    .and_then(|d| self.rows.offsets.get(&(d, *field)))
                {
                    let key = member_key(prefix, label, host)?;
                    let value = input.clock_offsets(v, host)?;
                    input.try_supply(key, value, host)?;
                }
            }
        }
        if !self.rows.amounts.is_empty() {
            for i in 0..input.entries.len() {
                let (p, v) = input.entries[i];
                let Some((Seg::Label(field), prefix)) = input.paths[p].split_last() else {
                    continue;
                };
                let Some(ports) = self
                    .site_at(prefix)
                    .and_then(|d| self.rows.amounts.get(&(d, *field)))
                else {
                    continue;
                };
                let depth = prefix.len();
                for port in ports {
                    let magnitude = match &input.values[v] {
                        ReqVal::Amount(n, fs) if matches!(fs.as_slice(),[f] if f.measure==port.measure && f.unit==port.unit && f.exponent==1) => {
                            Some(copy_amount(n, host)?)
                        }
                        _ => None,
                    };
                    let flag = member_key(&input.paths[p][..depth], port.flag, host)?;
                    input.try_supply(flag, ReqVal::Bool(magnitude.is_some()), host)?;
                    if let Some(value) = magnitude {
                        let key = member_key(&input.paths[p][..depth], port.coefficient, host)?;
                        input.try_supply(key, value, host)?;
                    }
                }
            }
        }
        if !self.rows.supplied.is_empty() {
            for i in 0..input.entries.len() {
                let path = &input.paths[input.entries[i].0];
                if let Some((prefix, label)) = self.supply_marker(path) {
                    let marker = member_key(prefix, label, host)?;
                    input.try_supply(marker, ReqVal::Bool(true), host)?;
                }
            }
        }
        Ok(given)
    }

    /// Definition reached by a concrete instance path.
    pub fn site_at(&self, prefix: &[Seg]) -> Option<usize> {
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        ctx.site_of(prefix)
    }

    /// Resolve a unique named unit at a concrete instance path.
    pub fn unit_at(&self, prefix: &[Seg], name: &str) -> Option<(usize, usize)> {
        let d = self.site_at(prefix)?;
        let mut units = self.sources.definitions[d]
            .sizes
            .iter()
            .filter(|(_, declaration)| declaration.name.eq_ignore_ascii_case(name));
        let (&unit, _) = units.next()?;
        units.next().is_none().then_some(unit)
    }

    fn supply_marker<'a>(&self, key: &'a [Seg]) -> Option<(&'a [Seg], usize)> {
        let (Seg::Label(label), prefix) = key.split_last()? else {
            return None;
        };
        let d = self.site_at(prefix)?;
        let marker = *self.rows.supplied.get(&(d, *label))?;
        Some((prefix, marker))
    }

    fn delivery_keys<'a>(
        &'a self,
        path: &'a [Segment],
        given: &'a Replacements,
        instant: u64,
    ) -> impl Iterator<Item = Vec<Seg>> + 'a {
        self.resolve_keys(path, instant)
            .filter_map(move |key| self.replace_rows(key, path, given))
    }

    fn replace_rows(
        &self,
        key: Vec<Seg>,
        path: &[Segment],
        given: &Replacements,
    ) -> Option<Vec<Seg>> {
        if self.rows.forward.is_empty() && self.rows.cells.is_empty() && self.rows.sealed.is_empty()
        {
            return Some(key);
        }
        self.route_rows(key, path, RowSource::Request(given))
    }

    fn route_rows(
        &self,
        mut key: Vec<Seg>,
        path: &[Segment],
        source: RowSource<'_>,
    ) -> Option<Vec<Seg>> {
        let request = Request::new();
        let ctx = Ctx::new(&self.prepared, &request);
        let mut d = ctx.program.root;
        let mut owner = d;
        let mut written = 0;
        let mut fixed_rows = 0;
        for i in 0..key.len() {
            let s = key[i];
            match s {
                Seg::Application(id) => {
                    // A fixed row application consumes a list name and position in the caller path.
                    fixed_rows += (2 * self.rows.ancestry(d, id).count()).saturating_sub(1);
                    if let Some(sealed) = self.rows.sealed.get(&(d, id)) {
                        let after = i + 1 + fixed_rows - usize::from(self.rows.family.is_some());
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
                    let end = i + fixed_rows - usize::from(self.rows.family.is_some());
                    owner = d;
                    let supplied = match source {
                        RowSource::Request(given) => given.contains(&path[..end]),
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
                        let &app = self.rows.forward.get(&(d, list, pos))?;
                        d = ctx.applied_definition(d, app)?;
                        key[written - 1] = Seg::Application(app);
                        continue;
                    }
                    d = *self.rows.children.get(&(d, list))?;
                }
                Seg::Label(label) => {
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
                            if ctx.application_binds(owner, *app, list) {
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
    /// Key used by the dependency graphs for this request, including written rows.
    pub fn key(&self, path: &[Segment]) -> Option<Vec<Seg>> {
        self.plan
            .delivery_keys(path, &self.replacements, self.instant)
            .next()
    }

    /// Physical graph keys of one path across selectable versions.
    pub fn keys(&self, path: &[Segment]) -> Vec<Vec<Seg>> {
        let mut keys: Vec<_> = self
            .plan
            .delivery_keys(path, &self.replacements, self.instant)
            .collect();
        if !self.plan.rows.supplied.is_empty() {
            for i in 0..keys.len() {
                if let Some((prefix, label)) = self.plan.supply_marker(&keys[i]) {
                    let mut key = prefix.to_vec();
                    key.push(Seg::Label(label));
                    keys.push(key);
                }
            }
        }
        keys
    }
}
