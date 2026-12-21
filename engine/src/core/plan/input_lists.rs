//! Check request-visible list declarations after scope and type checking.

use crate::eval::context::{counted_tables, try_declarations, try_indexed_tables, Ctx, Tables};
use crate::eval::heap::Seg;
use crate::eval::intake::suppliable;
use crate::eval::query::graph::{site_definitions, site_edges, try_sites};
use crate::eval::request::Request;
use crate::eval::storage::{Stop, Storage};
use crate::ir::annotations::Annotations;
use crate::ir::program::{Member, Node, Program};
use crate::ir::syntax::Ty;
use crate::plan::room::{room, try_index};

fn needs_fallback(program: &Program, member: &Member) -> bool {
    matches!(member.ty, Ty::List(_))
        && matches!(program.exprs.nodes[member.expr], Node::Given(_, None))
        && suppliable(&member.ty)
}

fn has_candidate(program: &Program, members: &[Member]) -> bool {
    let mut i = 0;
    while i < members.len() {
        if needs_fallback(program, &members[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Return the definition and label of the first list that a request can supply
/// but that has no value when omitted. Bindings protect only the application
/// that supplied them. A row is always a fresh input site. It stops when the machine has no room
/// for the program (`room`).
pub fn missing_list_fallback(
    program: &Program,
    annotations: &Annotations,
) -> Result<Option<(usize, usize)>, Stop> {
    room(program, annotations)?;
    Ok(find_missing(program, annotations))
}

/// Reserve the declaration and unit indexes only when a list needs a site check.
pub fn try_missing_list_fallback<M: Storage>(
    program: &Program,
    annotations: &Annotations,
    host: &mut M,
) -> Result<Option<(usize, usize)>, Stop> {
    let roots = try_index(program, annotations, host)?;
    if needs_sites(program) {
        let members = try_declarations(program, host)?;
        let tables = try_indexed_tables(program, annotations, members, roots, host)?;
        let request = Request::new();
        let ctx = Ctx {
            program,
            annotations,
            tables: &tables,
            request: &request,
        };
        let root = program.root;
        if let Some(label) = unbound_list(ctx, root, None) {
            return Ok(Some((root, label)));
        }
        let (edges, sites) = try_sites(ctx, host)?;
        Ok(check_parents(ctx, &edges, &sites))
    } else {
        Ok(None)
    }
}

fn needs_sites(program: &Program) -> bool {
    let mut d = 0;
    while d < program.definitions.len() {
        if has_candidate(program, &program.definitions[d].members) {
            return true;
        }
        d += 1;
    }
    false
}

fn find_missing(program: &Program, annotations: &Annotations) -> Option<(usize, usize)> {
    if needs_sites(program) {
        let tables = counted_tables(program, annotations);
        check_tables(program, annotations, &tables)
    } else {
        None
    }
}

fn check_tables(
    program: &Program,
    annotations: &Annotations,
    tables: &Tables,
) -> Option<(usize, usize)> {
    let request = Request::new();
    check_sites(Ctx {
        program,
        annotations,
        tables,
        request: &request,
    })
}

fn check_sites(ctx: Ctx) -> Option<(usize, usize)> {
    let root = ctx.program.root;
    if let Some(label) = unbound_list(ctx, root, None) {
        return Some((root, label));
    }
    let edges = site_edges(ctx);
    let sites = site_definitions(ctx, &edges);
    check_parents(ctx, &edges, &sites)
}

fn check_parents(ctx: Ctx, edges: &[Vec<(Seg, usize)>], sites: &[bool]) -> Option<(usize, usize)> {
    let mut parent = 0;
    while parent < edges.len() {
        if sites[parent] {
            if let Some(missing) = check_edges(ctx, parent, &edges[parent]) {
                return Some(missing);
            }
        }
        parent += 1;
    }
    None
}

fn check_edges(ctx: Ctx, parent: usize, outgoing: &[(Seg, usize)]) -> Option<(usize, usize)> {
    let mut i = 0;
    while i < outgoing.len() {
        let (step, target) = outgoing[i];
        let application = match step {
            Seg::Application(n) => Some((parent, n)),
            Seg::Label(_) => None,
            Seg::Position(_) => panic!("BUG: a site edge starts at a label or application"),
        };
        if let Some(label) = unbound_list(ctx, target, application) {
            return Some((target, label));
        }
        i += 1;
    }
    None
}

fn unbound_list(ctx: Ctx, d: usize, application: Option<(usize, usize)>) -> Option<usize> {
    let members = &ctx.program.definitions[d].members;
    let mut i = 0;
    while i < members.len() {
        let m = &members[i];
        if needs_fallback(ctx.program, m) {
            let bound = match application {
                Some((parent, n)) => ctx.application_binds(parent, n, m.label),
                None => false,
            };
            if !bound {
                return Some(m.label);
            }
        }
        i += 1;
    }
    None
}
