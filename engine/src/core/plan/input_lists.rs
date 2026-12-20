//! Check request-visible list declarations after scope and type checking.

use crate::eval::context::{tables_of, Ctx};
use crate::eval::heap::Seg;
use crate::eval::intake::suppliable;
use crate::eval::query::graph::{site_definitions, site_edges};
use crate::eval::request::Request;
use crate::eval::storage::{Stop, Storage};
use crate::ir::annotations::Annotations;
use crate::ir::program::{Member, Node, Program};
use crate::ir::syntax::Ty;
use crate::plan::room::{room, try_room};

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

/// Check lists with checked allocation of the annotation counting buffers.
pub fn try_missing_list_fallback<M: Storage>(
    program: &Program,
    annotations: &Annotations,
    host: &mut M,
) -> Result<Option<(usize, usize)>, Stop> {
    try_room(program, annotations, host)?;
    Ok(find_missing(program, annotations))
}

/// `missing_list_fallback` on a machine that has room for the program.
fn find_missing(program: &Program, annotations: &Annotations) -> Option<(usize, usize)> {
    let mut d = 0;
    while d < program.definitions.len() {
        if has_candidate(program, &program.definitions[d].members) {
            let tables = tables_of(program, annotations);
            let request = Request::new();
            return check_sites(Ctx {
                program,
                annotations,
                tables: &tables,
                request: &request,
            });
        }
        d += 1;
    }
    None
}

fn check_sites(ctx: Ctx) -> Option<(usize, usize)> {
    let root = ctx.program.root;
    if let Some(label) = unbound_list(ctx, root, None) {
        return Some((root, label));
    }
    let edges = site_edges(ctx);
    let sites = site_definitions(ctx, &edges);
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
