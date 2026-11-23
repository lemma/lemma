//! How frames are made (`CORE.md` 5.4, 7.1, 7.2, 7.9).

use crate::answers::{Binding, Bound, Element, Frame, Origin, Place, Value};
use crate::planning::Plan;
use crate::programs::{Application, Program, Provider, Request};
use crate::tables::Table;

fn more_slots(slots: Vec<Option<usize>>, count: usize) -> Vec<Option<usize>> {
    let mut all = slots;
    let mut i = 0;
    while i < count {
        all.push(None);
        i += 1;
    }
    all
}

/// The table with one frame more.
fn add_frame(plan: &Plan, mut table: Table, mut frame: Frame) -> Table {
    frame.base = table.slots.len();
    table.slots = more_slots(table.slots, plan.layout.sizes[frame.scope]);
    table.frames.push(frame);
    table
}

/// The term that binds an implicit parameter.
fn find_provider(providers: &[Provider], g: usize) -> Option<usize> {
    let mut found = None;
    let mut i = 0;
    while i < providers.len() && found.is_none() {
        found = provider_at(providers, g, i);
        i += 1;
    }
    found
}

fn provider_at(providers: &[Provider], g: usize, i: usize) -> Option<usize> {
    if providers[i].implicit == g {
        Some(providers[i].term)
    } else {
        None
    }
}

/// The nearest binding of an implicit parameter (5.4).
fn nearest(providers: &[Provider], frame: usize, outer: Binding, g: usize) -> Binding {
    match find_provider(providers, g) {
        None => outer,
        Some(term) => Binding::Place(Place { frame, term }),
    }
}

/// The providers, whose terms are in a frame, inside other bindings.
fn bind(providers: &[Provider], frame: usize, outer: &[Binding]) -> Vec<Binding> {
    let mut all = Vec::new();
    let mut g = 0;
    while g < outer.len() {
        all.push(nearest(providers, frame, outer[g], g));
        g += 1;
    }
    all
}

/// Every implicit parameter has its root binding (7.2).
fn root_bindings(program: &Program) -> Vec<Binding> {
    let mut all = Vec::new();
    let mut g = 0;
    while g < program.implicits.len() {
        all.push(Binding::Root);
        g += 1;
    }
    all
}

/// How an instance is made, and how deep it is among providers.
#[derive(Clone, Copy)]
struct Making {
    origin: Origin,
    depth: usize,
}

/// The table with the frames of an instance: that of its providers, and the instance frame.
fn add_instance(
    plan: &Plan,
    table: Table,
    definition: usize,
    making: Making,
    implicits: Vec<Binding>,
    part: Option<usize>,
) -> Table {
    let outer = table.frames.len();
    let d = &plan.program.definitions[definition];
    let inner = bind(&d.providers, outer, &implicits);
    let providers = Frame {
        scope: d.provider_scope,
        instance: outer + 1,
        origin: making.origin,
        implicits,
        variables: Vec::new(),
        part,
        depth: 2 * outer,
        base: 0,
    };
    let instance = Frame {
        scope: d.scope,
        instance: outer + 1,
        origin: making.origin,
        implicits: inner,
        variables: Vec::new(),
        part,
        depth: making.depth,
        base: 0,
    };
    add_frame(plan, add_frame(plan, table, providers), instance)
}

/// The table with the frames of the root (7.2): that of the root binding terms, then those of
/// the root instance.
pub fn root_table(plan: &Plan) -> Table {
    let table = Table {
        frames: Vec::new(),
        entries: Vec::new(),
        slots: Vec::new(),
    };
    let root = Frame {
        scope: 0,
        instance: 2,
        origin: Origin::Root,
        implicits: root_bindings(&plan.program),
        variables: Vec::new(),
        part: Some(0),
        depth: 0,
        base: 0,
    };
    add_instance(
        plan,
        add_frame(plan, table, root),
        plan.program.root,
        Making {
            origin: Origin::Root,
            depth: 0,
        },
        root_bindings(&plan.program),
        Some(1),
    )
}

/// The part of the request for the instance of an application.
fn child_part(request: &Request, part: Option<usize>, name: usize) -> Option<usize> {
    match part {
        None => None,
        Some(n) => request.parts[n].children[name],
    }
}

/// The table with the frames of the instance of the application at a place (7.9).
pub fn add_application(
    plan: &Plan,
    request: &Request,
    table: Table,
    place: Place,
    application: &Application,
) -> Table {
    let caller = &table.frames[place.frame];
    let implicits = bind(&application.providers, place.frame, &caller.implicits);
    let part = child_part(request, caller.part, application.name);
    add_instance(
        plan,
        table,
        application.definition,
        Making {
            origin: Origin::Application(place),
            depth: 2 * place.frame + 1,
        },
        implicits,
        part,
    )
}

fn add_row(
    plan: &Plan,
    table: Table,
    place: Place,
    definition: usize,
    rows: &[usize],
    j: usize,
) -> Table {
    let implicits = table.frames[place.frame].implicits.clone();
    let making = Making {
        origin: Origin::Row(place, j),
        depth: table.frames[place.frame].depth,
    };
    add_instance(plan, table, definition, making, implicits, Some(rows[j]))
}

/// The table with the frames of the instances of the rows of the request value at a place (7.8).
pub fn add_rows(
    plan: &Plan,
    table: Table,
    place: Place,
    definition: usize,
    rows: &[usize],
) -> Table {
    let mut all = table;
    let mut j = 0;
    while j < rows.len() {
        all = add_row(plan, all, place, definition, rows, j);
        j += 1;
    }
    all
}

fn with_variable(mut variables: Vec<Bound>, bound: Bound) -> Vec<Bound> {
    variables.push(bound);
    variables
}

/// What a variable for an element is bound to.
fn bound_element(element: &Element) -> Bound {
    match element {
        Element::Ready(item) => Bound::Ready(Value::Item(item.clone())),
        Element::Place(place) => Bound::Place(*place),
    }
}

fn add_element(
    plan: &Plan,
    table: Table,
    place: Place,
    scope: usize,
    elements: &[Element],
    j: usize,
) -> Table {
    let caller = &table.frames[place.frame];
    let frame = Frame {
        scope,
        instance: caller.instance,
        origin: Origin::Element(place, j),
        implicits: caller.implicits.clone(),
        variables: with_variable(caller.variables.clone(), bound_element(&elements[j])),
        part: caller.part,
        depth: caller.depth,
        base: 0,
    };
    add_frame(plan, table, frame)
}

/// The table with the frames for the elements of the list operator at a place (7.10).
pub fn add_elements(
    plan: &Plan,
    table: Table,
    place: Place,
    scope: usize,
    elements: &[Element],
) -> Table {
    let mut all = table;
    let mut j = 0;
    while j < elements.len() {
        all = add_element(plan, all, place, scope, elements, j);
        j += 1;
    }
    all
}

/// The table with the frame for the predicates of the parameter of a place (7.8).
pub fn add_predicates(
    plan: &Plan,
    table: Table,
    place: Place,
    scope: usize,
    value: Value,
) -> Table {
    let instance = &table.frames[place.frame];
    let frame = Frame {
        scope,
        instance: place.frame,
        origin: Origin::Predicate(place),
        implicits: instance.implicits.clone(),
        variables: with_variable(Vec::new(), Bound::Ready(value)),
        part: instance.part,
        depth: instance.depth,
        base: 0,
    };
    add_frame(plan, table, frame)
}
