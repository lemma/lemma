//! The swap of two roots: on keys, on cells, an involution, and the roots of a key.

use super::{all_below, first_root, has_zero, path_of, swap_path, zero_to_one, Renamer, Swap};
use crate::eval::cells::{
    frame_extend, make_frame, make_instance, path_segments, thunk_pending, thunk_ready, value_inst,
    value_list,
};
use crate::eval::heap::{Arg, Cell, Heap, Row, Seg};
use crate::eval::keyed::intern_table;
use crate::eval::outcome::Place;

fn key(heap: &mut Heap, segs: &[Seg]) -> usize {
    path_of(heap, segs)
}

#[test]
fn keys_swap_below_either_root_and_stay_elsewhere() {
    let mut heap = Heap::new();
    let a = key(&mut heap, &[Seg::Label(0), Seg::Position(0)]);
    let b = key(
        &mut heap,
        &[Seg::Application(3), Seg::Label(1), Seg::Position(0)],
    );
    let s = Swap { a, b };
    let below_a = key(&mut heap, &[Seg::Label(0), Seg::Position(0), Seg::Label(5)]);
    let below_b = key(
        &mut heap,
        &[
            Seg::Application(3),
            Seg::Label(1),
            Seg::Position(0),
            Seg::Label(5),
        ],
    );
    let other = key(&mut heap, &[Seg::Label(0), Seg::Position(1)]);
    assert_eq!(swap_path(&mut heap, s, below_a), below_b);
    assert_eq!(swap_path(&mut heap, s, below_b), below_a);
    assert_eq!(swap_path(&mut heap, s, a), b);
    assert_eq!(swap_path(&mut heap, s, other), other);
    assert_eq!(swap_path(&mut heap, s, 0), 0);
}

#[test]
fn roots_of_a_key() {
    let segs = [
        Seg::Label(0),
        Seg::Position(0),
        Seg::Application(2),
        Seg::Position(0),
        Seg::Label(1),
        Seg::Position(0),
    ];
    assert_eq!(first_root(&segs, 0), Some(2));
    assert_eq!(first_root(&segs, 3), Some(6));
    assert_eq!(first_root(&segs, 7), None);
    let mut heap = Heap::new();
    let k = key(&mut heap, &segs);
    assert!(has_zero(&heap, k));
    let one = zero_to_one(&mut heap, k);
    assert!(!has_zero(&heap, one));
    assert_eq!(path_segments(&heap, one).len(), 6);
}

#[test]
fn cells_swap_and_swap_back() {
    let mut heap = Heap::new();
    let a = key(&mut heap, &[Seg::Label(0), Seg::Position(0)]);
    let b = key(&mut heap, &[Seg::Label(1), Seg::Position(0)]);
    let s = Swap { a, b };
    let pa = key(
        &mut heap,
        &[Seg::Label(0), Seg::Position(0), Seg::Application(4)],
    );
    let ra = make_instance(&mut heap, 1, a, Vec::new());
    let fa = make_frame(&mut heap, ra, Some(0));
    let arg = thunk_pending(&mut heap, 9, fa);
    let ja = make_instance(
        &mut heap,
        2,
        pa,
        vec![Arg {
            label: 3,
            thunk: arg,
        }],
    );
    let v = value_inst(&mut heap, ja);
    let t = thunk_ready(&mut heap, v);
    let lv = value_list(&mut heap, vec![t, arg]);
    let fe = frame_extend(&mut heap, fa, 7, t, 0);
    let mut r = Renamer::new();
    let sw = r.cell(&mut heap, s, lv);
    assert_ne!(sw, lv);
    assert_eq!(r.cell(&mut heap, s, sw), lv);
    let p = Place {
        frame: fe,
        expr: 11,
    };
    let q = r.place(&mut heap, s, p);
    assert_ne!(q.frame, p.frame);
    assert_eq!(r.place(&mut heap, s, q).frame, p.frame);
    // a cell that holds no key below either root is itself
    let root = make_instance(&mut heap, 0, 0, Vec::new());
    let rf = make_frame(&mut heap, root, Some(0));
    assert_eq!(r.cell(&mut heap, s, rf), rf);
    assert!(all_below(&heap, fe, a));
    assert!(!all_below(&heap, fe, b));
    assert!(!all_below(&heap, rf, a));
}

#[test]
fn a_renamed_table_with_keys_has_its_index() {
    let mut heap = Heap::new();
    let a = key(&mut heap, &[Seg::Label(0), Seg::Position(0)]);
    let b = key(&mut heap, &[Seg::Label(1), Seg::Position(0)]);
    let i = make_instance(&mut heap, 1, a, Vec::new());
    let vi = value_inst(&mut heap, i);
    let rows = [Row {
        instance: i,
        key_start: 1,
        key_len: 0,
    }];
    let table = intern_table(&mut heap, &rows, &[vi]);
    assert!(heap.lookup_of.get((table, 0, 0)).is_some());
    let mut r = Renamer::new();
    let renamed = r.cell(&mut heap, Swap { a, b }, table);
    assert_ne!(renamed, table);
    assert!(matches!(heap.cells[renamed], Cell::Keyed(_, _)));
    assert!(heap.lookup_of.get((renamed, 0, 0)).is_some());
}
