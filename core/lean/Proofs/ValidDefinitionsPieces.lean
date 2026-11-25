import Proofs.ValidWriting

/-! What numbering writes of a definition, in the order in which it is written (part 1b of
`TreesValid`): trees of spots, and the terms of parameters. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs.ValidDefinitions

open Specification Arranging ir.program Valid
open TreesAccepted (bind_iff ok_inj loop_partial index_partial next_partial each_partial)

/-! ## Vectors -/

theorem pushed_eq {α : Type} {v r : alloc.vec.Vec α} {a : α} (h : math.vectors.pushed v a = ok r) :
    r.val = v.val ++ [a] := by
  by_cases hv : v.val.length < Usize.max
  · exact TreesAccepted.pushed_partial h hv
  · unfold math.vectors.pushed alloc.vec.Vec.push at h
    simp only [] at h
    split at h
    · scalar_tac
    · simp at h

theorem added_eq {α : Type} {v r : alloc.vec.Vec α} {a : α} (h : ir.numbering.added v a = ok r) :
    r.val = if v.val.length < ir.numbering.ROOM.val then v.val ++ [a] else v.val := by
  unfold ir.numbering.added at h
  simp only [] at h
  split at h
  · next hc =>
    rw [ite_eq_left (by simpa using hc)]
    exact pushed_eq h
  · next hc =>
    rw [ite_eq_right (by simpa using hc), ok_inj h]

theorem added_small {α : Type} {v r : alloc.vec.Vec α} {a : α} (h : ir.numbering.added v a = ok r)
    (hs : r.val.length ≤ planning.sizes.SIZE.val) : r.val = v.val ++ [a] :=
  (TreesAccepted.added_partial h).2 hs

theorem added_prefix {α : Type} {v r : alloc.vec.Vec α} {a : α} (h : ir.numbering.added v a = ok r) :
    v.val <+: r.val := (TreesAccepted.added_partial h).1

theorem added_length {α β : Type} {v r : alloc.vec.Vec α} {a : α} {v' r' : alloc.vec.Vec β} {a' : β}
    (h : ir.numbering.added v a = ok r) (h' : ir.numbering.added v' a' = ok r')
    (hl : v.val.length = v'.val.length) : r.val.length = r'.val.length := by
  rw [added_eq h, added_eq h', hl]
  split <;> simp [hl]

theorem push_eq {terms : alloc.vec.Vec Node} {scope : Usize} {ty : Ty} {term : Term}
    {w : ir.numbering.Written} (h : ir.numbering.push terms scope ty term = ok w) :
    w.place.val = terms.val.length ∧ ir.numbering.added terms ⟨scope, ty, term⟩ = ok w.terms := by
  unfold ir.numbering.push at h
  simp only [ty_clone, bind_iff, bind_ok, Result.ok.injEq] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨by simp, hv⟩

/-- So much is added, while there is room. -/
def Grows {α : Type} (a b : alloc.vec.Vec α) (n : Nat) : Prop :=
  a.val.length ≤ ir.numbering.ROOM.val → b.val.length = min ir.numbering.ROOM.val (a.val.length + n)

theorem Grows.same {α : Type} (a : alloc.vec.Vec α) : Grows a a 0 := fun h => by omega

theorem Grows.trans {α : Type} {a b c : alloc.vec.Vec α} {n m : Nat} (h : Grows a b n)
    (h' : Grows b c m) : Grows a c (n + m) := fun ha => by
  have h1 := h ha
  have h2 := h' (by omega)
  omega

theorem added_grows {α : Type} {v r : alloc.vec.Vec α} {a : α}
    (h : ir.numbering.added v a = ok r) : Grows v r 1 := fun hv => by
  rw [added_eq h]
  split
  · simp
    omega
  · omega

theorem push_grows {terms : alloc.vec.Vec Node} {scope : Usize} {ty : Ty} {term : Term}
    {w : ir.numbering.Written} (h : ir.numbering.push terms scope ty term = ok w) :
    Grows terms w.terms 1 := added_grows (push_eq h).2

theorem capped_eq {a b r : Usize} (h : ir.numbering.capped a b = ok r) :
    r.val = if a.val ≤ ir.numbering.ROOM.val ∧ b.val ≤ ir.numbering.ROOM.val then a.val + b.val
      else ir.numbering.ROOM.val := by
  unfold ir.numbering.capped at h
  split at h
  · next ha =>
    split at h
    · next hb =>
      rw [ite_eq_left ⟨by simpa using ha, by simpa using hb⟩]
      have := UScalar.add_equiv a b
      rw [h] at this
      exact this.2.1
    · next hb =>
      rw [ite_eq_right (fun hx => hb (by simpa using hx.2)), ok_inj h]
  · next ha =>
    rw [ite_eq_right (fun hx => ha (by simpa using hx.1)), ok_inj h]

/-- Ascending lists with the same elements. -/
theorem ascending_eq {l m : List Nat} (hl : l.Pairwise (· < ·)) (hm : m.Pairwise (· < ·))
    (h : ∀ a, a ∈ l ↔ a ∈ m) : l = m :=
  List.SortedLT.eq_of_mem_iff hl.sortedLT hm.sortedLT (fun a => h a)

theorem take_zip {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    (l.take (i + 1)).zipIdx = (l.take i).zipIdx ++ [(a, i)] := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [take_next h, List.zipIdx_append, List.length_take]
  simp
  omega

/-! ## Pieces -/

/-- A tree that is written: where, and as what. -/
structure Seg where
  spot : Spot
  scope : Usize
  terms : List ir.tree.Term
  first : Nat
  last : Nat
  place : Nat → Usize
  found : Nat → Usize

def Seg.root (g : Seg) : Usize := g.place (g.terms.length - 1)

def Seg.key (g : Seg) : Spot × List ir.tree.Term := (g.spot, g.terms)

/-- What is written: a tree, or the terms of a parameter. -/
inductive Piece where
  | tree (g : Seg)
  | pair (own asked : Usize)

def segs (ps : List Piece) : List Seg := ps.filterMap fun
  | .tree g => some g
  | .pair _ _ => none

theorem segs_append (ps qs : List Piece) : segs (ps ++ qs) = segs ps ++ segs qs := by
  simp [segs]

theorem segs_tree (g : Seg) : segs [.tree g] = [g] := rfl

theorem segs_pair (e e' : Usize) : segs [.pair e e'] = [] := rfl

theorem segs_trees (gs : List Seg) : segs (gs.map .tree) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [segs] at ih ⊢

/-- The spot is written, with its last term at a place. -/
def At (ps : List Piece) (s : Spot) (e : Usize) : Prop := ∃ g ∈ segs ps, g.spot = s ∧ g.root = e

theorem At.left {ps : List Piece} {s : Spot} {e : Usize} (h : At ps s e) (qs : List Piece) :
    At (ps ++ qs) s e := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, by rw [segs_append]; exact List.mem_append_left _ hg, h⟩

theorem At.right {qs : List Piece} {s : Spot} {e : Usize} (h : At qs s e) (ps : List Piece) :
    At (ps ++ qs) s e := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, by rw [segs_append]; exact List.mem_append_right _ hg, h⟩

/-- Pieces are written one after another, from one node up to another. -/
inductive Chain (nodes : List Node) (bodies : Nat → Option ir.numbering.Placed)
    (literal : Nat → Nat → Option Usize) : Nat → List Piece → Nat → Prop
  | nil {a} : Chain nodes bodies literal a [] a
  | tree {a ps} {g : Seg} : Chain nodes bodies literal a ps g.first →
      TreeAt nodes g.scope bodies literal g.terms g.first g.last g.place g.found →
      Chain nodes bodies literal a (ps ++ [.tree g]) g.last
  | pair {a ps scope ty k} {e e' : Usize} : Chain nodes bodies literal a ps e.val →
      nodes[e.val]? = some ⟨scope, ty, .Parameter k⟩ → e'.val = e.val + 1 →
      nodes[e'.val]? = some ⟨scope, ty, .Given k⟩ →
      Chain nodes bodies literal a (ps ++ [.pair e e']) (e.val + 2)

variable {nodes more : List Node} {bodies bodies' : Nat → Option ir.numbering.Placed}
  {literal literal' : Nat → Nat → Option Usize} {a b c : Nat} {ps qs : List Piece}

theorem Chain.later (h : Chain nodes bodies literal a ps b) (hp : nodes <+: more) :
    Chain more bodies literal a ps b := by
  induction h with
  | nil => exact .nil
  | tree _ ht ih => exact .tree ih (ht.later hp)
  | pair _ h1 h2 h3 ih => exact .pair ih (at_prefix hp h1) h2 (at_prefix hp h3)

theorem Chain.known (h : Chain nodes bodies literal a ps b)
    (hb : ∀ b pl, bodies b = some pl → bodies' b = some pl)
    (hl : ∀ f k e, literal f k = some e → literal' f k = some e) :
    Chain nodes bodies' literal' a ps b := by
  induction h with
  | nil => exact .nil
  | tree _ ht ih => exact .tree ih (ht.known hb hl)
  | pair _ h1 h2 h3 ih => exact .pair ih h1 h2 h3

theorem Chain.append (h : Chain nodes bodies literal a ps b)
    (h' : Chain nodes bodies literal b qs c) : Chain nodes bodies literal a (ps ++ qs) c := by
  induction h' with
  | nil => simpa using h
  | tree _ ht ih => rw [← List.append_assoc]; exact .tree ih ht
  | pair _ h1 h2 h3 ih => rw [← List.append_assoc]; exact .pair ih h1 h2 h3

theorem tree_lt {scope : Usize} {ts : List ir.tree.Term} {first last : Nat} {place found : Nat → Usize}
    (h : TreeAt nodes scope bodies literal ts first last place found) : first < last := by
  have hn : 0 < ts.length := List.length_pos_iff.mpr h.nonempty
  have := h.within 0 hn
  omega

theorem Chain.le (h : Chain nodes bodies literal a ps b) : a ≤ b := by
  induction h with
  | nil => exact Nat.le_refl _
  | tree _ ht ih => have := tree_lt ht; omega
  | pair _ _ _ _ ih => omega

/-- Every tree is where the chain is. -/
theorem Chain.trees (h : Chain nodes bodies literal a ps b) : ∀ g ∈ segs ps,
    TreeAt nodes g.scope bodies literal g.terms g.first g.last g.place g.found ∧ a ≤ g.first ∧
      g.last ≤ b := by
  induction h with
  | nil => simp [segs]
  | tree hc ht ih =>
    intro g hg
    rw [segs_append, segs_tree, List.mem_append, List.mem_singleton] at hg
    have := tree_lt ht
    rcases hg with hg | rfl
    · obtain ⟨h1, h2, h3⟩ := ih g hg
      exact ⟨h1, h2, by omega⟩
    · exact ⟨ht, hc.le, Nat.le_refl _⟩
  | pair hc h1 h2 h3 ih =>
    intro g hg
    rw [segs_append, segs_pair, List.append_nil] at hg
    obtain ⟨h1, h2, h3⟩ := ih g hg
    exact ⟨h1, h2, by omega⟩

theorem Chain.apart (h : Chain nodes bodies literal a ps b) :
    (segs ps).Pairwise fun g g' => g.last ≤ g'.first := by
  induction h with
  | nil => simp [segs]
  | tree hc ht ih =>
    rw [segs_append, segs_tree, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, fun g hg g' hg' => ?_⟩
    obtain rfl := List.mem_singleton.mp hg'
    exact (hc.trees g hg).2.2
  | pair hc h1 h2 h3 ih => rw [segs_append, segs_pair, List.append_nil]; exact ih

/-- There are no other nodes. -/
theorem Chain.all (h : Chain nodes bodies literal a ps b) : ∀ e, a ≤ e → e < b →
    (∃ g ∈ segs ps, g.first ≤ e ∧ e < g.last) ∨
      ∃ o o', Piece.pair o o' ∈ ps ∧ (e = o.val ∨ e = o'.val) := by
  induction h with
  | nil => intro e h1 h2; omega
  | @tree ps g hc ht ih =>
    intro e h1 h2
    rcases Nat.lt_or_ge e g.first with hlt | hge
    · rcases ih e h1 hlt with ⟨g', hg, h⟩ | ⟨o, o', hp, h⟩
      · exact .inl ⟨g', by rw [segs_append]; exact List.mem_append_left _ hg, h⟩
      · exact .inr ⟨o, o', List.mem_append_left _ hp, h⟩
    · exact .inl ⟨g, by rw [segs_append]; exact List.mem_append_right _ (by simp [segs_tree]),
        hge, h2⟩
  | @pair ps _ _ _ o o' hc h1 h2 h3 ih =>
    intro e h1 h2
    rcases Nat.lt_or_ge e o.val with hlt | hge
    · rcases ih e h1 hlt with ⟨g', hg, h⟩ | ⟨o, o', hp, h⟩
      · exact .inl ⟨g', by rw [segs_append]; exact List.mem_append_left _ hg, h⟩
      · exact .inr ⟨o, o', List.mem_append_left _ hp, h⟩
    · exact .inr ⟨o, o', List.mem_append_right _ (by simp), by omega⟩

/-! ## Operators and applications -/

/-- The places of the terms that have a number, with their numbers. -/
def items (key : ir.tree.Form → Option Nat) (g : Seg) : List (Usize × Nat) :=
  g.terms.zipIdx.filterMap fun q => (key q.1.form).map fun k => (g.place q.2, k)

/-- The nodes from one up to another that pass a test. -/
def tested (test : Term → Bool) (nodes : List Node) (a n : Nat) : List Nat :=
  (List.range' a n).filter fun e => ((nodes[e]?).map fun x => test x.term).getD false

theorem mem_tested {test : Term → Bool} {n e : Nat} : e ∈ tested test nodes a n ↔
    a ≤ e ∧ e < a + n ∧ ∃ x, nodes[e]? = some x ∧ test x.term = true := by
  unfold tested
  rw [List.mem_filter, List.mem_range'_1, and_assoc]
  cases nodes[e]? <;> simp

theorem tested_split {test : Term → Bool} (a n m : Nat) :
    tested test nodes a (n + m) = tested test nodes a n ++ tested test nodes (a + n) m := by
  unfold tested
  rw [← List.filter_append, List.range'_append_1]

/-- A test of terms is one of forms. -/
structure Tests (key : ir.tree.Form → Option Nat) (test : Term → Bool) : Prop where
  put : ∀ {bodies literal found f ps term}, Put bodies literal found f ps term →
    test term = (key f).isSome
  binder : ∀ k, test (.Binder k) = false
  parameter : ∀ k, test (.Parameter k) = false
  given : ∀ k, test (.Given k) = false

theorem tree_tested {key : ir.tree.Form → Option Nat} {test : Term → Bool} (ht : Tests key test)
    {g : Seg} (h : TreeAt nodes g.scope bodies literal g.terms g.first g.last g.place g.found) :
    tested test nodes g.first (g.last - g.first) = (items key g).map (·.1.val) := by
  refine ascending_eq (List.Pairwise.filter _ (List.pairwise_lt_range' _)) ?_ fun e => ?_
  · rw [List.pairwise_map]
    have hz : g.terms.zipIdx.Pairwise fun q q' => q.2 < q'.2 := by
      have : (g.terms.zipIdx.map Prod.snd).Pairwise (· < ·) := by
        rw [List.zipIdx_map_snd]
        exact List.pairwise_lt_range' _
      exact List.pairwise_map.mp this
    unfold items
    refine List.Pairwise.filterMap _ (R := fun q q' => q.2 < q'.2 ∧ q'.2 < g.terms.length) ?_ ?_
    · rintro q q' ⟨h1, h2⟩ b hb b' hb'
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hb'
      exact h.order _ _ h1 h2
    · refine hz.imp_of_mem fun {q q'} _ hq' hlt => ⟨hlt, ?_⟩
      have := List.mem_zipIdx_iff_getElem?.mp hq'
      exact (List.getElem?_eq_some_iff.mp this).1
  · rw [mem_tested]
    constructor
    · rintro ⟨h1, h2, x, hx, htest⟩
      rcases h.all e h1 (by omega) with ⟨i, hi, rfl⟩ | ⟨i, y, b, hy, hb, rfl⟩
      · have hy : g.terms[i]? = some g.terms[i] := List.getElem?_eq_getElem hi
        obtain ⟨term, hn, hput⟩ := h.node i _ hy
        rw [hx] at hn
        obtain rfl := Option.some.inj hn
        rw [ht.put hput] at htest
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp htest
        refine List.mem_map.mpr ⟨(g.place i, k), List.mem_filterMap.mpr ⟨(g.terms[i], i), ?_, ?_⟩, rfl⟩
        · exact List.mem_zipIdx_iff_getElem?.mpr hy
        · simp [hk]
      · obtain ⟨pl, -, hn, -⟩ := h.elements i y b hy hb
        rw [hx] at hn
        obtain rfl := Option.some.inj hn
        rw [ht.binder] at htest
        simp at htest
    · intro he
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      obtain ⟨⟨y, i⟩, hy, hk⟩ := List.mem_filterMap.mp hq
      obtain ⟨k, hk0, rfl⟩ := Option.map_eq_some_iff.mp hk
      have hy : g.terms[i]? = some y := List.mem_zipIdx_iff_getElem?.mp hy
      obtain ⟨term, hn, hput⟩ := h.node i y hy
      have hw := h.within i (List.getElem?_eq_some_iff.mp hy).1
      refine ⟨hw.1, by simp only; omega, _, hn, ?_⟩
      simp only at hk0
      rw [ht.put hput, hk0]
      rfl

theorem Chain.tested {key : ir.tree.Form → Option Nat} {test : Term → Bool} (ht : Tests key test)
    (h : Chain nodes bodies literal a ps b) :
    tested test nodes a (b - a) = ((segs ps).flatMap (items key)).map (·.1.val) := by
  induction h with
  | nil => simp [ValidDefinitions.tested, segs]
  | @tree ps g hc hg ih =>
    have h1 := hc.le
    have h2 := tree_lt hg
    have e : g.last - a = (g.first - a) + (g.last - g.first) := by omega
    rw [e, tested_split, ih, segs_append, segs_tree, List.flatMap_append, List.map_append]
    have e' : a + (g.first - a) = g.first := by omega
    rw [e', tree_tested ht hg]
    simp
  | @pair ps _ _ _ o o' hc h1 h2 h3 ih =>
    have hle := hc.le
    have e : o.val + 2 - a = (o.val - a) + 2 := by omega
    have e' : a + (o.val - a) = o.val := by omega
    rw [e, tested_split, ih, segs_append, segs_pair, List.append_nil, e']
    have : ValidDefinitions.tested test nodes o.val 2 = [] := by
      rw [h2] at h3
      unfold ValidDefinitions.tested
      simp [List.range', h1, h3, ht.parameter, ht.given]
    rw [this, List.append_nil]

/-- The numbers are those of the terms. -/
theorem items_numbers (key : ir.tree.Form → Option Nat) (gs : List Seg) :
    (gs.flatMap (items key)).map (·.2) =
      ((gs.map Seg.key).flatMap (·.2)).filterMap fun x => key x.form := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatMap_cons,
      List.filterMap_append]
    congr 1
    unfold items Seg.key
    rw [List.map_filterMap]
    have : ∀ (ts : List ir.tree.Term) (n : Nat), (ts.zipIdx n).filterMap (fun q =>
        Option.map (fun q : Usize × Nat => q.2)
          ((key q.1.form).map fun k => (g.place q.2, k))) = ts.filterMap fun x => key x.form := by
      intro ts
      induction ts with
      | nil => intro n; rfl
      | cons t ts ih =>
        intro n
        rw [List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons, ih]
        cases key t.form <;> rfl
    exact this g.terms 0

/-- When the numbers count up, each is that of one item. -/
theorem items_at {key : ir.tree.Form → Option Nat} {gs : List Seg} {n : Nat}
    (hn : ((gs.map Seg.key).flatMap (·.2)).filterMap (fun x => key x.form) = List.range n)
    {g : Seg} (hg : g ∈ gs) {i k : Nat} {x : ir.tree.Term} (hx : g.terms[i]? = some x)
    (hk : key x.form = some k) : ((gs.flatMap (items key)).map (·.1))[k]? = some (g.place i) := by
  rw [← items_numbers] at hn
  have hm : (g.place i, k) ∈ gs.flatMap (items key) :=
    List.mem_flatMap.mpr ⟨g, hg, List.mem_filterMap.mpr ⟨(x, i),
      List.mem_zipIdx_iff_getElem?.mpr hx, by simp [hk]⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  have h2 : ((gs.flatMap (items key)).map (·.2))[j]? = some k := by
    rw [List.getElem?_map, hj]
    rfl
  rw [hn] at h2
  have hjk : j = k := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h2
    simpa using h2
  subst hjk
  rw [List.getElem?_map, hj]
  rfl

/-- An item is of a term. -/
theorem items_of {key : ir.tree.Form → Option Nat} {gs : List Seg} {n : Nat}
    (hn : ((gs.map Seg.key).flatMap (·.2)).filterMap (fun x => key x.form) = List.range n)
    {k : Nat} {e : Usize} (h : ((gs.flatMap (items key)).map (·.1))[k]? = some e) :
    ∃ g ∈ gs, ∃ i x, g.terms[i]? = some x ∧ key x.form = some k ∧ e = g.place i := by
  rw [← items_numbers] at hn
  rw [List.getElem?_map] at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have h2 : ((gs.flatMap (items key)).map (·.2))[k]? = some q.2 := by
    rw [List.getElem?_map, hq]
    rfl
  rw [hn] at h2
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h2
  have hk : k = q.2 := by simpa using h2
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hq)
  obtain ⟨⟨x, i⟩, hx, hm⟩ := List.mem_filterMap.mp hm
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hm
  exact ⟨g, hg, i, x, List.mem_zipIdx_iff_getElem?.mp hx, by rw [hj, hk], rfl⟩

def isEach : Term → Bool
  | .Each _ => true
  | _ => false

def isApply : Term → Bool
  | .Apply _ => true
  | _ => false

theorem each_tests : Tests bodyOf isEach where
  put h := by cases h <;> rfl
  binder _ := rfl
  parameter _ := rfl
  given _ := rfl

theorem apply_tests : Tests nameOf isApply where
  put h := by cases h <;> rfl
  binder _ := rfl
  parameter _ := rfl
  given _ := rfl

/-- The body of an operator is one that is known. -/
theorem put_body {found : Usize} {f : ir.tree.Form} {ps : List Usize} {term : Term} {b : Nat}
    (h : Put bodies literal found f ps term) (hb : bodyOf f = some b) : ∃ pl, bodies b = some pl := by
  cases h <;> simp only [bodyOf, Option.some.injEq, reduceCtorEq] at hb
  · subst hb; exact ⟨_, by assumption⟩
  · subst hb; exact ⟨_, by assumption⟩
  · subst hb; exact ⟨_, by assumption⟩

/-- A loop that lists the terms that pass a test. -/
theorem list_partial {terms : Slice Node} {first : Usize} {v : alloc.vec.Vec Usize}
    {test : Term → Bool} (body : alloc.vec.Vec Usize × Usize →
      Result (ControlFlow (alloc.vec.Vec Usize × Usize) (alloc.vec.Vec Usize)))
    (hbody : ∀ q, body q = if q.2 < Slice.len terms then do
        let n ← Slice.index_usize terms q.2
        let b ← ok (test n.term)
        let r ← if b then math.vectors.pushed q.1 q.2 else ok q.1
        let e ← q.2 + 1#usize
        ok (cont (r, e)) else ok (done q.1))
    (hf : first.val ≤ terms.val.length)
    (h : loop body (alloc.vec.Vec.new Usize, first) = ok v) :
    v.val.map (·.val) = tested test terms.val first.val (terms.val.length - first.val) := by
  refine loop_partial (body := body)
    (fun q => first.val ≤ q.2.val ∧ q.2.val ≤ terms.val.length ∧
      q.1.val.map (·.val) = tested test terms.val first.val (q.2.val - first.val))
    (fun z => z.val.map (·.val) = tested test terms.val first.val (terms.val.length - first.val))
    (fun q => terms.val.length - q.2.val) ?_ ?_ _ _ v (Nat.le_refl _)
    ⟨Nat.le_refl _, hf, by simp [tested]⟩ h
  · rintro ⟨x, e⟩ ⟨y, e'⟩ ⟨h1, h2, h3⟩ hb
    simp only at h1 h2 h3
    rw [hbody] at hb
    simp only at hb
    split at hb
    · simp only [bind_iff, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨node, hn, b, rfl, y', hy, i, hi, rfl, rfl⟩ := hb
      have hn := index_partial hn
      have hi := next_partial hi
      have hlt := (List.getElem?_eq_some_iff.mp hn).1
      refine ⟨⟨by simp only; omega, by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      have e1 : i.val - first.val = (e.val - first.val) + 1 := by omega
      have e2 : first.val + (e.val - first.val) = e.val := by omega
      rw [e1, tested_split, e2, ← h3]
      cases ht : test node.term with
      | false =>
        simp only [ht, Bool.false_eq_true, ite_false, Result.ok.injEq] at hy
        subst hy
        simp [tested, List.range', hn, ht]
      | true =>
        simp only [ht, ite_true] at hy
        rw [pushed_eq hy]
        simp [tested, List.range', hn, ht]
    · simp at hb
  · rintro ⟨x, e⟩ z ⟨h1, h2, h3⟩ hb
    simp only at h1 h2 h3
    rw [hbody] at hb
    simp only at hb
    split at hb
    · simp [bind_iff] at hb
    · next hlt =>
      have e' : e.val = terms.val.length := by
        have : ¬ e.val < terms.val.length := by simpa using hlt
        omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← hb, h3, e']

theorem is_each_eq (n : Node) : ir.numbering.is_each n = ok (isEach n.term) := by
  unfold ir.numbering.is_each
  cases n.term <;> rfl

theorem is_apply_eq (n : Node) : ir.numbering.is_apply n = ok (isApply n.term) := by
  unfold ir.numbering.is_apply
  cases n.term <;> rfl

theorem operators_partial {terms : Slice Node} {first : Usize} {v : alloc.vec.Vec Usize}
    (hf : first.val ≤ terms.val.length) (h : ir.numbering.operators_from terms first = ok v) :
    v.val.map (·.val) = tested isEach terms.val first.val (terms.val.length - first.val) :=
  list_partial _ (fun q => by
    simp only [ir.numbering.operators_from_loop.body, is_each_eq]) hf h

theorem applications_partial {terms : Slice Node} {first : Usize} {v : alloc.vec.Vec Usize}
    (hf : first.val ≤ terms.val.length) (h : ir.numbering.applications_from terms first = ok v) :
    v.val.map (·.val) = tested isApply terms.val first.val (terms.val.length - first.val) :=
  list_partial _ (fun q => by
    simp only [ir.numbering.applications_from_loop.body, is_apply_eq]) hf h

/-- Numbers of vectors. -/
theorem usize_map {l m : List Usize} (h : l.map (·.val) = m.map (·.val)) : l = m :=
  List.map_injective_iff.mpr (fun x y hxy => by scalar_tac) h

end Lemma.Proofs.ValidDefinitions
