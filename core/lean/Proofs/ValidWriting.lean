import Proofs.ValidNumbers
import Proofs.TreesAccepted

/-! Part 1a of `TreesValid`: the terms of one tree, written down. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

/-- The bodies that are known, and where literal arguments are. -/
def knownBody (known : ir.numbering.Known) (b : Nat) : Option ir.numbering.Placed :=
  known.bodies.val[b]?

def knownLiteral (known : ir.numbering.Known) (f k : Nat) : Option Usize :=
  known.literals.val[f]?.bind fun ls => ls.val[k]?

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidWriting

open Specification Arranging ir.program TreesAccepted Valid

theorem arguments_known {literal literal' : Nat → Option Usize}
    (hl : ∀ k e, literal k = some e → literal' k = some e) :
    ∀ {xs ps ys}, PutArguments literal xs ps ys → PutArguments literal' xs ps ys
  | _, _, _, .nil => .nil
  | _, _, _, .part h1 h2 => .part h1 (arguments_known hl h2)
  | _, _, _, .literal h1 h2 h3 => .literal h1 (hl _ _ h2) (arguments_known hl h3)

theorem put_known {bodies bodies' : Nat → Option ir.numbering.Placed}
    {literal literal' : Nat → Nat → Option Usize} {found : Usize} {f : ir.tree.Form}
    {ps : List Usize} {term : Term}
    (hb : ∀ b pl, bodies b = some pl → bodies' b = some pl)
    (hl : ∀ f k e, literal f k = some e → literal' f k = some e)
    (h : Put bodies literal found f ps term) : Put bodies' literal' found f ps term := by
  cases h with
  | each h1 h2 => exact .each (hb _ _ h1) h2
  | sum h1 h2 => exact .sum h1 (hb _ _ h2)
  | sumOwned h1 h2 => exact .sumOwned h1 (hb _ _ h2)
  | apply h1 h2 h3 h4 h5 => exact .apply h1 h2 (arguments_known (hl _) h3) h4 h5
  | project h1 => exact .project h1
  | quantity h1 => exact .quantity h1
  | owned h1 => exact .owned h1
  | fresh h1 => exact .fresh h1
  | freshOwned h1 => exact .freshOwned h1
  | _ => constructor

end Lemma.Proofs.ValidWriting

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program TreesAccepted

/-- Terms that are written stay where they are. -/
theorem TreeAt.later {nodes more : List Node} {scope : Usize}
    {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {ts : List ir.tree.Term} {first last : Nat} {place found : Nat → Usize}
    (h : TreeAt nodes scope bodies literal ts first last place found) (hp : nodes <+: more) :
    TreeAt more scope bodies literal ts first last place found := by
  refine ⟨fun i x hi => ?_, fun i x b hi hb => ?_, h.order, h.foundAfter, h.within, h.foundWithin,
    h.all, h.nonempty⟩
  · obtain ⟨term, h1, h2⟩ := h.node i x hi
    exact ⟨term, at_prefix hp h1, h2⟩
  · obtain ⟨pl, h1, h2, h3⟩ := h.elements i x b hi hb
    exact ⟨pl, h1, at_prefix hp h2, h3⟩

/-- More bodies and more literal arguments change nothing: a form has those that it has. -/
theorem TreeAt.known {nodes : List Node} {scope : Usize}
    {bodies bodies' : Nat → Option ir.numbering.Placed} {literal literal' : Nat → Nat → Option Usize}
    {ts : List ir.tree.Term} {first last : Nat} {place found : Nat → Usize}
    (h : TreeAt nodes scope bodies literal ts first last place found)
    (hb : ∀ b pl, bodies b = some pl → bodies' b = some pl)
    (hl : ∀ f k e, literal f k = some e → literal' f k = some e) :
    TreeAt nodes scope bodies' literal' ts first last place found := by
  refine ⟨fun i x hi => ?_, fun i x b hi hf => ?_, h.order, h.foundAfter, h.within, h.foundWithin,
    h.all, h.nonempty⟩
  · obtain ⟨term, h1, h2⟩ := h.node i x hi
    exact ⟨term, h1, ValidWriting.put_known hb hl h2⟩
  · obtain ⟨pl, h1, h2, h3⟩ := h.elements i x b hi hf
    exact ⟨pl, hb _ _ h1, h2, h3⟩

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidWriting

open Specification Arranging ir.program TreesAccepted Valid

/-! ## Functions that answer -/

theorem from_spec {α : Type} {x : Result α} {P : α → Prop} {a : α} (h : spec x P) (e : x = ok a) :
    P a := by
  obtain ⟨b, hb, hp⟩ := spec_imp_exists h
  rw [e] at hb
  obtain rfl := ok_inj hb
  exact hp

theorem sub_partial {a b c : Usize} (h : a - b = ok c) : c.val + b.val = a.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this
  exact this.2.1.symm

theorem twice_partial {a c : Usize} (h : 2#usize * a = ok c) : c.val = 2 * a.val := by
  have := UScalar.mul_equiv 2#usize a
  change UScalar.mul 2#usize a = ok c at h
  rw [h] at this
  simpa using this.2.1

theorem index_vec_partial {α : Type} {v : alloc.vec.Vec α} {i : Usize} {a : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok a) :
    v.val[i.val]? = some a := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · simp_all

/-! ## Places -/

theorem top_cons {l : List Usize} {low top : Nat} {a : Usize} (hl : low < top)
    (ha : l[low]? = some a) : (l.take top).drop low = a :: (l.take top).drop (low + 1) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega)]
  simp

theorem top_none {l : List Usize} {low top : Nat} (h : top ≤ low) : (l.take top).drop low = [] :=
  List.drop_of_length_le (by rw [List.length_take]; omega)

theorem top_split {l : List Usize} {low mid top : Nat} (h1 : low ≤ mid) (h2 : mid ≤ top)
    (h3 : top ≤ l.length) :
    (l.take top).drop low = (l.take mid).drop low ++ (l.take top).drop mid := by
  have e : l.take mid = (l.take top).take mid := by rw [List.take_take, Nat.min_eq_left h2]
  rw [e, ← List.drop_append_of_le_length (by rw [List.length_take, List.length_take]; omega),
    List.take_append_drop]

theorem top_one {l : List Usize} {low top : Nat} {a : Usize} (hl : low + 1 = top)
    (ha : l[low]? = some a) : (l.take top).drop low = [a] := by
  rw [top_cons (by omega) ha, top_none (by omega)]

theorem top_branches {l : List Usize} : ∀ (bs : List Branch) (low top : Nat),
    low + 2 * bs.length = top →
    (∀ (i : Nat) b, bs[i]? = some b → l[low + 2 * i]? = some b.condition ∧
      l[low + 2 * i + 1]? = some b.body) →
    (l.take top).drop low = bs.flatMap fun b => [b.condition, b.body]
  | [], low, top, ht, _ => by simp at ht; rw [top_none (by omega)]; rfl
  | b :: bs, low, top, ht, h => by
    simp only [List.length_cons] at ht
    obtain ⟨h1, h2⟩ := h 0 b rfl
    simp only [Nat.mul_zero, Nat.add_zero] at h1 h2
    rw [top_cons (by omega) h1, top_cons (by omega) h2,
      top_branches bs (low + 1 + 1) top (by omega) fun i c hc => by
        obtain ⟨h3, h4⟩ := h (i + 1) c hc
        have e : low + 2 * (i + 1) = low + 1 + 1 + 2 * i := by omega
        rw [e] at h3 h4
        exact ⟨h3, h4⟩]
    simp

theorem top_arguments {l : List Usize} {literal : Nat → Option Usize} :
    ∀ (xs : List ir.tree.Argument) (ys : List Argument) (low : Nat), ys.length = xs.length →
    (∀ (i : Nat) c x, ys[i]? = some c → xs[i]? = some x →
      c.parameter = x.parameter ∧ c.literal = x.literal.isSome) →
    (∀ (i : Nat) c x, ys[i]? = some c → xs[i]? = some x → x.literal = none →
      l[low + (xs.take i).countP (·.literal.isNone)]? = some c.term) →
    (∀ (i : Nat) c x k, ys[i]? = some c → xs[i]? = some x → x.literal = some k →
      literal k.val = some c.term) →
    PutArguments literal xs ((l.take (low + xs.countP (·.literal.isNone))).drop low) ys
  | [], [], low, _, _, _, _ => by
    rw [top_none (by simp)]
    exact .nil
  | [], _ :: _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | x :: xs, ⟨parameter, term, lit⟩ :: ys, low, hl, hp, ha, hk => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨h1, h2⟩ := hp 0 _ x rfl rfl
    simp only at h1 h2
    subst h1 h2
    cases hx : x.literal with
    | none =>
      have h3 := ha 0 _ x rfl rfl hx
      simp only [List.take_zero, List.countP_nil, Nat.add_zero] at h3
      have e : (x :: xs).countP (·.literal.isNone) = xs.countP (·.literal.isNone) + 1 := by
        rw [List.countP_cons]; simp [hx]
      rw [e, top_cons (by omega) h3]
      refine .part hx ?_
      have e2 : low + (xs.countP (·.literal.isNone) + 1) =
        low + 1 + xs.countP (·.literal.isNone) := by omega
      rw [e2]
      refine top_arguments xs ys (low + 1) hl (fun i => hp (i + 1)) (fun i c y hc hy hn => ?_)
        (fun i => hk (i + 1))
      have h4 := ha (i + 1) c y hc hy hn
      rw [List.take_succ_cons, List.countP_cons] at h4
      simp only [hx, Option.isNone_none, ite_true] at h4
      have e3 : low + 1 + (xs.take i).countP (·.literal.isNone) =
        low + ((xs.take i).countP (·.literal.isNone) + 1) := by omega
      rw [e3]
      exact h4
    | some k =>
      have e : (x :: xs).countP (·.literal.isNone) = xs.countP (·.literal.isNone) := by
        rw [List.countP_cons]; simp [hx]
      rw [e]
      refine .literal hx (hk 0 _ x k rfl rfl hx) ?_
      refine top_arguments xs ys low hl (fun i => hp (i + 1)) (fun i c y hc hy hn => ?_)
        (fun i => hk (i + 1))
      have h4 := ha (i + 1) c y hc hy hn
      rw [List.take_succ_cons, List.countP_cons] at h4
      simpa [hx] using h4

/-! ## Stacks -/

theorem stack_snoc (ts : List ir.tree.Term) (x : ir.tree.Term) : stackOf (ts ++ [x]) =
    (stackOf ts).take ((stackOf ts).length - partCount x.form) ++ [ts.length] := by
  unfold stackOf
  rw [List.zipIdx_append, List.foldl_append]
  simp

theorem stack_before (ts : List ir.tree.Term) : ∀ j ∈ stackOf ts, j < ts.length := by
  induction ts using List.reverseRecOn with
  | nil => intro j h; simp [stackOf] at h
  | append_singleton ts x ih =>
    intro j h
    rw [stack_snoc, List.mem_append, List.mem_singleton] at h
    rw [List.length_append, List.length_singleton]
    rcases h with h | h
    · have := ih j (List.mem_of_mem_take h)
      omega
    · omega

theorem parts_of_before {ts : List ir.tree.Term} {i j : Nat} (h : j ∈ partsOf ts i) : j < i := by
  unfold partsOf at h
  split at h
  · have := stack_before _ j (List.mem_of_mem_drop h)
    rw [List.length_take] at this
    omega
  · simp at h

theorem parts_first {ts : List ir.tree.Term} {x : ir.tree.Term} {i : Nat} (h : i < ts.length) :
    partsOf (ts ++ [x]) i = partsOf ts i := by
  unfold partsOf
  rw [List.getElem?_append_left h, List.take_append_of_le_length (by omega)]

theorem parts_snoc (ts : List ir.tree.Term) (x : ir.tree.Term) : partsOf (ts ++ [x]) ts.length =
    (stackOf ts).drop ((stackOf ts).length - partCount x.form) := by
  unfold partsOf
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- The elements of the `find` operators of terms. -/
def founds (ts : List ir.tree.Term) : List Nat := ts.filterMap fun x => findBody x.form

/-! ## What is pending -/

/-- What is pending after terms, with all that is written of them. -/
structure After (start : List Node) (scope : Usize) (bodies : Nat → Option ir.numbering.Placed)
    (literal : Nat → Nat → Option Usize) (ts : List ir.tree.Term) (place found : Nat → Usize)
    (w : ir.numbering.Pending) : Prop where
  before : start <+: w.terms.val
  inScope : w.scope = scope
  height : w.height.val ≤ w.places.val.length
  length : w.places.val.length ≤ ts.length
  stack : w.places.val.take w.height.val = (stackOf ts).map place
  node : ∀ (i : Nat) x, ts[i]? = some x → ∃ term,
    w.terms.val[(place i).val]? = some ⟨scope, x.ty, term⟩ ∧
    Put bodies literal (found i) x.form ((partsOf ts i).map place) term
  elements : ∀ (i : Nat) x b, ts[i]? = some x → findBody x.form = some b → ∃ pl, bodies b = some pl ∧
    w.terms.val[(found i).val]? = some ⟨pl.scope, x.ty, .Binder pl.element⟩ ∧
    (found i).val + 1 = (place i).val
  order : ∀ i j, i < j → j < ts.length → (place i).val < (place j).val
  foundAfter : ∀ (i : Nat) x b, ts[i]? = some x → findBody x.form = some b → ∀ j, j < i →
    (place j).val < (found i).val
  within : ∀ i, i < ts.length → start.length ≤ (place i).val ∧ (place i).val < w.terms.val.length
  foundWithin : ∀ (i : Nat) x b, ts[i]? = some x → findBody x.form = some b →
    start.length ≤ (found i).val
  all : ∀ e, start.length ≤ e → e < w.terms.val.length → (∃ i, i < ts.length ∧ e = (place i).val) ∨
    ∃ i x b, ts[i]? = some x ∧ findBody x.form = some b ∧ e = (found i).val
  count : w.terms.val.length = start.length + ts.length + (founds ts).length

/-- The term of the element of a `find`, where it is written. -/
inductive Element (bodies : Nat → Option ir.numbering.Placed) (ty : Ty) (form : ir.tree.Form)
    (found : Usize) (terms : List Node) : List Node → Prop
  | none : findBody form = none → Element bodies ty form found terms []
  | some {b pl} : findBody form = some b → bodies b = some pl → found.val = terms.length →
      Element bodies ty form found terms [⟨pl.scope, ty, .Binder pl.element⟩]

theorem push_partial {terms : alloc.vec.Vec Node} {scope : Usize} {ty : Ty} {term : Term}
    {w : ir.numbering.Written} (h : ir.numbering.push terms scope ty term = ok w)
    (hs : Small w.terms) : w.terms.val = terms.val ++ [⟨scope, ty, term⟩] ∧
      w.place.val = terms.val.length := by
  unfold ir.numbering.push at h
  simp only [ty_clone, bind_iff, bind_ok, Result.ok.injEq] at h
  obtain ⟨v, hv, rfl⟩ := h
  exact ⟨(added_partial hv).2 hs, by simp⟩

section

variable {start : List Node} {scope : Usize} {bodies : Nat → Option ir.numbering.Placed}
  {literal : Nat → Nat → Option Usize} {ts : List ir.tree.Term} {place found : Nat → Usize}
  {w w' : ir.numbering.Pending} {ty : Ty} {form : ir.tree.Form} {height fo : Usize} {term : Term}

theorem After.snoc {v : ir.numbering.Pending} {extra : List Node}
    (h : After start scope bodies literal ts place found w) (hmax : ts.length < Usize.max)
    (hput : ir.numbering.put_term v height ty term = ok (some w')) (hs : Small w'.terms)
    (ht : v.terms.val = w.terms.val ++ extra) (hv : v.places = w.places) (hsc : v.scope = w.scope)
    (he : Element bodies ty form fo w.terms.val extra)
    (hh : height.val + partCount form = w.height.val)
    (hp : Put bodies literal fo form ((w.places.val.take w.height.val).drop height.val) term) :
    ∃ place' found', After start scope bodies literal (ts ++ [⟨ty, form⟩]) place' found' w' := by
  have hh1 := h.height
  have hl1 := h.length
  unfold ir.numbering.put_term at hput
  simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hput
  obtain ⟨n, hn, ps, hps, top, htop, rfl⟩ := hput
  obtain ⟨hn1, hn2⟩ := push_partial hn hs
  rw [hv] at hps
  obtain ⟨htake, hle, hlen⟩ := from_spec (put_spec w.places height n.place (by omega) (by omega)) hps
  have htop := next_partial htop
  rw [hsc, h.inScope] at hn1
  rw [ht] at hn1 hn2
  simp only [List.length_append] at hn2
  have hpre : w.terms.val <+: n.terms.val := by
    rw [hn1, List.append_assoc]; exact List.prefix_append _ _
  have hcount := h.count
  have hlast : n.terms.val.length = w.terms.val.length + extra.length + 1 := by
    rw [hn1]; simp only [List.length_append, List.length_singleton]
  have hstack : (stackOf ts).length = w.height.val := by
    have := congrArg List.length h.stack
    simp only [List.length_take, List.length_map] at this
    omega
  have hlow : (stackOf ts).length - partCount form = height.val := by omega
  let place' : Nat → Usize := fun i => if i = ts.length then n.place else place i
  let found' : Nat → Usize := fun i => if i = ts.length then fo else found i
  have ep : ∀ i, i < ts.length → place' i = place i := fun i hi => ite_eq_right (by omega)
  have ef : ∀ i, i < ts.length → found' i = found i := fun i hi => ite_eq_right (by omega)
  have ep1 : place' ts.length = n.place := ite_eq_left rfl
  have ef1 : found' ts.length = fo := ite_eq_left rfl
  have hmap : ∀ l : List Nat, (∀ j ∈ l, j < ts.length) → l.map place' = l.map place :=
    fun l hl => List.map_congr_left fun j hj => ep j (hl j hj)
  have hextra : ∀ b, findBody form = some b → ∃ pl, bodies b = some pl ∧
      extra = [⟨pl.scope, ty, .Binder pl.element⟩] ∧ fo.val = w.terms.val.length := by
    intro b hb
    cases he with
    | none hn => rw [hn] at hb; cases hb
    | some hb' hpl hfo =>
      rw [hb'] at hb
      obtain rfl := Option.some.inj hb
      exact ⟨_, hpl, rfl, hfo⟩
  refine ⟨place', found', h.before.trans hpre, hsc.trans h.inScope, by simp only; omega,
    by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only
    rw [htop, htake, stack_snoc, List.map_append, List.map_singleton, ep1,
      hmap _ fun j hj => stack_before ts j (List.mem_of_mem_take hj), hlow, List.map_take, ← h.stack,
      List.take_take, Nat.min_eq_left (by omega)]
  · intro i x hi
    rcases snoc_cases rfl hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · obtain ⟨term', h1, h2⟩ := h.node i x hi
      refine ⟨term', by rw [ep i hlt]; exact at_prefix hpre h1, ?_⟩
      rw [ef i hlt, parts_first hlt, hmap _ fun j hj => by
        have := parts_of_before hj
        omega]
      exact h2
    · refine ⟨term, ?_, ?_⟩
      · rw [ep1, hn2, hn1, List.getElem?_append_right (by simp)]
        simp
      · rw [ef1, parts_snoc, hmap _ fun j hj => stack_before ts j (List.mem_of_mem_drop hj), hlow,
          List.map_drop, ← h.stack]
        exact hp
  · intro i x b hi hb
    rcases snoc_cases rfl hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · obtain ⟨pl, h1, h2, h3⟩ := h.elements i x b hi hb
      rw [ep i hlt, ef i hlt]
      exact ⟨pl, h1, at_prefix hpre h2, h3⟩
    · obtain ⟨pl, h1, rfl, h3⟩ := hextra b hb
      rw [ep1, ef1]
      refine ⟨pl, h1, ?_, by rw [hn2, h3]; rfl⟩
      rw [hn1, h3, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
  · intro i j hij hj
    simp only [List.length_append, List.length_singleton] at hj
    rw [ep i (by omega)]
    rcases Nat.lt_or_ge j ts.length with hlt | hge
    · rw [ep j hlt]
      exact h.order i j hij hlt
    · obtain rfl : j = ts.length := by omega
      have := (h.within i hij).2
      rw [ep1]
      omega
  · intro i x b hi hb j hj
    rcases snoc_cases rfl hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · rw [ep j (by omega), ef i hlt]
      exact h.foundAfter i x b hi hb j hj
    · obtain ⟨pl, -, -, h3⟩ := hextra b hb
      rw [ep j hj, ef1, h3]
      exact (h.within j hj).2
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi ⊢
    rcases Nat.lt_or_ge i ts.length with hlt | hge
    · have := h.within i hlt
      rw [ep i hlt]
      omega
    · obtain rfl : i = ts.length := by omega
      rw [ep1]
      omega
  · intro i x b hi hb
    rcases snoc_cases rfl hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · rw [ef i hlt]
      exact h.foundWithin i x b hi hb
    · obtain ⟨pl, -, -, h3⟩ := hextra b hb
      rw [ef1, h3]
      omega
  · intro e h1 h2
    simp only at h2
    rcases Nat.lt_or_ge e w.terms.val.length with hlt | hge
    · rcases h.all e h1 hlt with ⟨i, hi, rfl⟩ | ⟨i, x, b, hi, hb, rfl⟩
      · exact .inl ⟨i, by simp; omega, by rw [ep i hi]⟩
      · have hi' := (List.getElem?_eq_some_iff.mp hi).1
        exact .inr ⟨i, x, b, by rw [List.getElem?_append_left hi']; exact hi, hb, by rw [ef i hi']⟩
    · cases he with
      | none hno =>
        simp only [List.length_nil] at hlast hn2
        exact .inl ⟨ts.length, by simp, by rw [ep1]; omega⟩
      | @some b pl hb hpl hfo =>
        simp only [List.length_singleton] at hlast hn2
        rcases Nat.lt_or_ge w.terms.val.length e with h3 | h3
        · exact .inl ⟨ts.length, by simp, by rw [ep1]; omega⟩
        · exact .inr ⟨ts.length, ⟨ty, form⟩, b, by simp, hb, by rw [ef1]; omega⟩
  · have : (founds (ts ++ [⟨ty, form⟩])).length = (founds ts).length + extra.length := by
      unfold founds
      rw [List.filterMap_append, List.length_append]
      cases he with
      | none hno => simp [hno]
      | some hb hpl hfo => simp [hb]
    rw [this]
    simp only [List.length_append, List.length_singleton]
    omega

/-- A term that is not a `find`. -/
theorem After.plain (h : After start scope bodies literal ts place found w)
    (hmax : ts.length < Usize.max)
    (hput : ir.numbering.put_term w height ty term = ok (some w')) (hs : Small w'.terms)
    (hf : findBody form = none) (hh : height.val + partCount form = w.height.val)
    (hp : Put bodies literal 0#usize form ((w.places.val.take w.height.val).drop height.val) term) :
    ∃ place' found', After start scope bodies literal (ts ++ [⟨ty, form⟩]) place' found' w' :=
  h.snoc hmax hput hs (by simp) rfl rfl (.none hf) hh hp

/-- A term without parts. -/
theorem After.leaf (h : After start scope bodies literal ts place found w)
    (hmax : ts.length < Usize.max)
    (hput : ir.numbering.put_term w w.height ty term = ok (some w')) (hs : Small w'.terms)
    (hf : findBody form = none) (hh : partCount form = 0)
    (hp : Put bodies literal 0#usize form [] term) :
    ∃ place' found', After start scope bodies literal (ts ++ [⟨ty, form⟩]) place' found' w' :=
  h.plain hmax hput hs hf (by omega) (by rw [top_none (Nat.le_refl _)]; exact hp)

/-- The places from a height. -/
theorem After.operands (h : After start scope bodies literal ts place found w) {low : Usize}
    {es : alloc.vec.Vec Usize} (hl : low.val ≤ w.height.val)
    (he : ir.numbering.between (alloc.vec.Vec.deref w.places) low w.height = ok es) :
    es.val = (w.places.val.take w.height.val).drop low.val := by
  have := from_spec (between_spec (alloc.vec.Vec.deref w.places) low w.height hl
    (by rw [deref_val]; exact h.height)) he
  rwa [deref_val] at this

end

theorem found_partial {terms : alloc.vec.Vec Node} {operator : ir.tree.ListOperator} {ty : Ty}
    {b : Usize} {body : ir.numbering.Placed} {bodies : Nat → Option ir.numbering.Placed}
    {w : ir.numbering.Written} (hb : bodies b.val = some body)
    (h : ir.numbering.write_found terms operator ty body = ok w) (hs : Small w.terms) :
    ∃ extra, w.terms.val = terms.val ++ extra ∧
      Element bodies ty (.Each operator b) w.place terms.val extra := by
  unfold ir.numbering.write_found at h
  cases operator with
  | Find =>
    obtain ⟨h1, h2⟩ := push_partial h hs
    exact ⟨_, h1, .some rfl hb h2⟩
  | _ =>
    obtain rfl := ok_inj h
    exact ⟨[], by simp, .none rfl⟩

theorem plain_partial {operator : ir.tree.ListOperator} {found : Usize} {lo : ListOperator}
    (h : ir.numbering.plain operator found = ok lo) : PutOperator found operator lo := by
  unfold ir.numbering.plain at h
  cases operator <;> obtain rfl := ok_inj h <;> constructor

theorem providers_listed {gs : List Usize} {l : List Usize} {low : Nat} {ps : List Provider}
    (hl : ps.length = gs.length)
    (h : ∀ (i : Nat) b, ps[i]? = some b → gs[i]? = some b.implicit ∧ l[low + i]? = some b.term) :
    ps.map (·.implicit) = gs ∧
      ps.map (·.term) = (l.take (low + gs.length)).drop low := by
  refine ⟨List.ext_getElem? fun i => ?_, List.ext_getElem? fun i => ?_⟩
  · rw [List.getElem?_map]
    cases hp : ps[i]? with
    | some b => rw [(h i b hp).1]; rfl
    | none =>
      have := List.getElem?_eq_none_iff.mp hp
      rw [List.getElem?_eq_none_iff.mpr (by omega)]
      rfl
  · rw [List.getElem?_map, List.getElem?_drop]
    cases hp : ps[i]? with
    | some b =>
      have := (List.getElem?_eq_some_iff.mp hp).1
      rw [List.getElem?_take_of_lt (by omega), (h i b hp).2]
      rfl
    | none =>
      have := List.getElem?_eq_none_iff.mp hp
      rw [List.getElem?_eq_none_iff.mpr (by rw [List.length_take]; omega)]
      rfl

theorem put_next_after {start : List Node} {scope : Usize} {known : ir.numbering.Known}
    {ts : List ir.tree.Term} {place found : Nat → Usize} {w w' : ir.numbering.Pending}
    {t : ir.tree.Term}
    (h : After start scope (knownBody known) (knownLiteral known) ts place found w)
    (hmax : ts.length < Usize.max) (hn : ir.numbering.put_next w known t = ok (some w'))
    (hs : Small w'.terms) : ∃ place' found',
      After start scope (knownBody known) (knownLiteral known) (ts ++ [t]) place' found' w' := by
  have hheight := h.height
  obtain ⟨ty, form⟩ := t
  unfold ir.numbering.put_next at hn
  cases form with
  | Boolean b => exact h.leaf hmax hn hs rfl rfl .boolean
  | Number q =>
    simp only [rational_clone_eq, bind_ok] at hn
    exact h.leaf hmax hn hs rfl rfl .number
  | Ratio q =>
    simp only [rational_clone_eq, bind_ok] at hn
    exact h.leaf hmax hn hs rfl rfl .ratio
  | Read l => exact h.leaf hmax hn hs rfl rfl .read
  | Binder k => exact h.leaf hmax hn hs rfl rfl .binder
  | Veto k m => exact h.leaf hmax hn hs rfl rfl .veto
  | Own => exact h.leaf hmax hn hs rfl rfl .own
  | Implicit g => exact h.leaf hmax hn hs rfl rfl .implicit
  | Text s =>
    simp only [points_clone, bind_ok] at hn
    exact h.leaf hmax hn hs rfl rfl .text
  | Date d => exact h.leaf hmax hn hs rfl rfl .date
  | Time d => exact h.leaf hmax hn hs rfl rfl .time
  | Instant => exact h.leaf hmax hn hs rfl rfl .instant
  | Primitive op n =>
    simp only [ir.numbering.put_primitive] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, es, hes, hn⟩ := hn
      have hlow := sub_partial hlow
      refine h.plain hmax hn hs rfl hlow ?_
      rw [← h.operands (by omega) hes]
      exact .primitive
    · simp at hn
  | Junction b n =>
    simp only [ir.numbering.put_junction] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, es, hes, hn⟩ := hn
      have hlow := sub_partial hlow
      refine h.plain hmax hn hs rfl hlow ?_
      rw [← h.operands (by omega) hes]
      exact .junction
    · simp at hn
  | List n =>
    simp only [ir.numbering.put_list] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, es, hes, hn⟩ := hn
      have hlow := sub_partial hlow
      refine h.plain hmax hn hs rfl hlow ?_
      rw [← h.operands (by omega) hes]
      exact .list
    · simp at hn
  | Keep op n j =>
    simp only [ir.numbering.put_keep] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, es, hes, hn⟩ := hn
      have hlow := sub_partial hlow
      refine h.plain hmax hn hs rfl hlow ?_
      rw [← h.operands (by omega) hes]
      exact .keep
    · simp at hn
  | Choose n =>
    simp only [ir.numbering.put_choose] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨i, hi, i1, hi1, hn⟩ := hn
      split at hn
      · simp only [bind_iff] at hn
        obtain ⟨i2, hi2, low, hlow, d, hd, i3, hi3, bs, hbs, hn⟩ := hn
        have hi := sub_partial hi
        have hi2 := twice_partial hi2
        have hlow := sub_partial hlow
        have hd := index_vec_partial hd
        have hi3 := next_partial hi3
        have hone : (1#usize : Usize).val = 1 := rfl
        have hh : low.val + (1 + 2 * n.val) = w.height.val := by omega
        obtain ⟨hlen, hb⟩ := from_spec (branches_spec (alloc.vec.Vec.deref w.places) i3 n
          (by rw [deref_val]; omega)) hbs
        rw [deref_val] at hb
        refine h.plain hmax hn hs rfl hh ?_
        rw [top_cons (by omega) hd, ← hi3, top_branches bs.val i3.val w.height.val (by omega) hb]
        exact .choose
      · simp at hn
    · simp at hn
  | Probe =>
    simp only [ir.numbering.put_probe] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, a, ha, hn⟩ := hn
      have hlow := sub_partial hlow
      refine h.plain hmax hn hs rfl hlow ?_
      rw [top_one hlow (index_vec_partial ha)]
      exact .probe
    · simp at hn
  | End last =>
    simp only [ir.numbering.put_end] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, a, ha, hn⟩ := hn
      have hlow := sub_partial hlow
      refine h.plain hmax hn hs rfl hlow ?_
      rw [top_one hlow (index_vec_partial ha)]
      exact .end'
    · simp at hn
  | Magnitude F u =>
    simp only [ir.numbering.put_magnitude] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, a, ha, hn⟩ := hn
      have hlow := sub_partial hlow
      refine h.plain hmax hn hs rfl hlow ?_
      rw [top_one hlow (index_vec_partial ha)]
      exact .magnitude
    · simp at hn
  | Project label ds =>
    simp only [ir.numbering.put_project] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, a, ha, ds', hds, hn⟩ := hn
      have hlow := sub_partial hlow
      have hds := from_spec (between_spec (alloc.vec.Vec.deref ds) 0#usize
        (Slice.len (alloc.vec.Vec.deref ds)) (by simp) (by simp)) hds
      refine h.plain hmax hn hs rfl hlow ?_
      rw [top_one hlow (index_vec_partial ha)]
      exact .project (by simpa using hds)
    · simp at hn
  | Quantity q =>
    simp only [ir.numbering.put_quantity] at hn
    cases hown : q.owned with
    | true =>
      simp only [hown, reduceIte] at hn
      split at hn
      · simp only [bind_iff, quantity_eq, Result.ok.injEq] at hn
        obtain ⟨low, hlow, a, ha, _, rfl, hn⟩ := hn
        have hlow := sub_partial hlow
        refine h.plain hmax hn hs rfl (by simp only [partCount, hown, ite_true]; exact hlow) ?_
        rw [top_one hlow (index_vec_partial ha)]
        exact .owned hown
      · simp at hn
    | false =>
      simp only [hown, Bool.false_eq_true, reduceIte, quantity_eq, bind_ok] at hn
      exact h.leaf hmax hn hs rfl (by simp [partCount, hown]) (.quantity hown)
  | Fresh f =>
    simp only [ir.numbering.put_fresh, ir.numbering.put_made] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨low, hlow, es, hes, hn⟩ := hn
      have hlow := sub_partial hlow
      have hes := h.operands (by omega) hes
      cases hown : f.owned with
      | true =>
        simp only [hown, reduceIte] at hn
        split at hn
        · simp only [bind_iff] at hn
          obtain ⟨low', hlow', a, ha, hn⟩ := hn
          have hlow' : low'.val + 1 = low.val := sub_partial hlow'
          refine h.plain hmax hn hs rfl (by simp only [partCount, hown, ite_true]; omega) ?_
          rw [top_cons (by omega) (index_vec_partial ha), hlow', ← hes]
          exact .freshOwned hown
        · simp at hn
      | false =>
        simp only [hown, Bool.false_eq_true, reduceIte] at hn
        refine h.plain hmax hn hs rfl (by simp [partCount, hown]; exact hlow) ?_
        rw [← hes]
        exact .fresh hown
    · simp at hn
  | Sum s =>
    simp only [ir.numbering.put_sum, ir.numbering.put_placed_sum, ir.numbering.put_total] at hn
    split at hn
    · simp only [bind_iff] at hn
      obtain ⟨pl, hpl, hn⟩ := hn
      have hpl : knownBody known s.body.val = some pl := index_partial hpl
      cases hown : s.owned with
      | true =>
        simp only [hown, reduceIte] at hn
        split at hn
        · simp only [bind_iff] at hn
          obtain ⟨low, hlow, i, hi, o, ho, a, ha, hn⟩ := hn
          have hlow : low.val + 2 = w.height.val := sub_partial hlow
          have hi := next_partial hi
          have ho := index_vec_partial ho
          rw [hi] at ho
          refine h.plain hmax hn hs rfl (by simp only [partCount, hown, ite_true]; exact hlow) ?_
          rw [top_cons (by omega) (index_vec_partial ha), top_one (by omega) ho]
          exact .sumOwned hown hpl
        · simp at hn
      | false =>
        simp only [hown, Bool.false_eq_true, reduceIte] at hn
        split at hn
        · simp only [bind_iff] at hn
          obtain ⟨low, hlow, a, ha, hn⟩ := hn
          have hlow : low.val + 1 = w.height.val := sub_partial hlow
          refine h.plain hmax hn hs rfl (by simp [partCount, hown]; exact hlow) ?_
          rw [top_one hlow (index_vec_partial ha)]
          exact .sum hown hpl
        · simp at hn
    · simp at hn
  | Each op b =>
    simp only [ir.numbering.put_each, ir.numbering.put_operator] at hn
    split at hn
    · split at hn
      · simp only [bind_iff] at hn
        obtain ⟨pl, hpl, low, hlow, a, ha, fo, hfo, lo, hlo, hn⟩ := hn
        have hpl : knownBody known b.val = some pl := index_partial hpl
        have hlow : low.val + 1 = w.height.val := sub_partial hlow
        have hsf : Small fo.terms := small_before (put_term_adds hn).1 hs
        obtain ⟨extra, h1, h2⟩ := found_partial hpl hfo hsf
        refine h.snoc hmax hn hs h1 rfl rfl h2 hlow ?_
        rw [top_one hlow (index_vec_partial ha)]
        exact .each hpl (plain_partial hlo)
      · simp at hn
    · simp at hn
  | Apply a =>
    simp only [ir.numbering.put_apply, bind_iff] at hn
    obtain ⟨o, ho, hn⟩ := hn
    have ho := from_spec (apply_height_spec w.height a) ho
    cases o with
    | none => simp at hn
    | some low =>
      simp only [bind_iff] at hn ho
      obtain ⟨bound, hbound, hn⟩ := hn
      have hh : low.val + (a.arguments.val.countP (·.literal.isNone) + a.implicits.val.length) =
        w.height.val := ho
      have hbound := from_spec (arguments_spec (alloc.vec.Vec.deref w.places) low known.literals a
        (by rw [deref_val]; omega)) hbound
      rw [deref_val] at hbound
      unfold ir.numbering.put_bound at hn
      cases bound with
      | none => simp at hn
      | some bound =>
        have hbound : BoundTo _ _ _ _ _ _ bound := hbound
        have hnext := hbound.next
        simp only [List.take_length] at hnext
        simp only [bind_iff] at hn
        obtain ⟨gs, hgs, hn⟩ := hn
        obtain ⟨hg1, hg2⟩ := from_spec (providers_spec (alloc.vec.Vec.deref w.places) bound.next
          (alloc.vec.Vec.deref a.implicits) (by rw [deref_val, deref_val]; omega)) hgs
        rw [deref_val] at hg1
        rw [deref_val, deref_val] at hg2
        obtain ⟨hp1, hp2⟩ := providers_listed hg1 hg2
        have harguments := top_arguments (l := w.places.val)
          (literal := knownLiteral known a.definition.val) a.arguments.val bound.arguments.val low.val
          hbound.length hbound.part hbound.place fun i c x k hc hx hk => by
            obtain ⟨ps, h1, h2⟩ := hbound.literal i c x k hc hx hk
            unfold knownLiteral
            rw [h1]
            exact h2
        refine h.plain hmax hn hs rfl ho ?_
        have e : (w.places.val.take w.height.val).drop low.val =
            (w.places.val.take (low.val + a.arguments.val.countP (·.literal.isNone))).drop low.val ++
              (w.places.val.take (bound.next.val + a.implicits.val.length)).drop bound.next.val := by
          have e1 : w.height.val = bound.next.val + a.implicits.val.length := by omega
          rw [← e1, ← hnext]
          exact top_split (by omega) (by omega) h.height
        rw [e]
        exact .apply rfl rfl harguments hp1 hp2

end Lemma.Proofs.ValidWriting

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program TreesAccepted

/-- A tree that is written with nothing left out. By the loop of `put_all`: what is pending are the
places of the stack of the terms so far (`stackOf`), and every `put_*` of `put_next` takes the places of
the parts off it, writes one node with the type of the term and the scope, and for a `find` the node of
its element right before. `added` leaves nothing out, since what is written is small. The terms are some
trees by what is pending, and one at the end, so there is a last one. -/
theorem write_tree {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {tree : Slice ir.tree.Term} {w : ir.numbering.Written}
    (h : ir.numbering.write terms scope known tree = ok (some w)) (hs : Small w.terms) :
    terms.val <+: w.terms.val ∧ ∃ place found,
      TreeAt w.terms.val scope (knownBody known) (knownLiteral known) tree.val terms.val.length
        w.terms.val.length place found ∧
      w.place = place (tree.val.length - 1) ∧
      w.terms.val.length = terms.val.length + tree.val.length +
        (tree.val.filterMap fun x => findBody x.form).length := by
  unfold ir.numbering.write at h
  rw [bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some v =>
    simp only [ir.numbering.only] at h
    split at h
    · next hone =>
      simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at h
      obtain ⟨e, he, rfl⟩ := h
      have hmax := tree.property
      have hall := each_partial tree
        (fun w t => ir.numbering.then_put w { bodies := known.bodies, literals := known.literals } t)
        (fun i v => Small v.terms → ∃ place found, ValidWriting.After terms.val scope (knownBody known)
          (knownLiteral known) (tree.val.take i) place found v)
        (fun _ => rfl)
        (fun i t v v' ht hi hv hsm => by
          have hlt := (List.getElem?_eq_some_iff.mp ht).1
          obtain ⟨place, found, hi⟩ := hi (small_before (put_next_adds hv).1 hsm)
          rw [take_next ht]
          exact ValidWriting.put_next_after hi (by rw [List.length_take]; omega) hv hsm)
        (fun v hv _ => by
          obtain rfl := Option.some.inj hv
          exact ⟨fun _ => 0#usize, fun _ => 0#usize,
            { before := List.prefix_refl _
              inScope := rfl
              height := by simp
              length := by simp
              stack := by simp [stackOf]
              node := by simp
              elements := by simp
              order := by simp
              foundAfter := by simp
              within := by simp
              foundWithin := by simp
              all := fun e h1 h2 => by simp only at h2; omega
              count := by simp [ValidWriting.founds] }⟩) ho
      rw [List.take_length] at hall
      obtain ⟨place, found, ha⟩ := hall hs
      have hone : v.height.val = 1 := by rw [hone]; rfl
      have hstack := ha.stack
      have he := ValidWriting.index_vec_partial he
      have hplaces : v.places.val.take v.height.val = [e] := by
        have := ValidWriting.top_one (l := v.places.val) (low := 0) (top := v.height.val)
          (by omega) he
        simpa using this
      have hne : tree.val ≠ [] := by
        intro hnil
        rw [hplaces, hnil] at hstack
        simp [stackOf] at hstack
      refine ⟨ha.before, place, found, ⟨ha.node, ha.elements, ha.order, ha.foundAfter, ha.within,
        ha.foundWithin, ha.all, hne⟩, ?_, ha.count⟩
      rcases List.eq_nil_or_concat tree.val with hnil | ⟨us, x, hx⟩
      · exact absurd hnil hne
      · rw [hplaces, hx, List.concat_eq_append, ValidWriting.stack_snoc, List.map_append,
          List.map_singleton] at hstack
        have hlen := congrArg List.length hstack
        simp only [List.length_append, List.length_singleton] at hlen
        have hnil := List.eq_nil_of_length_eq_zero (l := List.map place ((stackOf us).take
          ((stackOf us).length - partCount x.form))) (by omega)
        rw [hnil, List.nil_append] at hstack
        simp only [List.cons.injEq, and_true] at hstack
        rw [hx, List.concat_eq_append]
        simpa using hstack
    · simp at h

end Lemma.Proofs.Valid
