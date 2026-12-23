module
public import Proofs.Query.RustSearchMemo
import all Aeneas.Data.List.List
public import Proofs.CommonRust

/-! The choices of the search: `Choices::open` and `Choices::advance` of
`engine/src/core/eval/query/astep.rs` as an odometer over frames.

A frame is a place read, its witnesses, and the index of the witness taken. The choices hold the
frames in the order they were opened; the memo holds the fixed entries and then, for each frame, the
entry of its place with the witness taken.

* `Frame`, `nextF`: the next branch, as an odometer: the last frame with a witness left takes it,
  and the frames after it are dropped.
* `ChoicesRep c fs`: the Rust choices `c` hold the frames `fs`.
* `MemoAt m fixed fs`: the memo holds `fixed` and then one entry per frame, in order, with its places
  distinct and its index in order (`MemoOrd`).
* `open_spec`: a new frame with its first witness.
* `advance_spec`: the next branch, or none, with the memo of the fixed entries.

Both keep the high-water mark of the memo (`Lemma.Bytes.MemoHigh`, `push_high_spec`): `Memo::pop`
keeps its slots, so what the memo has asked for is bounded by a mark `H` of the most entries it may
have, not by those it has. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec

/-- A place read, its witnesses, and the index of the witness taken. -/
structure Frame where
  place : eval.outcome.Place
  ws : List eval.outcome.Outcome
  t : Nat

/-- The frame with its next witness taken. -/
def Frame.next (f : Frame) : Frame := { f with t := f.t + 1 }

/-- The next branch of frames listed last first. -/
def nextRev : List Frame → Option (List Frame)
  | [] => none
  | f :: fs => if f.t + 1 < f.ws.length then some (f.next :: fs) else nextRev fs

/-- The next branch: the last frame with a witness left takes it, the frames after it are dropped. -/
def nextF (fs : List Frame) : Option (List Frame) := (nextRev fs.reverse).map List.reverse

theorem nextF_nil : nextF [] = none := rfl

theorem nextF_move {fs : List Frame} {f : Frame} (h : f.t + 1 < f.ws.length) :
    nextF (fs ++ [f]) = some (fs ++ [f.next]) := by
  simp [nextF, nextRev, h]

theorem nextF_drop {fs : List Frame} {f : Frame} (h : ¬ f.t + 1 < f.ws.length) :
    nextF (fs ++ [f]) = nextF fs := by
  simp [nextF, nextRev, h]

/-- The number of witnesses of frames. -/
def offs (fs : List Frame) : Nat := (fs.map (·.ws)).flatten.length

/-- The Rust choices hold the frames: the places, the pool of the witnesses one frame after the
other, and per frame the start and the end of its witnesses in the pool and the one taken. -/
def ChoicesRep (c : eval.query.astep.Choices) (fs : List Frame) : Prop :=
  c.places.val = fs.map (·.place) ∧ c.pool.val = (fs.map (·.ws)).flatten ∧
  c.starts.val.length = fs.length ∧ c.ends.val.length = fs.length ∧
  c.taken.val.length = fs.length ∧
  ∀ (i : Nat) (f : Frame), fs[i]? = some f → f.t < f.ws.length ∧
    ∃ s e k : Usize, c.starts.val[i]? = some s ∧ c.ends.val[i]? = some e ∧
      c.taken.val[i]? = some k ∧ s.val = offs (fs.take i) ∧ e.val = s.val + f.ws.length ∧
      k.val = s.val + f.t

/-- The entry of a frame: its place and the witness taken. -/
def Chosen (f : Frame) (e : eval.outcome.Entry) : Prop :=
  e.place = f.place ∧ f.ws[f.t]? = some e.outcome

/-- The memo holds the fixed entries and then the entries of the frames, with distinct places, and
its index in order. -/
def MemoAt (m : eval.outcome.Memo) (fixed : List eval.outcome.Entry) (fs : List Frame) : Prop :=
  MemoOrd m ∧ (m.entries.val.map (·.place)).Nodup ∧
    ∃ es, m.entries.val = fixed ++ es ∧ List.Forall₂ Chosen fs es

theorem resize_eq_take {α : Type} (l : List α) (n : Nat) (a : α) (h : n ≤ l.length) :
    l.resize n a = l.take n := by
  simp [List.resize, Nat.sub_eq_zero_of_le h]

/-! ## The last frame -/

/-- What the choices hold of their last frame. -/
theorem choicesRep_last {c : eval.query.astep.Choices} {fs : List Frame} {f : Frame}
    (h : ChoicesRep c (fs ++ [f])) :
    c.places.val[fs.length]? = some f.place ∧
    c.pool.val = (fs.map (·.ws)).flatten ++ f.ws ∧ f.t < f.ws.length ∧
    ∃ s e k : Usize, c.starts.val[fs.length]? = some s ∧ c.ends.val[fs.length]? = some e ∧
      c.taken.val[fs.length]? = some k ∧ s.val = offs fs ∧ e.val = s.val + f.ws.length ∧
      k.val = s.val + f.t := by
  obtain ⟨hp, hpool, -, -, -, hfr⟩ := h
  have hf : (fs ++ [f])[fs.length]? = some f := by simp
  obtain ⟨ht, s, e, k, hs, he, hk, hsv, hev, hkv⟩ := hfr _ f hf
  refine ⟨by rw [hp]; simp, by rw [hpool]; simp, ht, s, e, k, hs, he, hk, ?_, hev, hkv⟩
  rw [hsv, List.take_left' rfl]

/-- The choices less their last frame. -/
theorem choicesRep_drop {c : eval.query.astep.Choices} {fs : List Frame} {f : Frame}
    (h : ChoicesRep c (fs ++ [f])) (c' : eval.query.astep.Choices)
    (hp : c'.places.val = c.places.val.take fs.length)
    (hs : c'.starts.val = c.starts.val.take fs.length)
    (he : c'.ends.val = c.ends.val.take fs.length)
    (hk : c'.taken.val = c.taken.val.take fs.length)
    (hpool : c'.pool.val = c.pool.val.take (offs fs)) :
    ChoicesRep c' fs := by
  obtain ⟨hp0, hpool0, hsl, hel, hkl, hfr⟩ := h
  simp only [List.length_append, List.length_singleton] at hsl hel hkl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hp0]; simp
  · rw [hpool, hpool0]; simp [offs]
  · rw [hs]; simp; omega
  · rw [he]; simp; omega
  · rw [hk]; simp; omega
  · intro i g hg
    have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hg).1
    have hg' : (fs ++ [f])[i]? = some g := by rw [List.getElem?_append_left hi]; exact hg
    obtain ⟨ht, s, e, k, hs1, he1, hk1, hsv, hev, hkv⟩ := hfr i g hg'
    refine ⟨ht, s, e, k, ?_, ?_, ?_, ?_, hev, hkv⟩
    · rw [hs, List.getElem?_take_of_lt hi]; exact hs1
    · rw [he, List.getElem?_take_of_lt hi]; exact he1
    · rw [hk, List.getElem?_take_of_lt hi]; exact hk1
    · rw [hsv, List.take_append_of_le_length (by omega)]

/-- The choices with the next witness of their last frame taken. -/
theorem choicesRep_next {c : eval.query.astep.Choices} {fs : List Frame} {f : Frame}
    (h : ChoicesRep c (fs ++ [f])) (hn : f.t + 1 < f.ws.length) (j : Usize)
    (hidx : j.val = fs.length) (u : Usize) (hu : u.val = offs fs + f.t + 1) :
    ChoicesRep { c with taken := c.taken.set j u } (fs ++ [f.next]) := by
  obtain ⟨hp0, hpool0, hsl, hel, hkl, hfr⟩ := h
  simp only [List.length_append, List.length_singleton] at hsl hel hkl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp0]; simp [Frame.next]
  · rw [hpool0]; simp [Frame.next]
  · simp; omega
  · simp; omega
  · simp [alloc.vec.Vec.set_val_eq]; omega
  · intro i g hg
    simp only [alloc.vec.Vec.set_val_eq, hidx]
    rcases Nat.lt_or_ge i fs.length with hi | hi
    · have hg' : (fs ++ [f])[i]? = some g := by
        rw [List.getElem?_append_left hi] at hg ⊢; exact hg
      obtain ⟨ht, s, e, k, hs1, he1, hk1, hsv, hev, hkv⟩ := hfr i g hg'
      refine ⟨ht, s, e, k, hs1, he1, ?_, ?_, hev, hkv⟩
      · rw [List.getElem?_set_ne (by omega)]; exact hk1
      · rw [hsv, List.take_append_of_le_length (by omega),
          List.take_append_of_le_length (by omega)]
    · have hil : i < fs.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hg).1; simpa using this
      have hie : i = fs.length := by omega
      subst hie
      have hgf : g = f.next := by simpa using hg.symm
      subst hgf
      have hf : (fs ++ [f])[fs.length]? = some f := by simp
      obtain ⟨ht, s, e, k, hs1, he1, hk1, hsv, hev, hkv⟩ := hfr _ f hf
      refine ⟨hn, s, e, u, hs1, he1, ?_, ?_, hev, ?_⟩
      · rw [List.getElem?_set_self (by omega)]
      · rw [hsv, List.take_left' rfl, List.take_left' rfl]
      · rw [hsv, List.take_left' rfl] at *
        simp only [Frame.next]
        omega

/-! ## `advance` -/

/-- What `advance` gives: the next branch with its memo, or none and the memo of the fixed
entries. -/
def AdvPost (fixed : List eval.outcome.Entry) (fs0 : List Frame)
    (r : Bool × eval.query.astep.Choices × eval.outcome.Memo) : Prop :=
  (r.1 = true ∧ ∃ fs', nextF fs0 = some fs' ∧ ChoicesRep r.2.1 fs' ∧ MemoAt r.2.2 fixed fs') ∨
  (r.1 = false ∧ nextF fs0 = none ∧ ChoicesRep r.2.1 [] ∧ MemoAt r.2.2 fixed [])

/-- **`Choices::advance`**: the next branch of the odometer, or none. -/
theorem advance_spec (c : eval.query.astep.Choices) (memo : eval.outcome.Memo)
    (fixed : List eval.outcome.Entry) (fs : List Frame) (hc : ChoicesRep c fs)
    (hm : MemoAt memo fixed fs) (hroom : fixed.length + fs.length + 1 ≤ Usize.max) :
    eval.query.astep.Choices.advance c memo ⦃ r => AdvPost fixed fs r ⦄ := by
  unfold eval.query.astep.Choices.advance eval.query.astep.Choices.advance_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.astep.Choices × eval.outcome.Memo × Bool =>
      if q.2.2 then 0 else q.1.places.val.length + 1)
    (inv := fun q => (q.2.2 = false ∧ ∃ gs, ChoicesRep q.1 gs ∧ MemoAt q.2.1 fixed gs ∧
        nextF gs = nextF fs ∧ fixed.length + gs.length + 1 ≤ Usize.max) ∨
      (q.2.2 = true ∧ ∃ fs', nextF fs = some fs' ∧ ChoicesRep q.1 fs' ∧ MemoAt q.2.1 fixed fs'))
  · rintro ⟨c, m, moved⟩ hinv
    unfold eval.query.astep.Choices.advance_loop.body
    rcases hinv with ⟨hmv, gs, hc, hm, hnx, hr⟩ | ⟨hmv, fs', hnx, hc, hm⟩
    · dsimp only at hmv hc hm
      subst hmv
      have hpl : c.places.val.length = gs.length := by rw [hc.1]; simp
      simp only [Bool.false_eq_true, ↓reduceIte, alloc.vec.Vec.is_empty, bind_ok]
      by_cases hemp : gs = []
      · subst hemp
        have hz : alloc.vec.Vec.length c.places = 0 := by
          simp only [alloc.vec.Vec.length]; simpa using hpl
        simp only [hz, decide_true, ↓reduceIte, spec_ok]
        exact Or.inr ⟨rfl, hnx.symm.trans nextF_nil, hc, hm⟩
      · have hnz : ¬ alloc.vec.Vec.length c.places = 0 := by
          simp only [alloc.vec.Vec.length, hpl]; simpa using hemp
        simp only [hnz, decide_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨fs1, f, rfl⟩ : ∃ fs1 f, gs = fs1 ++ [f] :=
          ⟨gs.dropLast, gs.getLast hemp, (List.dropLast_append_getLast hemp).symm⟩
        obtain ⟨hord, hnd, es, hes, hfa⟩ := hm
        obtain ⟨es1, e, rfl, hfa1, he⟩ := Lemma.Machine.forall₂_snoc_inv hfa
        have hlast := choicesRep_last hc
        obtain ⟨hpi, hpool, ht, s0, e0, k0, hs0, he0, hk0, hs0v, he0v, hk0v⟩ := hlast
        simp only [List.length_append, List.length_singleton] at hpl hr
        have hlen1 := List.Forall₂.length_eq hfa1
        obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len c.places) (y := 1#usize)
          (by simp only [alloc.vec.Vec.len_val, hpl]; simp)
        have hiv' : i.val = fs1.length := by
          simp only [alloc.vec.Vec.len_val, hpl] at hiv; simpa using hiv
        rw [← hiv'] at hpi hs0 he0 hk0
        have hpoolmax := c.pool.property
        have hpl2 : c.pool.val.length = offs fs1 + f.ws.length := by
          rw [hpool]; simp [offs]
        obtain ⟨nx, hnx1, hnxv⟩ := usize_add_ok (x := k0) (y := 1#usize) (by simp; omega)
        have hnxv' : nx.val = offs fs1 + f.t + 1 := by simp at hnxv; omega
        simp only [bind_ok, hi, vec_index_ok hk0, hnx1, vec_index_ok he0]
        by_cases hmove : f.t + 1 < f.ws.length
        · have hlt : nx < e0 := by scalar_tac
          obtain ⟨o, ho⟩ : ∃ o, f.ws[f.t + 1]? = some o := ⟨_, List.getElem?_eq_getElem hmove⟩
          have hpo : c.pool.val[nx.val]? = some o := by
            rw [hpool, hnxv', List.getElem?_append_right (by simp [offs]; omega)]
            rw [show offs fs1 + f.t + 1 - (List.map (fun x => x.ws) fs1).flatten.length = f.t + 1
              by simp [offs]; omega]
            exact ho
          have split : m.entries.val = (fixed ++ es1) ++ [e] := by
            rw [hes,List.append_assoc]
          obtain ⟨last,sub,eq⟩ := usize_sub_ok (x := alloc.vec.Vec.len m.entries) (y := 1#usize)
            (by simp [split]; omega)
          have atLast : last.val = (fixed ++ es1).length := by simpa [split] using eq
          have selected : m.entries.val[last.val]? = some e := by
            rw [split,atLast,List.getElem?_append_right (by omega),Nat.sub_self]; rfl
          simp only [hlt, ↓reduceIte, vec_index_mut_ok hk0, bind_ok, sub,
            vec_index_ok hpo, vec_index_mut_ok selected]
          have hm2e : (alloc.vec.Vec.set m.entries last {e with outcome := o}).val =
              (fixed ++ es1) ++ [{place := f.place, outcome := o}] := by
            simp [alloc.vec.Vec.set_val_eq,split,atLast,List.set_append_right,he.1]
          have same : (alloc.vec.Vec.set m.entries last {e with outcome := o}).val.map (·.place) =
              m.entries.val.map (·.place) := by
            rw [hm2e,split]; simp [he.1]
          have hm2o := hord.same_places same
          refine (spec_ok _).mpr ?_
          refine ⟨Or.inr ⟨rfl, fs1 ++ [f.next], hnx.symm.trans (nextF_move hmove) |>.symm ▸ rfl, ?_,
            ⟨hm2o, ?_, es1 ++ [{ place := f.place, outcome := o }], ?_, ?_⟩⟩, ?_⟩
          · exact choicesRep_next hc hmove i hiv' nx hnxv'
          · rw [same]; exact hnd
          · rw [hm2e, List.append_assoc]
          · exact List.rel_append hfa1 (.cons ⟨rfl, by simpa [Frame.next] using ho⟩ .nil)
          · simp
        · have hge : ¬ nx < e0 := by scalar_tac
          have hne : m.entries.val ≠ [] := by rw [hes]; simp
          obtain ⟨⟨e', m1⟩, hpop, hsplit, hord1, -⟩ :=
            spec_imp_exists (pop_spec m hord hne)
          dsimp only at hsplit hord1
          rw [hes, ← List.append_assoc] at hsplit
          obtain ⟨hm1, he'⟩ := List.append_inj' hsplit.symm rfl
          simp only [List.cons.injEq, and_true] at he'
          subst he'
          have hmnd : (m.entries.val.map (·.place)) =
              (m1.entries.val.map (·.place)) ++ [f.place] := by
            rw [hes, hm1, ← he.1]; simp
          rw [hmnd] at hnd
          have hnd1 := (List.nodup_append.mp hnd).1
          have hil : i.val ≤ c.places.val.length := by omega
          obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec
            eval.outcome.Place.Insts.CoreCloneClone c.places i f.place (by rfl))
          obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec
            core.clone.CloneUsize c.starts i 0#usize (by rfl))
          obtain ⟨v2, hv2, hv2v⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec
            core.clone.CloneUsize c.ends i 0#usize (by rfl))
          obtain ⟨v3, hv3, hv3v⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec
            core.clone.CloneUsize c.taken i 0#usize (by rfl))
          obtain ⟨v4, hv4, hv4v⟩ := spec_imp_exists (alloc.vec.Vec.resize_spec
            eval.outcome.Outcome.Insts.CoreCloneClone c.pool s0 (eval.outcome.Outcome.Val 0#usize)
            (by rfl))
          simp only [hge, ↓reduceIte, hpop, vec_index_ok hpi, vec_index_ok hs0, bind_ok, hv, hv1, hv2,
            hv3, hv4]
          refine (spec_ok _).mpr ?_
          have hsl := hc.2.2.1
          have hel := hc.2.2.2.1
          have hkl := hc.2.2.2.2.1
          simp only [List.length_append, List.length_singleton] at hsl hel hkl
          refine ⟨Or.inl ⟨rfl, fs1, ?_, ⟨hord1, hnd1, es1, hm1, hfa1⟩,
            (nextF_drop hmove).symm.trans hnx, by omega⟩, ?_⟩
          · refine choicesRep_drop hc _ ?_ ?_ ?_ ?_ ?_
            · show v.val = _
              rw [hvv, resize_eq_take _ _ _ hil, hiv']
            · show v1.val = _
              rw [hv1v, resize_eq_take _ _ _ (by omega), hiv']
            · show v2.val = _
              rw [hv2v, resize_eq_take _ _ _ (by omega), hiv']
            · show v3.val = _
              rw [hv3v, resize_eq_take _ _ _ (by omega), hiv']
            · show v4.val = _
              rw [hv4v, resize_eq_take _ _ _ (by omega), hs0v]
          · show v.val.length + 1 < c.places.val.length + 1
            rw [hvv, resize_eq_take _ _ _ hil, List.length_take]
            omega
    · dsimp only at hmv hc hm
      subst hmv
      simp only [↓reduceIte, spec_ok]
      exact Or.inl ⟨rfl, fs', hnx, hc, hm⟩
  · exact Or.inl ⟨rfl, fs, hc, hm, rfl, hroom⟩

/-! ## `open` -/

open Lemma.eval.query.astep Lemma.plan.occurrences.Direct.Insts

abbrev directChoices := Lemma_irEvalQueryAstepChoiceBuffer
abbrev directSlot := Lemma_irPlanTypingSlot

/-- An open frame copies all witnesses before publishing its first choice. -/
theorem open_loop_spec (c : Choices) (memo : eval.outcome.Memo) (p : eval.outcome.Place)
    (ws : Slice eval.outcome.Outcome) (v : alloc.vec.Vec eval.outcome.Outcome) (i : Usize)
    (hi : i.val ≤ ws.val.length) (hroom : v.val.length + ws.val.length - i.val ≤ Usize.max) :
    ∃ acc : alloc.vec.Vec eval.outcome.Outcome, acc.val = v.val ++ ws.val.drop i.val ∧
      Choices.try_open_loop directChoices (directSlot _) (directSlot _) (directSlot _)
        c.places c.starts c.ends c.taken v memo p ws () c.pool.len i =
      Choices.try_open_loop directChoices (directSlot _) (directSlot _) (directSlot _)
        c.places c.starts c.ends c.taken acc memo p ws () c.pool.len ws.len := by
  by_cases done : i ≥ Slice.len ws
  · have eq : i = ws.len := by scalar_tac
    exact ⟨v, by simp [eq], by rw [eq]⟩
  have lt : i.val < ws.val.length := by scalar_tac
  obtain ⟨dst,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v ws.val[i.val] (by omega))
  obtain ⟨j,inc,step⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by simpa using step
  obtain ⟨acc,more,tail⟩ := open_loop_spec c memo p ws dst j (by omega)
    (by rw [eq]; simp; omega)
  refine ⟨acc,?_,?_⟩
  · rw [more,eq,succ,List.append_assoc,List.singleton_append,← List.drop_eq_getElem_cons lt]
  · unfold Choices.try_open_loop
    rw [loop.eq_1]
    dsimp only
    rw [Choices.try_open_loop.body]
    simp only [done,ite_false,slice_index_ok (List.getElem?_eq_getElem lt),bind_ok,
      directSlot,Lemma_irPlanTypingSlot.store,push,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,inc]
    exact tail
termination_by ws.val.length - i.val
decreasing_by omega

/-- **`Choices::open`**: a new frame for the place `p` with the witnesses `ws`, its first witness
taken and pushed on the memo. -/
theorem open_spec (c : eval.query.astep.Choices) (memo : eval.outcome.Memo)
    (fixed : List eval.outcome.Entry) (fs : List Frame) (hc : ChoicesRep c fs)
    (hm : MemoAt memo fixed fs) (p : eval.outcome.Place) (ws : Slice eval.outcome.Outcome)
    (hws : ws.val ≠ [])
    (hnew : ∀ (k : Nat) (x : eval.outcome.Entry), memo.entries.val[k]? = some x → x.place ≠ p)
    (hroom : c.pool.val.length + ws.val.length ≤ Usize.max)
    (hroom2 : fixed.length + fs.length + 2 ≤ Usize.max) :
    eval.query.astep.Choices.open c memo p ws ⦃ r =>
      ChoicesRep r.1 (fs ++ [{ place := p, ws := ws.val, t := 0 }]) ∧
      MemoAt r.2 fixed (fs ++ [{ place := p, ws := ws.val, t := 0 }]) ∧
      memo.entries.val <+: r.2.entries.val ⦄ := by
  obtain ⟨hp0, hpool0, hsl, hel, hkl, hfr⟩ := hc
  obtain ⟨hord, hnd, es, hes, hfa⟩ := hm
  have hlen := List.Forall₂.length_eq hfa
  have hml : memo.entries.val.length = fixed.length + fs.length := by rw [hes]; simp; omega
  have hpl : c.places.val.length = fs.length := by rw [hp0]; simp
  unfold Choices.open Choices.try_open
  obtain ⟨v,hvv,hv⟩ := open_loop_spec c memo p ws c.pool 0#usize (by simp) (by simpa)
  have hvv : v.val = c.pool.val ++ ws.val := by simpa using hvv
  dsimp only
  rw [hv]
  unfold Choices.try_open_loop
  rw [loop.eq_1]
  dsimp only
  rw [Choices.try_open_loop.body]
  obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec c.places p
    (by have := c.places.property; omega))
  simp only [ge_iff_le,le_refl,ite_true,directSlot,Lemma_irPlanTypingSlot.store,
    hv1,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨v2, hv2, hv2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec c.starts
    (alloc.vec.Vec.len c.pool) (by omega))
  simp only [bind_ok,uncurry,hv2]
  obtain ⟨v3, hv3, hv3v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec c.ends
    (alloc.vec.Vec.len v) (by omega))
  simp only [bind_ok,uncurry,hv3]
  obtain ⟨v4, hv4, hv4v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec c.taken
    (alloc.vec.Vec.len c.pool) (by omega))
  simp only [bind_ok,uncurry,hv4]
  obtain ⟨o, ho⟩ : ∃ o, ws.val[0]? = some o := by
    cases h : ws.val with
    | nil => exact absurd h hws
    | cons a _ => exact ⟨a, rfl⟩
  rw [slice_index_ok (u := 0#usize) ho, bind_ok]
  obtain ⟨m1, hm1, hm1e, hm1o⟩ := spec_imp_exists (push_ord_spec memo
    { place := p, outcome := o } hord hnew (by omega))
  simp only [directChoices,Lemma_irEvalQueryAstepChoiceBuffer.publish,hm1,bind_ok,uncurry,
    plan.types.copied,spec_ok]
  have hpoolv : c.pool.val = (fs.map (·.ws)).flatten := hpool0
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hm1o, ?_, es ++ [{ place := p, outcome := o }], ?_, ?_⟩,
    ⟨_, hm1e.symm⟩⟩
  · rw [hv1v, hp0]; simp
  · rw [hvv, hpool0]; simp
  · rw [hv2v]; simp; omega
  · rw [hv3v]; simp; omega
  · rw [hv4v]; simp; omega
  · intro i g hg
    rcases Nat.lt_or_ge i fs.length with hi | hi
    · have hg' : fs[i]? = some g := by rw [List.getElem?_append_left hi] at hg; exact hg
      obtain ⟨ht, s, e, k, hs1, he1, hk1, hsv, hev, hkv⟩ := hfr i g hg'
      refine ⟨ht, s, e, k, ?_, ?_, ?_, ?_, hev, hkv⟩
      · rw [hv2v, List.getElem?_append_left (by omega)]; exact hs1
      · rw [hv3v, List.getElem?_append_left (by omega)]; exact he1
      · rw [hv4v, List.getElem?_append_left (by omega)]; exact hk1
      · rw [hsv, List.take_append_of_le_length (by omega)]
    · have hil : i < fs.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hg).1; simpa using this
      have hie : i = fs.length := by omega
      subst hie
      have hgf : g = { place := p, ws := ws.val, t := 0 } := by simpa using hg.symm
      subst hgf
      have hpl0 : (alloc.vec.Vec.len c.pool).val = offs fs := by
        have h := alloc.vec.Vec.len_val c.pool
        rw [h]; show c.pool.val.length = _; rw [hpool0]; rfl
      have hvl : (alloc.vec.Vec.len v).val = offs fs + ws.val.length := by
        have h := alloc.vec.Vec.len_val v
        rw [h]; show v.val.length = _; rw [hvv, List.length_append, hpool0]; rfl
      refine ⟨List.length_pos_iff.mpr hws, alloc.vec.Vec.len c.pool, alloc.vec.Vec.len v,
        alloc.vec.Vec.len c.pool, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hv2v, List.getElem?_append_right (by omega), hsl, Nat.sub_self]; rfl
      · rw [hv3v, List.getElem?_append_right (by omega), hel, Nat.sub_self]; rfl
      · rw [hv4v, List.getElem?_append_right (by omega), hkl, Nat.sub_self]; rfl
      · rw [hpl0, List.take_left' rfl]
      · rw [hvl, hpl0]
      · simp
  · rw [hm1e]
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    exact hnew k x hk
  · rw [hm1e, hes, List.append_assoc]
  · exact List.rel_append hfa (.cons ⟨rfl, ho⟩ .nil)

end Lemma.Link.QuerySearch
