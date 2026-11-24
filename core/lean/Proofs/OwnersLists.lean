import Proofs.OwnersTerms

/-! The owners of the values of variables, primitives and list operators (`CORE.md` 12,
theorem 1). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

section

variable {p : Program} {request : Request} {limits : planning.Limits} {answer : Answer}
  {path : Path} {v : Val}

/-! ## The frames of elements -/

/-- The frame of an element is of the same instance, with the variables of the caller first. -/
theorem element_root {k j scope : Usize} {place : Place} {x : Thunk} {f : Frame}
    (hel : IsElement answer.frames.val k place j scope x)
    (hf : answer.frames.val[place.frame.val]? = some f) {root : Root}
    (hr : RootWithin root f.variables.val.length) (w : Usize) :
    RootAt p answer place.frame root w ↔ RootAt p answer k root w := by
  obtain ⟨g, caller, hg, hc, -, hi, -, -, -, b, hv, -⟩ := hel
  obtain rfl := Option.some.inj (hc.symm.trans hf)
  exact RootAt.outer hc hg hi hv hr w

/-- The variables of a frame are those of its scope. -/
theorem variables_count (h : AnswerOf p limits request answer) {i : Nat} {f : Frame}
    (hf : answer.frames.val[i]? = some f) :
    f.variables.val.length = (variablesOf p f.scope).length := by
  obtain ⟨scope, hok⟩ := h.framesOk.each i f hf
  exact hok.bounds.count

theorem element_item {e : Element} {w : Val} (h : element e = .ready w) (es : List Thunk) :
    w ≠ .list es := by
  cases e with
  | Ready i =>
    simp only [element, Thunk.ready.injEq] at h
    subst h
    exact item_not_list i es
  | Place pl => simp [element] at h

/-! ## Variables -/

/-- What a variable is bound to is owned by the instance that the path denotes in the frame. -/
def BoundOwned (p : Program) (answer : Answer) (φ : Usize) (path : Path) : Thunk → Prop
  | .ready v => AllOwned p answer φ path v
  | .place pl => ElementOwns p answer φ path (.place pl)

theorem BoundOwned.lead {φ φ' : Usize} {path' : Path} {x : Thunk}
    (h : BoundOwned p answer φ path x) (hl : Leads p answer φ path φ' path') :
    BoundOwned p answer φ' path' x := by
  cases x with
  | ready v => exact AllOwned.lead h hl
  | place pl => exact ElementOwns.lead (x := .place pl) h hl

/-- The values of the entries before an index are owned by the instances of their paths. -/
def OwnedBefore (p : Program) (answer : Answer) (m : Nat) : Prop :=
  ∀ (n : Nat) e, n < m → answer.entries.val[n]? = some e → ∀ v,
    out e.analysis.outcome = .value v → PlaceOwned p answer e.place v

/-- What feeds a frame of an entry is an entry before it. -/
theorem Feeds.owned {k n m : Nat} {pl : Place} {e : Entry} (h : Feeds answer.entries.val k n pl v)
    (he : answer.entries.val[m]? = some e) (hk : e.place.frame.val = k)
    (hm : OwnedBefore p answer m) : PlaceOwned p answer pl v := by
  obtain ⟨e', he', hp, hv⟩ := h.entry
  exact hp ▸ hm n e' (h.before m e he hk) he' v hv

/-- What the variables of a frame are bound to. -/
theorem variable_owned (h : AnswerOf p limits request answer)
    (hp : Premises p) (k : Usize) {f : Frame}
    (hf : answer.frames.val[k.val]? = some f) {m : Nat} {e : Entry}
    (he : answer.entries.val[m]? = some e) (hek : e.place.frame = k)
    (hm : OwnedBefore p answer m) {j : Nat} {b : Bound} {w : Variable}
    (hb : f.variables.val[j]? = some b) (hw : (variablesOf p f.scope)[j]? = some w)
    (ho : originOf w.declared.base = some (.By path)) :
    BoundOwned p answer k path (Specification.bound b) ∧ RootWithin path.root f.variables.val.length := by
  induction hk : k.val using Nat.strong_induction_on generalizing k f m e j b w path with
  | _ n ih =>
    subst hk
    obtain ⟨scope, hok⟩ := h.framesOk.each _ _ hf
    have hat := hok.atScope
    have hborn := h.born k f hf
    have none : variablesOf p f.scope = [] → False := by
      intro h0
      rw [h0] at hw
      simp at hw
    cases scope with
    | Root =>
      obtain ⟨h0, -⟩ := h.good.tree.atRoot hf hat
      have hi := h.good.root_held hp hf hat
      obtain ⟨g, hg, hgs, -⟩ := h.isAnswer.root.root
      rw [hi] at hf
      obtain rfl := Option.some.inj (hg.symm.trans hf)
      exact (none (by rw [hgs]; exact (premises_root hp).1.2.2.1)).elim
    | Definition d =>
      obtain ⟨D, hD, hs⟩ := h.good.tree.own k.val f d hf hat
      obtain ⟨⟨-, -, hv, -⟩, -, -⟩ := premises_definition hp hD
      exact (none (by rw [hs]; exact hv)).elim
    | Provider d =>
      exfalso
      obtain ⟨u, outer, hin, -, hu⟩ := h.good.instance_held hp hf (.inr hat)
      obtain ⟨D, q, g, i, hD, hq, hg, hi, -, -, -, -, -, -, -, -, -, -, vg, vi⟩ := hin
      rcases hu with hu | hu
      · rw [hu] at hi
        obtain rfl := Option.some.inj (hi.symm.trans hf)
        rw [vi] at hb
        simp at hb
      · have : q.val = k.val := by omega
        rw [this] at hg
        obtain rfl := Option.some.inj (hg.symm.trans hf)
        rw [vg] at hb
        simp at hb
    | Predicate d x =>
      obtain ⟨place, -, -, -, hor, -⟩ := h.good.tree.atPredicate hf hat
      obtain ⟨c, d', D, x', P, s, n, v, hc, hcs, hD, hP, hpt, hraw, hfeed, hpred⟩ :=
        hborn.predicate place hor
      obtain ⟨g, c', hg, hc', hgs, hgi, -, -, -, u, hgv, hu⟩ := hpred
      obtain rfl := Option.some.inj (hg.symm.trans hf)
      obtain rfl := Option.some.inj (hc'.symm.trans hc)
      rw [hgv] at hb ⊢
      match j, hb with
      | 0, hb =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        obtain ⟨-, -, hty, -⟩ := premises_definition hp hD
        obtain ⟨⟨hwf, -⟩, -, -, -, ⟨w', hw', hsub⟩, -⟩ := hty P (List.mem_of_getElem? hP)
        rw [hgs, hw'] at hw
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
        subst hw
        obtain ⟨a, ha, haf⟩ := origin_fits hsub.2 ho
        have hroot := origin_root hwf ha
        obtain ⟨⟨-, -, hv0, -⟩, -, -⟩ := premises_definition hp hD
        rw [hv0] at hroot
        obtain ⟨se, hse, hsp, hsv⟩ := hfeed.entry
        have hval : (analysisAt answer.entries.val s).outcome = .value v := by
          rw [← hsp, Explanation.analysisAt_entry h.isAnswer.once (List.mem_of_getElem? hse)]
          exact hsv
        have hraw' := raw_owned h hp hc hcs hD hP hraw hval
          (hfeed.owned he (by rw [hek]) hm) ha
        obtain ⟨scope', hcok⟩ := h.framesOk.each _ _ hc
        obtain rfl : scope' = .Definition d' := Option.some.inj (hcok.atScope.symm.trans hcs)
        have hci : c'.instance = place.frame := UScalar.eq_of_val_eq (hcok.own d' rfl)
        refine ⟨?_, ?_⟩
        · show AllOwned p answer k path (val u)
          rw [hu]
          refine hraw'.lead ((Leads.root fun w hw => ?_).trans (.fits haf))
          exact hw.same_instance hc hg (hgi.trans hci.symm) hroot w
        · intro q hq
          rw [← haf.1] at hq
          exact absurd (hroot q hq) (by simp)
      | j + 1, hb => simp at hb
    | Body t d =>
      obtain ⟨place, i, c, node, each, list, hor, hpt, hc, hlt, hn, hterm, hcs, hlist, -⟩ :=
        h.good.tree.atBody hf hat
      obtain ⟨node', each', n, es, x, hn', hterm', hfeed, hx, hel⟩ := hborn.element place i hor
      rw [hpt, hn] at hn'
      obtain rfl := Option.some.inj hn'
      rw [hterm] at hterm'
      cases hterm'
      have hel' := hel
      obtain ⟨g, c', hg, hc', hgs, hgi, -, -, -, b', hgv, hb'⟩ := hel'
      obtain rfl := Option.some.inj (hg.symm.trans hf)
      obtain rfl := Option.some.inj (hc'.symm.trans hc)
      obtain ⟨hscoped, -, -, hty⟩ := premises_term hp hn
      simp only [Typed, hterm] at hty
      obtain ⟨list', hl', hll, hprefix, ⟨w', hw', hfit⟩, -⟩ := hty
      obtain rfl := Option.some.inj (hl'.symm.trans hlist)
      have hcount := variables_count h hc
      obtain ⟨le, hle, hlp, hlv⟩ := hfeed.entry
      have hlek : le.place.frame = place.frame := by rw [hlp]
      rw [hgs] at hw
      rw [hgv] at hb
      rcases Nat.lt_or_ge j c'.variables.val.length with hj | hj
      · -- a variable of the caller
        rw [List.getElem?_append_left hj] at hb
        obtain ⟨u, hu⟩ : ∃ u, (variablesOf p node.scope)[j]? = some u :=
          ⟨_, List.getElem?_eq_getElem (by rw [← hcs, ← hcount]; exact hj)⟩
        have hsub := hprefix j u w hu hw
        obtain ⟨a, ha, haf⟩ := origin_fits hsub.2 ho
        have hnm : n < m := hfeed.before m e he (by rw [hek])
        obtain ⟨h1, h2⟩ := ih place.frame.val hlt place.frame hc hle hlek
          (fun q y hq => hm q y (by omega)) hb (by rw [hcs]; exact hu) ha rfl
        refine ⟨h1.lead ((Leads.root fun w hw => (element_root hel hc h2 w).mp hw).trans
          (.fits haf)), ?_⟩
        intro q hq
        rw [← haf.1] at hq
        have := h2 q hq
        rw [hgv, List.length_append]
        omega
      · -- the element
        have hjl : j = c'.variables.val.length := by
          have := (List.getElem?_eq_some_iff.mp hb).1
          simp only [List.length_append, List.length_singleton] at this
          omega
        subst hjl
        rw [List.getElem?_concat_length] at hb
        obtain rfl := Option.some.inj hb
        rw [hcount, hcs, hw'] at hw
        obtain rfl := Option.some.inj hw
        obtain ⟨a, ha, haf⟩ := origin_fits hfit.2.2 ho
        have howned := hfeed.owned he (by rw [hek]) hm _ a hlist ha
        have hxo := howned.elements es rfl x (List.mem_of_getElem? hx)
        -- the path is of the caller
        have hroot : RootWithin a.root c'.variables.val.length := by
          obtain ⟨-, -, hparts, -⟩ := hscoped
          obtain ⟨list₂, hl₂, hls, -⟩ := hparts each.list (by rw [hterm]; simp [parts])
          obtain rfl := Option.some.inj (hl₂.symm.trans hlist)
          obtain ⟨-, -, hwf, -⟩ := premises_term hp hlist
          have := origin_root hwf ha
          rwa [hls, ← hcs, ← hcount] at this
        have hleads : Leads p answer place.frame a k path :=
          (Leads.root fun w hw => (element_root hel hc hroot w).mp hw).trans (.fits haf)
        refine ⟨?_, ?_⟩
        · rw [hb']
          have hlead := hxo.lead hleads
          cases x with
          | ready y =>
            refine .item hlead ?_
            -- an element is no list
            have hval : (analysisAt answer.entries.val ⟨place.frame, each.list⟩).outcome =
                .value (.list es) := by
              rw [← hlp, Explanation.analysisAt_entry h.isAnswer.once (List.mem_of_getElem? hle)]
              exact hlv
            obtain ⟨key, u, hu, htu⟩ := h.value_typed hval hlist
            obtain ⟨es', hes'⟩ := value_list htu hll
            rw [hu] at hes'
            cases hes'
            rw [List.getElem?_map, Option.map_eq_some_iff] at hx
            obtain ⟨el, -, hel⟩ := hx
            exact element_item hel
          | place pl => exact hlead
        · intro q hq
          rw [← haf.1] at hq
          have := hroot q hq
          rw [hgv, List.length_append]
          omega

/-- 7.9: a variable. -/
theorem binder_owned (h : AnswerOf p limits request answer)
    (hp : Premises p) {m : Nat} {e : Entry}
    (he : answer.entries.val[m]? = some e) (hm : OwnedBefore p answer m) {f : Frame} {node : Node}
    {k : Usize} (hf : answer.frames.val[e.place.frame.val]? = some f) (hs : f.scope = node.scope)
    (ht : node.term = .Binder k) (hty : Typed p node) {a : Reading} {reads : List (Place × Bool)}
    (hr : Rule p request answer.frames.val (analysisAt answer.entries.val) e.place a reads
      node.term)
    (hreads : ReadsOwned p answer (analysisAt answer.entries.val) reads)
    (hv : a.outcome = .value v) (ho : originOf node.ty.base = some (.By path)) :
    AllOwned p answer e.place.frame path v := by
  rw [ht] at hr
  simp only [Typed, ht] at hty
  obtain ⟨f', b, hf', hb, hforce⟩ := hr
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  obtain ⟨w, hw, hsub⟩ := hty
  obtain ⟨c, hc, hcf⟩ := origin_fits hsub.2 ho
  obtain ⟨hown, -⟩ := variable_owned h hp e.place.frame hf he rfl hm hb (by rw [hs]; exact hw) hc
  refine AllOwned.lead ?_ (.fits hcf)
  cases hx : Specification.bound b with
  | ready u =>
    rw [hx] at hforce hown
    simp only [force, Prod.mk.injEq] at hforce
    rw [hforce.1] at hv
    cases hv
    exact hown
  | place pl =>
    rw [hx] at hforce hown
    simp only [force, Prod.mk.injEq] at hforce
    obtain ⟨rfl, rfl⟩ := hforce
    obtain ⟨en, hen, hep, -⟩ := analysisAt_value hv
    obtain ⟨n, -, hn, -⟩ := h.isAnswer.ruled en hen
    rw [hep] at hn
    obtain ⟨path', hpo, hl⟩ := hown n hn
    exact (hreads _ List.mem_cons_self v hv n path' hn hpo).lead hl

end

end Lemma.Proofs
