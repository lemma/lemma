module
public import Proofs.Heap.Slots

/-! The stack of `ensure` (`ways.rs`, `NeedStack`): a doubly linked list of place ids, top first
(`StackRep`). `remove` takes an id off the stack, `push` puts it on top, taking it off where it was
below. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.NeedStackSpec

open Lemma.Link.HeapSpec

/-- The id above the one at the position `k` of a stack, top first: none at the top. -/
def aboveOf (st : List Nat) (k : Nat) : Option Nat := if k = 0 then none else st[k - 1]?

/-- The links of a stack, top first: each id on it links the ids below and above it, and no other
id has a link. -/
def LinksRep (L : List (Option eval.query.ways.Link)) (st : List Nat) : Prop :=
  (∀ k i, st[k]? = some i → ∃ lk : eval.query.ways.Link, L[i]? = some (some lk) ∧
    lk.below.map (·.val) = st[k + 1]? ∧ lk.above.map (·.val) = aboveOf st k) ∧
  ∀ i lk, L[i]? = some (some lk) → i ∈ st

/-- **The stack `st` of ids, top first**: no id twice, its top, its length and its links. -/
def StackRep (ns : eval.query.ways.NeedStack) (st : List Nat) : Prop :=
  st.Nodup ∧ ns.top.map (·.val) = st.head? ∧ ns.len.val = st.length ∧ LinksRep ns.links.val st

theorem linksRep_link {L : List (Option eval.query.ways.Link)} {st : List Nat} (h : LinksRep L st)
    {i : Nat} (hi : i ∈ st) : ∃ lk, L[i]? = some (some lk) := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
  obtain ⟨lk, hl, -⟩ := h.1 k i hk
  exact ⟨lk, hl⟩

theorem linksRep_lt {L : List (Option eval.query.ways.Link)} {st : List Nat} (h : LinksRep L st)
    {i : Nat} (hi : i ∈ st) : i < L.length := by
  obtain ⟨lk, hl⟩ := linksRep_link h hi
  exact (List.getElem?_eq_some_iff.mp hl).1

/-- The ids of a stack are fewer than its links. -/
theorem stack_length_le {L : List (Option eval.query.ways.Link)} {st : List Nat}
    (h : LinksRep L st) (hn : st.Nodup) : st.length ≤ L.length := by
  have hsub : st.toFinset ⊆ Finset.range L.length := by
    intro i hi
    simpa using linksRep_lt h (List.mem_toFinset.mp hi)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hn, Finset.card_range] at this

theorem new_spec : eval.query.ways.NeedStack.new ⦃ ns => StackRep ns [] ⦄ := by
  unfold eval.query.ways.NeedStack.new
  simp only [spec_ok]
  refine ⟨List.nodup_nil, rfl, rfl, ?_, ?_⟩
  · intro k i h
    simp at h
  · intro i lk h
    simp [alloc.vec.Vec.new] at h

theorem top_spec {ns : eval.query.ways.NeedStack} {st : List Nat} (h : StackRep ns st) :
    eval.query.ways.NeedStack.impl.top ns ⦃ o => o.map (·.val) = st.head? ⦄ := by
  unfold eval.query.ways.NeedStack.impl.top
  simp only [spec_ok]
  exact h.2.1

/-! ## Taking an id off the stack -/

/-- The links after the id at the position `k` is taken off: none at it, the link of the id above
it pointing below it, and that of the id below it pointing above it. -/
theorem linksRep_erase {L L' : List (Option eval.query.ways.Link)} {st : List Nat}
    (h : LinksRep L st) (hn : st.Nodup) {k id : Nat} (hk : st[k]? = some id)
    {l : eval.query.ways.Link} (hl : L[id]? = some (some l))
    (hid : L'[id]? = some none)
    (ha : ∀ a, l.above.map (·.val) = some a →
      ∃ la : eval.query.ways.Link, L[a]? = some (some la) ∧
        L'[a]? = some (some { below := l.below, above := la.above }))
    (hb : ∀ b, l.below.map (·.val) = some b →
      ∃ lb : eval.query.ways.Link, L[b]? = some (some lb) ∧
        L'[b]? = some (some { below := lb.below, above := l.above }))
    (ho : ∀ j, j ≠ id → l.above.map (·.val) ≠ some j → l.below.map (·.val) ≠ some j →
      L'[j]? = L[j]?) :
    LinksRep L' (st.eraseIdx k) := by
  obtain ⟨l0, hl0, hbelow, habove⟩ := h.1 k id hk
  rw [hl] at hl0
  cases hl0
  have hklt : k < st.length := (List.getElem?_eq_some_iff.mp hk).1
  -- positions of the same id are the same
  have hpos : ∀ {x y : Nat} {i : Nat}, st[x]? = some i → st[y]? = some i → x = y := by
    intro x y i hx hy
    have hx' : x < st.length := (List.getElem?_eq_some_iff.mp hx).1
    exact (hn.getElem?_inj hx').mp (hx.trans hy.symm)
  have hlink : ∀ {x i : Nat} {lk : eval.query.ways.Link}, st[x]? = some i →
      L[i]? = some (some lk) →
      lk.below.map (·.val) = st[x + 1]? ∧ lk.above.map (·.val) = aboveOf st x := by
    intro x i lk hx hli
    obtain ⟨lk', hl', hb', ha'⟩ := h.1 x i hx
    rw [hli] at hl'
    cases hl'
    exact ⟨hb', ha'⟩
  constructor
  · intro j i hj
    rw [List.getElem?_eraseIdx] at hj
    by_cases hjk : j < k
    · rw [ite_eq_left hjk] at hj
      by_cases hjk1 : j + 1 = k
      · -- the id above the one taken off
        have hab : l.above.map (·.val) = some i := by
          rw [habove, aboveOf, ite_eq_right (by omega), show k - 1 = j by omega, hj]
        obtain ⟨la, hla, hla'⟩ := ha i hab
        obtain ⟨-, hla2⟩ := hlink hj hla
        refine ⟨_, hla', ?_, ?_⟩
        · show l.below.map (·.val) = _
          rw [hbelow, List.getElem?_eraseIdx, ite_eq_right (by omega), hjk1]
        · show la.above.map (·.val) = _
          rw [hla2]
          unfold aboveOf
          split
          · rfl
          · rw [List.getElem?_eraseIdx, ite_eq_left (by omega)]
      · obtain ⟨lk, hli, hb', ha'⟩ := h.1 j i hj
        have hne : i ≠ id := fun e => by subst e; have := hpos hj hk; omega
        have hna : l.above.map (·.val) ≠ some i := by
          rw [habove]
          unfold aboveOf
          split
          · simp
          · intro e
            have := hpos hj e
            omega
        have hnb : l.below.map (·.val) ≠ some i := by
          rw [hbelow]
          intro e
          have := hpos hj e
          omega
        refine ⟨lk, (ho i hne hna hnb).trans hli, ?_, ?_⟩
        · rw [hb', List.getElem?_eraseIdx, ite_eq_left (by omega)]
        · rw [ha']
          unfold aboveOf
          split
          · rfl
          · rw [List.getElem?_eraseIdx, ite_eq_left (by omega)]
    · rw [ite_eq_right hjk] at hj
      by_cases hjk' : j = k
      · subst hjk'
        -- the id below the one taken off
        have hbb : l.below.map (·.val) = some i := by rw [hbelow, hj]
        obtain ⟨lb, hlb, hlb'⟩ := hb i hbb
        obtain ⟨hlb2, -⟩ := hlink hj hlb
        refine ⟨_, hlb', ?_, ?_⟩
        · show lb.below.map (·.val) = _
          rw [hlb2, List.getElem?_eraseIdx, ite_eq_right (by omega)]
        · show l.above.map (·.val) = _
          rw [habove]
          unfold aboveOf
          split
          · rfl
          · rw [List.getElem?_eraseIdx, ite_eq_left (by omega)]
      · obtain ⟨lk, hli, hb', ha'⟩ := h.1 (j + 1) i hj
        have hne : i ≠ id := fun e => by subst e; have := hpos hj hk; omega
        have hna : l.above.map (·.val) ≠ some i := by
          rw [habove]
          unfold aboveOf
          split
          · simp
          · intro e
            have := hpos hj e
            omega
        have hnb : l.below.map (·.val) ≠ some i := by
          rw [hbelow]
          intro e
          have := hpos hj e
          omega
        refine ⟨lk, (ho i hne hna hnb).trans hli, ?_, ?_⟩
        · rw [hb', List.getElem?_eraseIdx, ite_eq_right (by omega)]
        · rw [ha']
          unfold aboveOf
          rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getElem?_eraseIdx, ite_eq_right (by omega),
            show j - 1 + 1 = j + 1 - 1 by omega]
  · intro i lk hi
    rw [List.mem_eraseIdx_iff_getElem?]
    by_cases hii : i = id
    · subst hii
      rw [hid] at hi
      cases hi
    by_cases hia : l.above.map (·.val) = some i
    · rw [habove] at hia
      unfold aboveOf at hia
      split at hia
      · cases hia
      · exact ⟨k - 1, by omega, hia⟩
    by_cases hib : l.below.map (·.val) = some i
    · rw [hbelow] at hib
      exact ⟨k + 1, by omega, hib⟩
    rw [ho i hii hia hib] at hi
    obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp (h.2 i lk hi)
    refine ⟨x, fun e => ?_, hx⟩
    subst e
    rw [hk] at hx
    exact hii (Option.some.inj hx).symm


theorem set_below_eq {ns : eval.query.ways.NeedStack} {a : Usize} {la : eval.query.ways.Link}
    (h : ns.links.val[a.val]? = some (some la)) (below : Option Usize) :
    eval.query.ways.NeedStack.set_below ns a below =
      ok { ns with links := alloc.vec.Vec.set ns.links a (some { below := below, above := la.above }) } := by
  unfold eval.query.ways.NeedStack.set_below
  rw [vec_index_ok h, bind_ok]
  simp only
  rw [vec_index_mut_ok h, bind_ok]
  rfl

theorem set_above_eq {ns : eval.query.ways.NeedStack} {b : Usize} {lb : eval.query.ways.Link}
    (h : ns.links.val[b.val]? = some (some lb)) (above : Option Usize) :
    eval.query.ways.NeedStack.set_above ns b above =
      ok { ns with links := alloc.vec.Vec.set ns.links b (some { below := lb.below, above := above }) } := by
  unfold eval.query.ways.NeedStack.set_above
  rw [vec_index_ok h, bind_ok]
  simp only
  rw [vec_index_mut_ok h, bind_ok]
  rfl

theorem stackRep_not_mem {ns : eval.query.ways.NeedStack} {st : List Nat} (h : StackRep ns st)
    {id : Nat} (hid : id ∉ st) : StackRep ns (st.erase id) := by
  rw [List.erase_of_not_mem hid]
  exact h

/-- **`remove`** takes an id off the stack; the links keep their length. -/
theorem remove_spec {ns : eval.query.ways.NeedStack} {st : List Nat} (h : StackRep ns st)
    (id : Usize) :
    eval.query.ways.NeedStack.remove ns id ⦃ ns' => StackRep ns' (st.erase id.val) ∧
      ns'.links.val.length = ns.links.val.length ⦄ := by
  obtain ⟨hn, htop, hlen, hL⟩ := h
  unfold eval.query.ways.NeedStack.remove
  by_cases hge : id ≥ alloc.vec.Vec.len ns.links
  · simp only [hge, ↓reduceIte, spec_ok]
    have hnot : id.val ∉ st := fun hm => by
      have h1 := linksRep_lt hL hm
      have h2 : (alloc.vec.Vec.len ns.links).val = ns.links.val.length := by simp
      have h3 : (alloc.vec.Vec.len ns.links).val ≤ id.val := hge
      omega
    exact ⟨stackRep_not_mem ⟨hn, htop, hlen, hL⟩ hnot, trivial⟩
  · simp only [hge, ↓reduceIte]
    have hlt : id.val < ns.links.val.length := by
      have h2 : (alloc.vec.Vec.len ns.links).val = ns.links.val.length := by simp
      have h3 : ¬ (alloc.vec.Vec.len ns.links).val ≤ id.val := hge
      omega
    obtain ⟨o, ho⟩ : ∃ o, ns.links.val[id.val]? = some o := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [vec_index_ok ho, bind_ok]
    cases o with
    | none =>
      simp only [spec_ok]
      have hnot : id.val ∉ st := fun hm => by
        obtain ⟨lk, hl⟩ := linksRep_link hL hm
        rw [ho] at hl
        cases hl
      exact ⟨stackRep_not_mem ⟨hn, htop, hlen, hL⟩ hnot, trivial⟩
    | some l =>
      simp only
      have hm : id.val ∈ st := hL.2 _ l ho
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
      have hklt : k < st.length := (List.getElem?_eq_some_iff.mp hk).1
      obtain ⟨l0, hl0, hbelow, habove⟩ := hL.1 k _ hk
      rw [ho] at hl0
      cases hl0
      have herase : st.erase id.val = st.eraseIdx k := by
        have := hn.erase_getElem k hklt
        rwa [show st[k] = id.val from (List.getElem?_eq_some_iff.mp hk).2] at this
      rw [herase]
      have hpos : ∀ {x y : Nat} {i : Nat}, st[x]? = some i → st[y]? = some i → x = y := by
        intro x y i hx hy
        have hx' : x < st.length := (List.getElem?_eq_some_iff.mp hx).1
        exact (hn.getElem?_inj hx').mp (hx.trans hy.symm)
      -- the id above and its link
      have hA : ∀ a : Usize, l.above = some a → 0 < k ∧ st[k - 1]? = some a.val ∧
          ∃ la, ns.links.val[a.val]? = some (some la) := by
        intro a ha
        rw [ha] at habove
        unfold aboveOf at habove
        split at habove
        · cases habove
        · have hka : st[k - 1]? = some a.val := habove.symm
          obtain ⟨la, hla, -⟩ := hL.1 _ _ hka
          exact ⟨by omega, hka, la, hla⟩
      have hB : ∀ b : Usize, l.below = some b → st[k + 1]? = some b.val ∧
          ∃ lb, ns.links.val[b.val]? = some (some lb) := by
        intro b hb
        rw [hb] at hbelow
        have hkb : st[k + 1]? = some b.val := hbelow.symm
        obtain ⟨lb, hlb, -⟩ := hL.1 _ _ hkb
        exact ⟨hkb, lb, hlb⟩
      have hlen1 : 1 ≤ ns.len.val := by rw [hlen]; omega
      obtain ⟨n1, hn1, hn1v⟩ := usize_sub_ok (x := ns.len) (y := 1#usize) (by simpa using hlen1)
      -- the top after: the id below when the id taken off is the top
      have htop' : ∀ t : Option Usize, (l.above = none → t = l.below) → (l.above ≠ none → t = ns.top) →
          t.map (·.val) = (st.eraseIdx k).head? := by
        intro t h1 h2
        rw [List.head?_eq_getElem?, List.getElem?_eraseIdx]
        by_cases hk0 : k = 0
        · subst hk0
          have : l.above = none := by
            cases hab : l.above with
            | none => rfl
            | some a => obtain ⟨h0, -⟩ := hA a hab; omega
          rw [h1 this, hbelow]
          simp
        · have : l.above ≠ none := by
            intro hab
            rw [hab] at habove
            unfold aboveOf at habove
            rw [ite_eq_right hk0] at habove
            have hx : (k - 1) < st.length := by omega
            rw [List.getElem?_eq_getElem hx] at habove
            cases habove
          rw [h2 this, htop, ite_eq_left (by omega : 0 < k), List.head?_eq_getElem?]
      rcases hab : l.above with _ | a <;> rcases hbb : l.below with _ | b
      · -- the only id on the stack
        simp only [bind_ok, uncurry, vec_index_mut_ok ho, hn1, spec_ok]
        refine ⟨⟨hn.eraseIdx k, htop' _ (fun _ => by rw [hbb]) (fun h => absurd hab h), ?_, ?_⟩, ?_⟩
        · show n1.val = _
          rw [hn1v, List.length_eraseIdx, ite_eq_left hklt, hlen]
          rfl
        · refine linksRep_erase hL hn hk ho ?_ ?_ ?_ ?_
          · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hlt]
          · intro a' ha'
            rw [hab] at ha'
            cases ha'
          · intro b' hb'
            rw [hbb] at hb'
            cases hb'
          · intro j hj _ _
            simp only [alloc.vec.Vec.set_val_eq]
            exact List.getElem?_set_ne (fun e => hj e.symm)
        · simp [alloc.vec.Vec.set_val_eq]
      · -- the top, with an id below
        obtain ⟨hkb, lb, hlb⟩ := hB b hbb
        have hbid : b.val ≠ id.val := fun e => by rw [e] at hkb; have := hpos hkb hk; omega
        have hlt' : id.val < (ns.links.val.set b.val (some { below := lb.below, above := none })).length := by
          simpa using hlt
        have hidx : (alloc.vec.Vec.set ns.links b (some { below := lb.below, above := none })).val[id.val]? =
            some (some l) := by
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hbid, ho]
        simp only [bind_ok, uncurry, set_above_eq (ns := { ns with top := some b }) hlb,
          vec_index_mut_ok hidx, hn1, spec_ok]
        refine ⟨⟨hn.eraseIdx k, htop' _ (fun _ => by rw [hbb]) (fun h => absurd hab h), ?_, ?_⟩, ?_⟩
        · show n1.val = _
          rw [hn1v, List.length_eraseIdx, ite_eq_left hklt, hlen]
          rfl
        · refine linksRep_erase hL hn hk ho ?_ ?_ ?_ ?_
          · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hlt']
          · intro a' ha'
            rw [hab] at ha'
            cases ha'
          · intro b' hb'
            rw [hbb] at hb'
            cases hb'
            refine ⟨lb, hlb, ?_⟩
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (fun e => hbid e.symm),
              List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp hlb).1), hab]
          · intro j hj _ hjb
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (fun e => hj e.symm), List.getElem?_set_ne]
            intro e
            apply hjb
            rw [hbb, ← e]
            rfl
        · simp [alloc.vec.Vec.set_val_eq]
      · -- the bottom, with an id above
        obtain ⟨hk0, hka, la, hla⟩ := hA a hab
        have haid : a.val ≠ id.val := fun e => by rw [e] at hka; have := hpos hka hk; omega
        have hlt' : id.val < (ns.links.val.set a.val (some { below := none, above := la.above })).length := by
          simpa using hlt
        have hidx : (alloc.vec.Vec.set ns.links a (some { below := none, above := la.above })).val[id.val]? =
            some (some l) := by
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne haid, ho]
        simp only [bind_ok, uncurry, set_below_eq hla, vec_index_mut_ok hidx, hn1, spec_ok]
        refine ⟨⟨hn.eraseIdx k, htop' _ (fun h => by rw [hab] at h; cases h) (fun _ => rfl), ?_, ?_⟩, ?_⟩
        · show n1.val = _
          rw [hn1v, List.length_eraseIdx, ite_eq_left hklt, hlen]
          rfl
        · refine linksRep_erase hL hn hk ho ?_ ?_ ?_ ?_
          · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hlt']
          · intro a' ha'
            rw [hab] at ha'
            cases ha'
            refine ⟨la, hla, ?_⟩
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (fun e => haid e.symm),
              List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp hla).1), hbb]
          · intro b' hb'
            rw [hbb] at hb'
            cases hb'
          · intro j hj hja _
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (fun e => hj e.symm), List.getElem?_set_ne]
            intro e
            apply hja
            rw [hab, ← e]
            rfl
        · simp [alloc.vec.Vec.set_val_eq]
      · -- an id above and an id below
        obtain ⟨hk0, hka, la, hla⟩ := hA a hab
        obtain ⟨hkb, lb, hlb⟩ := hB b hbb
        have haid : a.val ≠ id.val := fun e => by rw [e] at hka; have := hpos hka hk; omega
        have hbid : b.val ≠ id.val := fun e => by rw [e] at hkb; have := hpos hkb hk; omega
        have hab' : a.val ≠ b.val := fun e => by rw [e] at hka; have := hpos hka hkb; omega
        have hlb1 : (alloc.vec.Vec.set ns.links a (some { below := some b, above := la.above })).val[b.val]? =
            some (some lb) := by
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hab', hlb]
        have hidx : (alloc.vec.Vec.set (alloc.vec.Vec.set ns.links a
            (some { below := some b, above := la.above })) b
            (some { below := lb.below, above := some a })).val[id.val]? = some (some l) := by
          rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hbid,
            List.getElem?_set_ne haid, ho]
        have e2 := set_above_eq (ns := ({ ns with links := alloc.vec.Vec.set ns.links a (some { below := some b, above := la.above }) } : eval.query.ways.NeedStack)) hlb1 (some a)
        simp only [bind_ok, uncurry, set_below_eq hla, e2, vec_index_mut_ok hidx, hn1, spec_ok]
        refine ⟨⟨hn.eraseIdx k, htop' _ (fun h => by rw [hab] at h; cases h) (fun _ => rfl), ?_, ?_⟩, ?_⟩
        · show n1.val = _
          rw [hn1v, List.length_eraseIdx, ite_eq_left hklt, hlen]
          rfl
        · have hlta := (List.getElem?_eq_some_iff.mp hla).1
          have hltb := (List.getElem?_eq_some_iff.mp hlb).1
          refine linksRep_erase hL hn hk ho ?_ ?_ ?_ ?_
          · simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_self (by simpa using hlt)]
          · intro a' ha'
            rw [hab] at ha'
            cases ha'
            refine ⟨la, hla, ?_⟩
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (fun e => haid e.symm), List.getElem?_set_ne hab'.symm,
              List.getElem?_set_self (by simpa using hlta), hbb]
          · intro b' hb'
            rw [hbb] at hb'
            cases hb'
            refine ⟨lb, hlb, ?_⟩
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (fun e => hbid e.symm),
              List.getElem?_set_self (by simpa using hltb), hab]
          · intro j hj hja hjb
            simp only [alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (fun e => hj e.symm), List.getElem?_set_ne, List.getElem?_set_ne]
            · intro e
              apply hja
              rw [hab, ← e]
              rfl
            · intro e
              apply hjb
              rw [hbb, ← e]
              rfl
        · simp [alloc.vec.Vec.set_val_eq]


/-! ## Putting an id on top -/

/-- A list without repeats of numbers below `n` has at most `n` of them. -/
theorem nodup_length_le {l : List Nat} (hn : l.Nodup) {n : Nat} (h : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have hsub : l.toFinset ⊆ Finset.range n := by
    intro i hi
    simpa using h i (List.mem_toFinset.mp hi)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hn, Finset.card_range] at this

/-- The links after an id is put on top of a stack that does not hold it. -/
theorem linksRep_push {L L' : List (Option eval.query.ways.Link)} {st : List Nat}
    (h : LinksRep L st) (hn : st.Nodup) {id : Nat} (hid : id ∉ st)
    (hself : ∃ ls : eval.query.ways.Link, L'[id]? = some (some ls) ∧
      ls.below.map (·.val) = st.head? ∧ ls.above = none)
    (ht : ∀ t, st.head? = some t → ∃ lt lt' : eval.query.ways.Link, L[t]? = some (some lt) ∧
      L'[t]? = some (some lt') ∧ lt'.below = lt.below ∧ lt'.above.map (·.val) = some id)
    (ho : ∀ j, j ≠ id → st.head? ≠ some j → L'[j]? = L[j]?) :
    LinksRep L' (id :: st) := by
  constructor
  · intro k i hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      obtain ⟨ls, hls, hb, ha⟩ := hself
      refine ⟨ls, hls, ?_, ?_⟩
      · rw [hb, List.getElem?_cons_succ, List.head?_eq_getElem?]
      · rw [ha]
        rfl
    | succ k =>
      rw [List.getElem?_cons_succ] at hk
      obtain ⟨lk, hli, hb, ha⟩ := h.1 k i hk
      cases k with
      | zero =>
        obtain ⟨lt, lt', hlt, hlt', hbe, hae⟩ := ht i (by rw [List.head?_eq_getElem?]; exact hk)
        rw [hli] at hlt
        cases hlt
        refine ⟨lt', hlt', ?_, ?_⟩
        · rw [hbe, hb, List.getElem?_cons_succ]
        · rw [hae]
          rfl
      | succ k =>
        have hne : i ≠ id := fun e => hid (e ▸ List.mem_of_getElem? hk)
        have hnh : st.head? ≠ some i := by
          rw [List.head?_eq_getElem?]
          intro e
          have hl0 : 0 < st.length := (List.getElem?_eq_some_iff.mp e).1
          have := (hn.getElem?_inj hl0).mp (e.trans hk.symm)
          omega
        refine ⟨lk, (ho i hne hnh).trans hli, ?_, ?_⟩
        · rw [hb, List.getElem?_cons_succ]
        · rw [ha]
          unfold aboveOf
          simp
  · intro i lk hi
    by_cases hii : i = id
    · rw [hii]
      exact List.mem_cons_self
    by_cases hih : st.head? = some i
    · exact List.mem_cons_of_mem _ (List.mem_of_getElem? (by rwa [List.head?_eq_getElem?] at hih))
    rw [ho i hii hih] at hi
    exact List.mem_cons_of_mem _ (h.2 i lk hi)

/-- The loop of `push` makes the links reach the id, with links that are none. -/
theorem push_loop_spec (ns : eval.query.ways.NeedStack) (id : Usize) (hid : id.val < Usize.max) :
    eval.query.ways.NeedStack.push_loop ns id ⦃ r =>
      (∃ n, r.1.val = ns.links.val ++ List.replicate n none) ∧ id.val < r.1.val.length ∧
      r.2.1 = ns.top ∧ r.2.2 = ns.len ⦄ := by
  unfold eval.query.ways.NeedStack.push_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.ways.NeedStack) => id.val + 1 - q.links.val.length)
    (inv := fun q => (∃ n, q.links.val = ns.links.val ++ List.replicate n none) ∧
      q.top = ns.top ∧ q.len = ns.len)
  · rintro q ⟨⟨n, hn⟩, htop, hlen⟩
    unfold eval.query.ways.NeedStack.push_loop.body
    have hlv : (alloc.vec.Vec.len q.links).val = q.links.val.length := by simp
    by_cases hle : alloc.vec.Vec.len q.links ≤ id
    · simp only [hle, ↓reduceIte]
      have hl : q.links.val.length ≤ id.val := by
        have : (alloc.vec.Vec.len q.links).val ≤ id.val := hle
        omega
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec q.links none (by omega))
      rw [hv, bind_ok, spec_ok]
      refine ⟨⟨⟨n + 1, ?_⟩, htop, hlen⟩, ?_⟩
      · rw [hvv, hn, List.replicate_succ', List.append_assoc]
      · show id.val + 1 - v.val.length < id.val + 1 - q.links.val.length
        rw [hvv]
        simp only [List.length_append, List.length_singleton]
        omega
    · simp only [hle, ↓reduceIte, spec_ok]
      have hl : id.val < q.links.val.length := by
        have : ¬ (alloc.vec.Vec.len q.links).val ≤ id.val := hle
        omega
      exact ⟨⟨n, hn⟩, hl, htop, hlen⟩
  · exact ⟨⟨0, by simp⟩, rfl, rfl⟩

/-- **`push`** puts an id on top of the stack, taking it off where it was below. -/
theorem push_spec {ns : eval.query.ways.NeedStack} {st : List Nat} (h : StackRep ns st) (id : Usize)
    (hid : id.val < Usize.max) :
    eval.query.ways.NeedStack.push ns id ⦃ ns' => StackRep ns' (id.val :: st.erase id.val) ⦄ := by
  unfold eval.query.ways.NeedStack.push
  refine spec_bind (remove_spec h id) ?_
  rintro ns1 ⟨⟨hn1, htop1, hlen1, hL1⟩, -⟩
  refine spec_bind (push_loop_spec ns1 id hid) ?_
  rintro ⟨v, o, i⟩ ⟨⟨n, hv⟩, hidl, ho, hi⟩
  dsimp only at hv hidl ho hi
  simp only [uncurry]
  have hnd : st.Nodup := h.1
  have hnot : id.val ∉ st.erase id.val := hnd.not_mem_erase
  -- the links padded keep the stack
  have hLv : LinksRep v.val (st.erase id.val) := by
    refine ⟨fun k j hk => ?_, fun j lk hj => ?_⟩
    · obtain ⟨lk, hlk, hb, ha⟩ := hL1.1 k j hk
      refine ⟨lk, ?_, hb, ha⟩
      rw [hv, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hlk).1, hlk]
    · rw [hv] at hj
      by_cases hjl : j < ns1.links.val.length
      · rw [List.getElem?_append_left hjl] at hj
        exact hL1.2 j lk hj
      · rw [List.getElem?_append_right (by omega)] at hj
        simp [List.getElem?_replicate] at hj
  have hroom : (st.erase id.val).length + 1 ≤ v.val.length := by
    have := nodup_length_le (l := id.val :: st.erase id.val) (List.nodup_cons.mpr ⟨hnot, hn1⟩)
      (n := v.val.length) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hidl
        · exact linksRep_lt hLv hx)
    simpa using this
  have hvmax : v.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨x, hx⟩ : ∃ x, v.val[id.val]? = some x := ⟨_, List.getElem?_eq_getElem hidl⟩
  cases ho' : o with
  | none =>
    rw [ho'] at ho
    have hst : st.erase id.val = [] := by
      rw [← ho] at htop1
      simp only [Option.map_none] at htop1
      exact List.head?_eq_none_iff.mp htop1.symm
    simp only [bind_ok]
    rw [vec_index_mut_ok hx, bind_ok]
    have hi0 : i.val = 0 := by rw [hi, hlen1, hst]; rfl
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
    simp only [hi1, bind_ok, uncurry, spec_ok]
    rw [hst]
    refine ⟨List.nodup_singleton _, rfl, by simp [hi1v, hi0], ?_⟩
    rw [hst] at hLv
    refine linksRep_push hLv List.nodup_nil (List.not_mem_nil) ⟨{ below := none, above := none }, ?_, rfl, rfl⟩
      (fun t ht => by simp at ht) (fun j hj _ => ?_)
    · simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hidl]
    · simp only [alloc.vec.Vec.set_val_eq]
      exact List.getElem?_set_ne (fun e => hj e.symm)
  | some t =>
    rw [ho'] at ho
    have hth : (st.erase id.val).head? = some t.val := by rw [← htop1, ← ho]; rfl
    have htm : t.val ∈ st.erase id.val := List.mem_of_getElem? (by
      rw [List.head?_eq_getElem?] at hth; exact hth)
    obtain ⟨lt, hlt⟩ := linksRep_link hLv htm
    have htid : t.val ≠ id.val := fun e => hnot (e ▸ htm)
    simp only
    rw [set_above_eq (ns := { links := v, top := some t, len := i }) hlt (some id), bind_ok]
    have hx' : (alloc.vec.Vec.set v t (some { below := lt.below, above := some id })).val[id.val]? =
        some x := by
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne htid, hx]
    simp only
    rw [vec_index_mut_ok hx', bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by
      have : i.val = (st.erase id.val).length := by rw [hi, hlen1]
      have h1 : (1#usize).val = 1 := rfl
      omega)
    simp only [hi1, bind_ok, uncurry, spec_ok]
    refine ⟨List.nodup_cons.mpr ⟨hnot, hn1⟩, rfl, ?_, ?_⟩
    · show i1.val = _
      rw [hi1v, hi, hlen1]
      simp
    · have hltl : t.val < v.val.length := (List.getElem?_eq_some_iff.mp hlt).1
      refine linksRep_push hLv hn1 hnot ⟨{ below := some t, above := none }, ?_, by rw [hth]; rfl, rfl⟩ ?_ ?_
      · simp only [alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_self (by simpa using hidl)]
      · intro t' ht'
        rw [hth] at ht'
        cases ht'
        refine ⟨lt, { below := lt.below, above := some id }, hlt, ?_, rfl, rfl⟩
        simp only [alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_ne (fun e => htid e.symm), List.getElem?_set_self hltl]
      · intro j hj hjt
        simp only [alloc.vec.Vec.set_val_eq]
        rw [List.getElem?_set_ne (fun e => hj e.symm), List.getElem?_set_ne]
        intro e
        apply hjt
        rw [hth, e]

end Lemma.Link.NeedStackSpec
