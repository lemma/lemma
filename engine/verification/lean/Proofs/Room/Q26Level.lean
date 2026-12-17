module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q26Mc
public import Proofs.Room.Q26Ranks
public import Proofs.Room.SpanLoop
public import Proofs.Plan.ReportsSpots
public import Proofs.Plan.Pl2Roots

/-! `plan::room` (`query_room`), the parts of `member_counts` that hold the counts by key: the keys
(`member_keys`, the first member of each label with the rank and the layer of its evidence), a count
for each key (`zero_counts`, `take_rank`, `put_layer`, `layer_counts`), the table of the counts of
the keys (`table_of`), and the least rank and layer above another (`next_rank`, `next_layer`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

/-- A key of `member_counts` stands for the first member of a label of a definition, with the rank
and the layer of its evidence. -/
structure KeyOk (k : plan.room.Key) : Prop where
  hd : k.d.val < P.definitions.length
  hmem : ∀ D, P.definitions[k.d.val]? = some D → ∃ h : k.member.val < D.members.length,
    D.member k.label.val = some D.members[k.member.val]
  hrank : k.rank.val = (A.member k.d.val k.label.val).rank
  hlayer : k.layer.val = (A.member k.d.val k.label.val).layer

/-- The keys: each stands for the first member of a label, and every label of a definition has
one. -/
def KeysOk (ks : List plan.room.Key) : Prop :=
  (∀ k ∈ ks, KeyOk P A k) ∧
    ∀ d l, ((P.definitions[d]?).bind (·.member l)).isSome → ∃ k ∈ ks, k.d.val = d ∧ k.label.val = l

/-- A count for each key stands for `F` at its definition and label. -/
def KeyRep (ks : List plan.room.Key) (v : List plan.room.Cnt) (F : Nat → Nat → Cnt) : Prop :=
  v.length = ks.length ∧
    ∀ i (h : i < v.length) (hk : i < ks.length), CntRep v[i] (F ks[i].d.val ks[i].label.val)

theorem keyRep_congr {ks : List plan.room.Key} {v : List plan.room.Cnt} {F G : Nat → Nat → Cnt}
    (h : KeyRep ks v F) (hFG : ∀ k ∈ ks, F k.d.val k.label.val = G k.d.val k.label.val) :
    KeyRep ks v G :=
  ⟨h.1, fun i hi hk => by rw [← hFG _ (List.getElem_mem hk)]; exact h.2 i hi hk⟩

/-! ## `zero_counts` -/

theorem zero_counts_spec (n : Usize) :
    plan.room.zero_counts n ⦃ r => r.val = List.replicate n.val zeroC ⦄ := by
  unfold plan.room.zero_counts plan.room.zero_counts_loop plan.room.zero_counts_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Cnt × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val zeroC)
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    by_cases hin : i < n
    · have hin' : i.val < n.val := by scalar_tac
      simp only [hin, ↓reduceIte, cnt_zero_eq, bind_ok]
      have hl : out.val.length < Usize.max := by rw [ho]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec out _ hl as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hi1, List.replicate_succ']
    · have : i.val = n.val := by scalar_tac
      simp only [hin, ↓reduceIte, spec_ok]
      rw [ho, this]
  · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩

theorem zero_counts_rep (ks : List plan.room.Key) (n : Usize) (hn : n.val = ks.length)
    (F : Nat → Nat → Cnt) (hF : ∀ k ∈ ks, F k.d.val k.label.val = Cnt.zero) :
    plan.room.zero_counts n ⦃ r => KeyRep ks r.val F ⦄ :=
  spec_mono (zero_counts_spec n) fun r hr => by
    refine ⟨by rw [hr]; simp [hn], fun i hi hk => ?_⟩
    rw [hF _ (List.getElem_mem hk)]
    simp only [hr, List.getElem_replicate]
    exact zeroC_rep

/-! ## `table_of` -/

theorem trow_set {β : Type} (t : List (alloc.vec.Vec (Usize × β))) (k : Nat)
    (x : alloc.vec.Vec (Usize × β)) (hk : k < t.length) (d : Nat) :
    trow (t.set k x) d = if d = k then x.val else trow t d := by
  unfold trow
  by_cases h : d = k
  · subst h; simp [List.getElem?_set_self hk]
  · simp [h, List.getElem?_set_ne (Ne.symm h)]

/-- Reserving member slots changes capacity only. Each row starts empty. -/
theorem member_slots_spec (defs : Slice ir.program.Definition) :
    plan.room.member_slots defs ⦃ r => r.val = List.replicate defs.val.length (alloc.vec.Vec.new _) ⦄ := by
  unfold plan.room.member_slots plan.room.member_slots_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)) × Usize) =>
      defs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ defs.val.length ∧ q.1.val = List.replicate q.2.val (alloc.vec.Vec.new _))
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    unfold plan.room.member_slots_loop.body
    by_cases hin : i < Slice.len defs
    · have hlt := (slice_len_lt defs i).mp hin
      simp only [hin, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hlt), bind_ok]
      have hl : out.val.length < Usize.max := by rw [ho]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec out _ hl as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hi1, List.replicate_succ']
      rfl
    · have he : i.val = defs.val.length := by rw [slice_len_lt] at hin; omega
      simp only [hin, ↓reduceIte, spec_ok]
      rw [ho, he]
  · exact ⟨by simp, rfl⟩

/-- `table_of`: the table of the counts of the keys stands for `F`. -/
theorem table_of_spec (keys : Slice plan.room.Key) (hk : KeysOk P A keys.val)
    (v : Slice plan.room.Cnt) (F : Nat → Nat → Cnt) (hv : KeyRep keys.val v.val F)
    (hz : ZeroOff P F) (defs : Slice ir.program.Definition) (hn : defs.val.length = P.definitions.length) :
    plan.room.table_of keys v defs ⦃ r => TabRep r.val F ∧ r.val.length = P.definitions.length ⦄ := by
  unfold plan.room.table_of
  step with member_slots_spec defs as ⟨t0, ht0⟩
  unfold plan.room.table_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)) × Usize) =>
      keys.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ keys.val.length ∧ q.1.val.length = P.definitions.length ∧
      (∀ d (h : d < q.1.val.length), (q.1.val[d]).val.length ≤ q.2.val) ∧
      ∀ d l, (∀ c, rfind (trow q.1.val d) l = some c → CntRep c (F d l)) ∧
        (rfind (trow q.1.val d) l = none → ∀ j (hj : j < q.2.val) (hjk : j < keys.val.length),
          ¬ (keys.val[j].d.val = d ∧ keys.val[j].label.val = l)))
  · rintro ⟨t, i⟩ ⟨hi, htl, hrl, hrel⟩
    dsimp only at hi htl hrl hrel ⊢
    unfold plan.room.table_of_loop.body
    by_cases hin : i < Slice.len keys
    · have hin' : i.val < keys.val.length := (slice_len_lt keys i).mp hin
      simp only [hin, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hin')]
      simp only [bind_ok]
      have hko := hk.1 _ (List.getElem_mem hin')
      have hkd : keys.val[i.val].d.val < t.val.length := by rw [htl]; exact hko.hd
      obtain ⟨row, hrow⟩ : ∃ row, t.val[keys.val[i.val].d.val]? = some row :=
        ⟨_, List.getElem?_eq_getElem hkd⟩
      rw [alloc.vec.Vec.index_mut_slice_index, vec_idx_mut _ hrow]
      simp only [bind_ok]
      have hiv : i.val < v.val.length := by rw [hv.1]; exact hin'
      rw [slice_at i (List.getElem?_eq_getElem hiv)]
      simp only [bind_ok]
      have hrowt : row = t.val[keys.val[i.val].d.val] := by
        rw [List.getElem?_eq_getElem hkd] at hrow; exact (Option.some.inj hrow).symm
      have hrowl : row.val.length < Usize.max := by
        have := hrl _ hkd
        have := keys.property
        rw [hrowt]; scalar_tac
      step with alloc.vec.Vec.push_spec row _ hrowl as ⟨r1, hr1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [alloc.vec.Vec.set_val_eq]; simp [htl], ?_, ?_, by omega⟩
      · intro d hd
        have hd' : d < t.val.length := by simpa [alloc.vec.Vec.set_val_eq] using hd
        simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
        split_ifs with hdk
        · simp only [hr1, List.length_append, List.length_cons, List.length_nil]
          have := hrl _ hkd
          rw [hrowt]; omega
        · have := hrl d hd'
          omega
      · intro d l
        rw [alloc.vec.Vec.set_val_eq, trow_set _ _ _ hkd]
        have hold := hrel d l
        by_cases hdk : d = keys.val[i.val].d.val
        · simp only [hdk, ↓reduceIte, hr1]
          have hrowd : row.val = trow t.val keys.val[i.val].d.val := by
            simp [trow, hrow]
          rw [rfind_append_one, hrowd]
          rw [hdk] at hold
          refine ⟨fun c hc => ?_, fun hc => ?_⟩
          · cases ho : rfind (trow t.val keys.val[i.val].d.val) l with
            | some y => rw [ho] at hc; exact hold.1 c (by rw [ho]; exact hc)
            | none =>
              rw [ho] at hc
              simp only at hc
              split_ifs at hc with hl
              obtain rfl := Option.some.inj hc
              rw [← hl]
              exact hv.2 i.val hiv hin'
          · cases ho : rfind (trow t.val keys.val[i.val].d.val) l with
            | some y => rw [ho] at hc; simp at hc
            | none =>
              rw [ho] at hc
              simp only at hc
              split_ifs at hc with hl
              intro j hj hjk hkj
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < i.val + 1)) with hji | hji
              · exact hold.2 ho j hji hjk ⟨hkj.1.trans hdk.symm ▸ hkj.1, hkj.2⟩
              · subst hji
                exact hl hkj.2
        · simp only [hdk, ↓reduceIte]
          refine ⟨hold.1, fun hc j hj hjk hkj => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < i.val + 1)) with hji | hji
          · exact hold.2 hc j hji hjk hkj
          · subst hji
            exact hdk hkj.1.symm
    · have hie : i.val = keys.val.length := by
        have : ¬ i.val < keys.val.length := fun h => hin ((slice_len_lt keys i).mpr h)
        omega
      simp only [hin, ↓reduceIte, spec_ok]
      refine ⟨fun d l => ?_, htl⟩
      unfold tget
      cases hr : rfind (trow t.val d) l with
      | some c => exact (hrel d l).1 c hr
      | none =>
        have hno := (hrel d l).2 hr
        rcases hz d l with hs | h0
        · obtain ⟨k, hkm, hkd, hkl⟩ := hk.2 d l hs
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hkm
          exact absurd ⟨hkd, hkl⟩ (hno j (by omega) hj)
        · rw [h0]; exact zeroC_rep
  · refine ⟨by simp, by rw [ht0]; simp [hn], fun d hd => by simp [ht0, alloc.vec.Vec.new], ?_⟩
    intro d l
    have : rfind (trow t0.val d) l = none := by
      simp [trow, ht0, rfind, alloc.vec.Vec.new, List.getElem?_replicate]
      split_ifs <;> simp
    exact ⟨fun c hc => by simp [this] at hc, fun hnone j hj => absurd hj (by simp)⟩

/-! ## `take_rank` and `put_layer` -/

/-- `take_rank`: the count of each key of the rank `rank` is its entry in `from`. -/
theorem take_rank_spec (keys : Slice plan.room.Key) (hk : KeysOk P A keys.val)
    (src : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (F : Nat → Nat → Cnt)
    (hF : TabRep src.val F) (dst : Slice plan.room.Cnt) (G : Nat → Nat → Cnt)
    (hG : KeyRep keys.val dst.val G) (rank : Usize) :
    plan.room.take_rank dst src keys rank ⦃ r => KeyRep keys.val r.val
      (fun d l => if (A.member d l).rank = rank.val then F d l else G d l) ⦄ := by
  unfold plan.room.take_rank plan.room.take_rank_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice plan.room.Cnt × Usize) => keys.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ keys.val.length ∧ q.1.val.length = keys.val.length ∧
      ∀ j (h : j < q.1.val.length) (hj : j < keys.val.length),
        (j < q.2.val → keys.val[j].rank = rank →
          CntRep q.1.val[j] (F keys.val[j].d.val keys.val[j].label.val)) ∧
        ((j < q.2.val → keys.val[j].rank ≠ rank) →
          CntRep q.1.val[j] (G keys.val[j].d.val keys.val[j].label.val)))
  · rintro ⟨o, i⟩ ⟨hi, hol, ho⟩
    dsimp only at hi hol ho ⊢
    unfold plan.room.take_rank_loop.body
    by_cases hin : i < Slice.len keys
    · have hin' : i.val < keys.val.length := (slice_len_lt keys i).mp hin
      simp only [hin, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hin')]
      simp only [bind_ok]
      by_cases hr : keys.val[i.val].rank = rank
      · simp only [hr, ↓reduceIte]
        step with lookup_spec src keys.val[i.val].d keys.val[i.val].label as ⟨c, hc⟩
        step with Slice.update_spec o i c (by
          have : o.length = o.val.length := rfl
          omega) as ⟨o1, ho1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by rw [ho1, Slice.set_val_eq]; simp [hol], ?_, by omega⟩
        intro j h hj
        subst ho1
        have hj' : j < o.val.length := by simpa using h
        simp only [Slice.set_val_eq, List.getElem_set]
        have hoj := ho j hj' hj
        by_cases hji : i.val = j
        · subst hji
          simp only [↓reduceIte]
          refine ⟨fun _ _ => by rw [hc]; exact hF _ _, fun hn => absurd hr (hn (by omega))⟩
        · simp only [hji, ↓reduceIte]
          refine ⟨fun h1 h2 => hoj.1 (by omega) h2, fun hn => hoj.2 fun h1 => hn (by omega)⟩
      · simp only [hr, ↓reduceIte, bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, hol, ?_, by omega⟩
        intro j h hj
        have hoj := ho j h hj
        by_cases hji : j = i.val
        · subst hji
          exact ⟨fun _ h2 => absurd h2 hr, fun _ => hoj.2 fun h1 => absurd h1 (by omega)⟩
        · exact ⟨fun h1 h2 => hoj.1 (by omega) h2, fun hn => hoj.2 fun h1 => hn (by omega)⟩
    · have hie : i.val = keys.val.length := by
        have : ¬ i.val < keys.val.length := fun h => hin ((slice_len_lt keys i).mpr h)
        omega
      simp only [hin, ↓reduceIte, spec_ok]
      refine ⟨hol, fun j h hj => ?_⟩
      have hoj := ho j h hj
      have hko := hk.1 _ (List.getElem_mem hj)
      have hiff : keys.val[j].rank = rank ↔
          (A.member keys.val[j].d.val keys.val[j].label.val).rank = rank.val := by
        rw [← hko.hrank]; exact ⟨fun h => by rw [h], fun h => by scalar_tac⟩
      by_cases hh : keys.val[j].rank = rank
      · simp only [hiff.mp hh, ↓reduceIte]
        exact hoj.1 (by omega) hh
      · simp only [(not_congr hiff).mp hh, ↓reduceIte]
        exact hoj.2 fun _ => hh
  · refine ⟨by simp, hG.1, fun j h hj => ⟨fun h1 => absurd h1 (by simp), fun _ => hG.2 j h hj⟩⟩

/-- The key at `j` is of the rank `rank` and the layer `layer`. -/
def AtRL (ks : List plan.room.Key) (rank layer : Usize) (j : Nat) (hj : j < ks.length) : Prop :=
  ks[j].rank = rank ∧ ks[j].layer = layer

theorem update_rep (o : Slice plan.room.Cnt) (i : Usize) (c : plan.room.Cnt) (j : Nat)
    (h : j < (o.set i c).val.length) :
    (o.set i c).val[j] = if i.val = j then c else o.val[j]'(by simpa using h) := by
  simp only [Slice.set_val_eq, List.getElem_set]

/-- `put_layer`: the counts in `low` and `cur` of each key of the rank and the layer are those of
`vals`. -/
theorem put_layer_spec (keys : Slice plan.room.Key) (hk : KeysOk P A keys.val)
    (vals : Slice plan.room.Cnt) (V : Nat → Nat → Cnt) (hV : KeyRep keys.val vals.val V)
    (low cur : Slice plan.room.Cnt) (Lo Cu : Nat → Nat → Cnt) (hLo : KeyRep keys.val low.val Lo)
    (hCu : KeyRep keys.val cur.val Cu) (rank layer : Usize) :
    plan.room.put_layer low cur vals keys rank layer ⦃ r =>
      KeyRep keys.val r.1.val (fun d l => if (A.member d l).rank = rank.val ∧
        (A.member d l).layer = layer.val then V d l else Lo d l) ∧
      KeyRep keys.val r.2.val (fun d l => if (A.member d l).rank = rank.val ∧
        (A.member d l).layer = layer.val then V d l else Cu d l) ⦄ := by
  unfold plan.room.put_layer plan.room.put_layer_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice plan.room.Cnt × Slice plan.room.Cnt × Usize) =>
      keys.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ keys.val.length ∧ q.1.val.length = keys.val.length ∧
      q.2.1.val.length = keys.val.length ∧
      ∀ j (h1 : j < q.1.val.length) (h2 : j < q.2.1.val.length) (hj : j < keys.val.length),
        (j < q.2.2.val → AtRL keys.val rank layer j hj →
          CntRep q.1.val[j] (V keys.val[j].d.val keys.val[j].label.val) ∧
          CntRep q.2.1.val[j] (V keys.val[j].d.val keys.val[j].label.val)) ∧
        ((j < q.2.2.val → ¬ AtRL keys.val rank layer j hj) →
          CntRep q.1.val[j] (Lo keys.val[j].d.val keys.val[j].label.val) ∧
          CntRep q.2.1.val[j] (Cu keys.val[j].d.val keys.val[j].label.val)))
  · rintro ⟨lo, cu, i⟩ ⟨hi, hll, hcl, ho⟩
    dsimp only at hi hll hcl ho ⊢
    unfold plan.room.put_layer_loop.body
    by_cases hin : i < Slice.len keys
    · have hin' : i.val < keys.val.length := (slice_len_lt keys i).mp hin
      simp only [hin, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hin')]
      simp only [bind_ok]
      by_cases hat : AtRL keys.val rank layer i.val hin'
      · simp only [hat.1, hat.2, ↓reduceIte]
        have hiv : i.val < vals.val.length := by rw [hV.1]; exact hin'
        rw [slice_at i (List.getElem?_eq_getElem hiv)]
        simp only [bind_ok]
        step with Slice.update_spec lo i vals.val[i.val] (by
          have : lo.length = lo.val.length := rfl
          omega) as ⟨l1, hl1⟩
        step with Slice.update_spec cu i vals.val[i.val] (by
          have : cu.length = cu.val.length := rfl
          omega) as ⟨c1, hc1⟩
        step as ⟨i1, hi1⟩
        subst hl1 hc1
        refine ⟨by omega, by simp [hll], by simp [hcl], ?_, by omega⟩
        intro j h1 h2 hj
        rw [update_rep, update_rep]
        have hoj := ho j (by simpa using h1) (by simpa using h2) hj
        by_cases hji : i.val = j
        · subst hji
          simp only [↓reduceIte]
          have hv := hV.2 i.val hiv hin'
          exact ⟨fun _ _ => ⟨hv, hv⟩, fun hn => absurd hat (hn (by omega))⟩
        · simp only [hji, ↓reduceIte]
          exact ⟨fun h1 h2 => hoj.1 (by omega) h2, fun hn => hoj.2 fun h1 => hn (by omega)⟩
      · have hne : ¬ (keys.val[i.val].rank = rank ∧ keys.val[i.val].layer = layer) := hat
        by_cases hr : keys.val[i.val].rank = rank
        · have hl : ¬ keys.val[i.val].layer = layer := fun h => hne ⟨hr, h⟩
          simp only [hr, hl, ↓reduceIte, bind_ok]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, hll, hcl, ?_, by omega⟩
          intro j h1 h2 hj
          have hoj := ho j h1 h2 hj
          by_cases hji : j = i.val
          · subst hji
            exact ⟨fun _ h => absurd h hat, fun _ => hoj.2 fun h => absurd h (by omega)⟩
          · exact ⟨fun h1 h2 => hoj.1 (by omega) h2, fun hn => hoj.2 fun h1 => hn (by omega)⟩
        · simp only [hr, ↓reduceIte, bind_ok]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, hll, hcl, ?_, by omega⟩
          intro j h1 h2 hj
          have hoj := ho j h1 h2 hj
          by_cases hji : j = i.val
          · subst hji
            exact ⟨fun _ h => absurd h hat, fun _ => hoj.2 fun h => absurd h (by omega)⟩
          · exact ⟨fun h1 h2 => hoj.1 (by omega) h2, fun hn => hoj.2 fun h1 => hn (by omega)⟩
    · have hie : i.val = keys.val.length := by
        have : ¬ i.val < keys.val.length := fun h => hin ((slice_len_lt keys i).mpr h)
        omega
      simp only [hin, ↓reduceIte, spec_ok]
      have key_iff : ∀ j (hj : j < keys.val.length), AtRL keys.val rank layer j hj ↔
          ((A.member keys.val[j].d.val keys.val[j].label.val).rank = rank.val ∧
            (A.member keys.val[j].d.val keys.val[j].label.val).layer = layer.val) := by
        intro j hj
        have hko := hk.1 _ (List.getElem_mem hj)
        unfold AtRL
        rw [← hko.hrank, ← hko.hlayer]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩
        · rintro ⟨h1, h2⟩; exact ⟨by scalar_tac, by scalar_tac⟩
      refine ⟨⟨hll, fun j h hj => ?_⟩, ⟨hcl, fun j h hj => ?_⟩⟩
      · have hoj := ho j h (by omega) hj
        by_cases hh : AtRL keys.val rank layer j hj
        · simp only [(key_iff j hj).mp hh, and_self, ↓reduceIte]
          exact (hoj.1 (by omega) hh).1
        · simp only [show ¬ _ from fun h => hh ((key_iff j hj).mpr h), ↓reduceIte]
          exact (hoj.2 fun _ => hh).1
      · have hoj := ho j (by omega) h hj
        by_cases hh : AtRL keys.val rank layer j hj
        · simp only [(key_iff j hj).mp hh, and_self, ↓reduceIte]
          exact (hoj.1 (by omega) hh).2
        · simp only [show ¬ _ from fun h => hh ((key_iff j hj).mpr h), ↓reduceIte]
          exact (hoj.2 fun _ => hh).2
  · refine ⟨by simp, hLo.1, hCu.1, fun j h1 h2 hj => ⟨fun h => absurd h (by simp),
      fun _ => ⟨hLo.2 j h1 hj, hCu.2 j h2 hj⟩⟩⟩

/-! ## `next_rank` and `next_layer` -/

/-- One step of the search of the least value of the keys with a property: the value `x` of a key
with it (`q`) is taken when there is none yet or it is below the best. -/
def lstep (q : Bool) (x : Usize) (found : Bool) (best : Usize) : Bool × Usize :=
  if q then (if found then (if x < best then (true, x) else (found, best)) else (true, x))
  else (found, best)

/-- The search over the first `i` keys: `best` is the least value `f` of a key with the property
`Q`, when `found`; no key has it otherwise. -/
def Least (ks : List plan.room.Key) (Q : plan.room.Key → Prop) (f : plan.room.Key → Nat) (i : Nat)
    (found : Bool) (best : Nat) : Prop :=
  (found = true → (∃ j < i, ∃ h : j < ks.length, Q ks[j] ∧ f ks[j] = best) ∧
    ∀ j < i, ∀ h : j < ks.length, Q ks[j] → best ≤ f ks[j]) ∧
  (found = false → ∀ j < i, ∀ h : j < ks.length, ¬ Q ks[j])

theorem least_zero (ks : List plan.room.Key) (Q : plan.room.Key → Prop) (f : plan.room.Key → Nat) :
    Least ks Q f 0 false 0 :=
  ⟨fun h => (by cases h), fun _ j hj => absurd hj (by omega)⟩

theorem least_step (ks : List plan.room.Key) (Q : plan.room.Key → Prop) [DecidablePred Q]
    (f : plan.room.Key → Nat) (i : Nat) (hi : i < ks.length) (found : Bool) (best : Usize)
    (h : Least ks Q f i found best.val) (x : Usize) (hx : x.val = f ks[i]) :
    Least ks Q f (i + 1) (lstep (decide (Q ks[i])) x found best).1
      (lstep (decide (Q ks[i])) x found best).2.val := by
  obtain ⟨h1, h2⟩ := h
  unfold lstep
  by_cases hq : Q ks[i]
  · simp only [hq, decide_true, ↓reduceIte]
    cases found
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hn := h2 rfl
      refine ⟨fun _ => ⟨⟨i, by omega, hi, hq, hx.symm⟩, fun j hj hjl hqj => ?_⟩, fun h => by cases h⟩
      by_cases hji : j = i
      · subst hji; omega
      · exact absurd hqj (hn j (by omega) hjl)
    · simp only [↓reduceIte]
      obtain ⟨⟨j0, hj0, hj0l, hq0, hf0⟩, hle⟩ := h1 rfl
      by_cases hlt : x < best
      · have hlt' : x.val < best.val := by scalar_tac
        simp only [hlt, ↓reduceIte]
        refine ⟨fun _ => ⟨⟨i, by omega, hi, hq, hx.symm⟩, fun j hj hjl hqj => ?_⟩, fun h => by cases h⟩
        by_cases hji : j = i
        · subst hji; omega
        · have := hle j (by omega) hjl hqj; omega
      · have hge : best.val ≤ x.val := by scalar_tac
        simp only [hlt, ↓reduceIte]
        refine ⟨fun _ => ⟨⟨j0, by omega, hj0l, hq0, hf0⟩, fun j hj hjl hqj => ?_⟩, fun h => by cases h⟩
        by_cases hji : j = i
        · subst hji; omega
        · exact hle j (by omega) hjl hqj
  · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hf => ?_, fun hf j hj hjl => ?_⟩
    · obtain ⟨⟨j0, hj0, hj0l, hq0, hf0⟩, hle⟩ := h1 hf
      refine ⟨⟨j0, by omega, hj0l, hq0, hf0⟩, fun j hj hjl hqj => ?_⟩
      by_cases hji : j = i
      · subst hji; exact absurd hqj hq
      · exact hle j (by omega) hjl hqj
    · by_cases hji : j = i
      · subst hji; exact hq
      · exact h2 hf j (by omega) hjl

/-- The result of a search over all the keys. -/
def LeastOf (ks : List plan.room.Key) (Q : plan.room.Key → Prop) (f : plan.room.Key → Nat)
    (r : Bool × Usize) : Prop :=
  (r.1 = true → (∃ k ∈ ks, Q k ∧ f k = r.2.val) ∧ ∀ k ∈ ks, Q k → r.2.val ≤ f k) ∧
  (r.1 = false → ∀ k ∈ ks, ¬ Q k)

theorem leastOf_of (ks : List plan.room.Key) (Q : plan.room.Key → Prop) (f : plan.room.Key → Nat)
    (r : Bool × Usize) (h : Least ks Q f ks.length r.1 r.2.val) : LeastOf ks Q f r := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hf => ?_, fun hf k hk => ?_⟩
  · obtain ⟨⟨j, -, hj, hq, he⟩, hle⟩ := h1 hf
    refine ⟨⟨ks[j], List.getElem_mem hj, hq, he⟩, fun k hk hqk => ?_⟩
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hk
    exact hle j' hj' hj' hqk
  · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hk
    exact h2 hf j' hj' hj'

/-- `next_rank`: the least rank of a key above `last` (of any rank when `first`). -/
theorem next_rank_spec (keys : Slice plan.room.Key) (last : Usize) (first : Bool) :
    plan.room.next_rank keys last first ⦃ r =>
      LeastOf keys.val (fun k => first = true ∨ last.val < k.rank.val) (fun k => k.rank.val) r ⦄ := by
  unfold plan.room.next_rank plan.room.next_rank_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize × Usize) => keys.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ keys.val.length ∧
      Least keys.val (fun k => first = true ∨ last.val < k.rank.val) (fun k => k.rank.val)
        q.2.2.val q.1 q.2.1.val)
  · rintro ⟨found, best, i⟩ ⟨hi, hl⟩
    dsimp only at hi hl ⊢
    unfold plan.room.next_rank_loop.body
    by_cases hin : i < Slice.len keys
    · have hin' : i.val < keys.val.length := (slice_len_lt keys i).mp hin
      simp only [hin, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hin')]
      simp only [bind_ok]
      have hb : (if first then (if found then (if keys.val[i.val].rank < best then
            ok (true, keys.val[i.val].rank) else ok (found, best)) else ok (true, keys.val[i.val].rank))
          else if last < keys.val[i.val].rank then (if found then (if keys.val[i.val].rank < best then
            ok (true, keys.val[i.val].rank) else ok (found, best)) else ok (true, keys.val[i.val].rank))
          else ok (found, best)) =
          (ok (lstep (decide (first = true ∨ last.val < keys.val[i.val].rank.val))
            keys.val[i.val].rank found best) : Result (Bool × Usize)) := by
        unfold lstep
        have hc : (last < keys.val[i.val].rank) ↔ last.val < keys.val[i.val].rank.val := by
          constructor <;> intro h <;> scalar_tac
        by_cases h1 : first = true <;> by_cases h2 : last < keys.val[i.val].rank <;>
          simp [h1, h2, hc.mp, (not_congr hc).mp, apply_ite ok]
      rw [hb]
      have hst := least_step keys.val _ _ i.val hin' found best hl _ rfl
      generalize lstep _ _ found best = res at hst ⊢
      obtain ⟨f1, b1⟩ := res
      simp only [bind_ok]
      have hi1 : i.val + 1 ≤ Usize.max := by have := keys.property; scalar_tac
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi2]
      exact hst
    · have hie : i.val = keys.val.length := by
        have : ¬ i.val < keys.val.length := fun h => hin ((slice_len_lt keys i).mpr h)
        omega
      simp only [hin, ↓reduceIte, spec_ok]
      rw [hie] at hl
      exact leastOf_of keys.val _ _ (found, best) hl
  · exact ⟨by simp, least_zero _ _ _⟩

/-- `next_layer`: the least layer of a key of the rank `rank` above `last` (of any layer when
`first`). -/
theorem next_layer_spec (keys : Slice plan.room.Key) (rank last : Usize) (first : Bool) :
    plan.room.next_layer keys rank last first ⦃ r =>
      LeastOf keys.val (fun k => k.rank = rank ∧ (first = true ∨ last.val < k.layer.val))
        (fun k => k.layer.val) r ⦄ := by
  unfold plan.room.next_layer plan.room.next_layer_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize × Usize) => keys.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ keys.val.length ∧
      Least keys.val (fun k => k.rank = rank ∧ (first = true ∨ last.val < k.layer.val))
        (fun k => k.layer.val) q.2.2.val q.1 q.2.1.val)
  · rintro ⟨found, best, i⟩ ⟨hi, hl⟩
    dsimp only at hi hl ⊢
    unfold plan.room.next_layer_loop.body
    by_cases hin : i < Slice.len keys
    · have hin' : i.val < keys.val.length := (slice_len_lt keys i).mp hin
      simp only [hin, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hin')]
      simp only [bind_ok]
      have hb : (if keys.val[i.val].rank = rank then (if first then (if found then
            (if keys.val[i.val].layer < best then ok (true, keys.val[i.val].layer) else ok (found, best))
            else ok (true, keys.val[i.val].layer))
          else if last < keys.val[i.val].layer then (if found then
            (if keys.val[i.val].layer < best then ok (true, keys.val[i.val].layer) else ok (found, best))
            else ok (true, keys.val[i.val].layer))
          else ok (found, best)) else ok (found, best)) =
          (ok (lstep (decide (keys.val[i.val].rank = rank ∧
            (first = true ∨ last.val < keys.val[i.val].layer.val)))
            keys.val[i.val].layer found best) : Result (Bool × Usize)) := by
        unfold lstep
        have hc : (last < keys.val[i.val].layer) ↔ last.val < keys.val[i.val].layer.val := by
          constructor <;> intro h <;> scalar_tac
        by_cases h0 : keys.val[i.val].rank = rank <;> by_cases h1 : first = true <;>
          by_cases h2 : last < keys.val[i.val].layer <;>
          simp [h0, h1, h2, hc.mp, (not_congr hc).mp, apply_ite ok]
      rw [hb]
      have hst := least_step keys.val _ _ i.val hin' found best hl _ rfl
      generalize lstep _ _ found best = res at hst ⊢
      obtain ⟨f1, b1⟩ := res
      simp only [bind_ok]
      have hi1 : i.val + 1 ≤ Usize.max := by have := keys.property; scalar_tac
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi2]
      exact hst
    · have hie : i.val = keys.val.length := by
        have : ¬ i.val < keys.val.length := fun h => hin ((slice_len_lt keys i).mpr h)
        omega
      simp only [hin, ↓reduceIte, spec_ok]
      rw [hie] at hl
      exact leastOf_of keys.val _ _ (found, best) hl
  · exact ⟨by simp, least_zero _ _ _⟩

/-! ## `member_keys` -/

theorem key_member_mem {D : Definition} {l : Nat} {m : MemberDecl}
    (h : D.member l = some m) : m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The loop over the members of `d` in `member_keys`. -/
theorem member_keys_inner_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A)
    (members evidence : eval.table.KeyTable)
    (ht : KeyTableRep members (onTwo (memberAt rp)))
    (he : KeyTableRep evidence (onTwo (memberAnnAt ra)))
    (d : Usize) (D : Definition) (hD : P.definitions[d.val]? = some D)
    (out : alloc.vec.Vec plan.room.Key) (hout : ∀ k ∈ out.val, KeyOk P A k)
    (hlen : out.val.length ≤ RoomUnit.memBefore P d.val) :
    plan.room.member_keys_loop0_loop0 rp.definitions ra members evidence out d 0#usize
      ⦃ r => (∀ k ∈ r.val, KeyOk P A k) ∧ r.val.length ≤ RoomUnit.memBefore P d.val + D.members.length ∧
        (∀ k ∈ out.val, k ∈ r.val) ∧
        ∀ l, (D.member l).isSome → ∃ k ∈ r.val, k.d.val = d.val ∧ k.label.val = l ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hpd : d.val < P.definitions.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hD; cases hD
  have hnd : P.definitions.length < nameLimit := hrep.2.2.1.1
  have hplt : d.val < nameLimit := by omega
  have hDm : D.members.length < nameLimit :=
    (hrep.2.2.1.2.2.2.1 D (List.mem_of_getElem? hD)).1
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hin.1 ⟨rfl, hplt⟩ hD
  have hml : rd.members.val.length = D.members.length := hdr.1.length_eq
  unfold plan.room.member_keys_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Key × Usize) => D.members.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.members.length ∧ (∀ k ∈ q.1.val, KeyOk P A k) ∧
      q.1.val.length ≤ RoomUnit.memBefore P d.val + q.2.val ∧ (∀ k ∈ out.val, k ∈ q.1.val) ∧
      ∀ j (hj : j < q.2.val) (hjm : j < D.members.length),
        D.members.findIdx? (fun y => decide (y.label = D.members[j].label)) = some j →
        ∃ k ∈ q.1.val, k.d.val = d.val ∧ k.label.val = D.members[j].label)
  · rintro ⟨o, i⟩ ⟨hi, hok, hl, hsub, hall⟩
    dsimp only at hi hok hl hsub hall ⊢
    unfold plan.room.member_keys_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    by_cases hlt : i < alloc.vec.Vec.len rd.members
    · have hlt' : i.val < D.members.length := by
        have := (vec_len_lt _ i).mp hlt; omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨rm, hrm, hmrep⟩ := PremMember_of_rep hdr (List.getElem?_eq_getElem hlt')
      rw [vec_idx i hrm]
      simp only [bind_ok]
      step with is_first_member_spec ht d i rm.label D.members[i.val].label hrd hdr hmrep.1.1
        as ⟨b, hb⟩
      have hi1 : i.val + 1 ≤ Usize.max := by have := rd.members.property; scalar_tac
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i3, hi3⟩
        refine ⟨by omega, hok, by omega, hsub, fun j hj hjm hf => ?_, by omega⟩
        by_cases hji : j = i.val
        · subst hji
          have := hb.mpr hf
          cases this
        · exact hall j (by omega) hjm hf
      · simp only [↓reduceIte]
        rw [root_annotation_eq he]
        have hmem : D.members[i.val] ∈ D.members := List.getElem_mem hlt'
        step with PremMemberAnn_rep hin.2.2.1 d rm.label d.val D D.members[i.val] ⟨rfl, hplt⟩ hD
          hmem hmrep.1 as ⟨a, ha⟩
        obtain ⟨r1, hr1, hr1v⟩ := AnnRefRep.rank ha
        obtain ⟨y1, hy1, hy1v⟩ := AnnRefRep.layer ha
        rw [hr1, hy1]
        simp only [bind_ok]
        have hpush : o.val.length < Usize.max := by
          have hb := RoomUnit.memberPrefix_room P hin.1 hin.2.2.2.2.2.2.members (d.val + 1)
          unfold RoomUnit.memBefore at hb hl
          rw [TableSpec.sum_take_succ _ _ hD] at hb
          omega
        step with alloc.vec.Vec.push_spec o _ hpush as ⟨o1, ho1⟩
        step as ⟨i3, hi3⟩
        have hlab : rm.label.val = D.members[i.val].label := hmrep.1.1
        have hfirst := hb.mp rfl
        have hfind : D.member rm.label.val = some D.members[i.val] := by
          unfold Definition.member
          rw [hlab]
          exact (RoomSpan.find?_iff_findIdx? _ D.members _).mpr ⟨i.val, hfirst,
            List.getElem?_eq_getElem hlt'⟩
        have hnew : KeyOk P A ⟨r1, y1, d, i, rm.label⟩ :=
          { hd := hpd
            hmem := fun D' hD' => by
              rw [hD] at hD'; cases hD'
              exact ⟨hlt', hfind⟩
            hrank := by rw [hr1v, hlab]
            hlayer := by rw [hy1v, hlab] }
        rw [ho1]
        refine ⟨by omega, fun k hk => ?_, by simp; omega, fun k hk => by simp [hsub k hk],
          fun j hj hjm hf => ?_, by omega⟩
        · simp only [List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | rfl
          · exact hok k hk
          · exact hnew
        · by_cases hji : j = i.val
          · subst hji
            exact ⟨⟨r1, y1, d, i, rm.label⟩, by simp, rfl, hlab⟩
          · obtain ⟨k, hk, h1, h2⟩ := hall j (by omega) hjm hf
            exact ⟨k, by simp [hk], h1, h2⟩
    · have hge : i.val = D.members.length := by
        have : ¬ i.val < rd.members.val.length := fun h => hlt ((vec_len_lt _ i).mpr h)
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨hok, by omega, hsub, fun l hl' => ?_⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hl'
      have hm2 := key_member_mem hm
      unfold Definition.member at hm
      obtain ⟨j, hj, hjm⟩ := (RoomSpan.find?_iff_findIdx? _ D.members m).mp hm
      have hjl : j < D.members.length := (List.getElem?_eq_some_iff.mp hjm).1
      have hjv : D.members[j] = m := (List.getElem?_eq_some_iff.mp hjm).2
      have hf : D.members.findIdx? (fun y => decide (y.label = D.members[j].label)) = some j := by
        rw [hjv, hm2.2]; exact hj
      obtain ⟨k, hk, h1, h2⟩ := hall j (by omega) hjl hf
      exact ⟨k, hk, h1, by rw [h2, hjv, hm2.2]⟩
  · exact ⟨by simp, hout, by simp; omega, fun _ h => h, fun j hj => absurd hj (by simp)⟩

/-- `member_keys`: a key for the first member of each label of each definition. -/
theorem member_keys_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) :
    plan.room.member_keys rp ra ⦃ r => KeysOk P A r.val ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hnd : P.definitions.length < nameLimit := hrep.2.2.1.1
  have hdl : rp.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  unfold plan.room.member_keys
  step with TableSpec.member_table_spec rp hin.2.2.2.2.2.2.members as ⟨members, ht⟩
  step with TableSpec.member_ann_table_spec ra hin.2.2.2.2.2.2.annotations
    as ⟨evidence, he⟩
  unfold plan.room.member_keys_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.room.Key × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.2.val ≤ P.definitions.length ∧ (∀ k ∈ q.1.val, KeyOk P A k) ∧
      q.1.val.length ≤ RoomUnit.memBefore P q.2.val ∧
      ∀ dd < q.2.val, ∀ l, ((P.definitions[dd]?).bind (·.member l)).isSome →
        ∃ k ∈ q.1.val, k.d.val = dd ∧ k.label.val = l)
  · rintro ⟨o, d⟩ ⟨hd, hok, hl, hall⟩
    dsimp only at hd hok hl hall ⊢
    unfold plan.room.member_keys_loop0.body
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · have hlt' : d.val < P.definitions.length := by
        have := (vec_len_lt _ d).mp hlt; omega
      simp only [hlt, ↓reduceIte]
      obtain ⟨D, hD⟩ : ∃ D, P.definitions[d.val]? = some D :=
        ⟨P.definitions[d.val], List.getElem?_eq_getElem hlt'⟩
      have hDm : D.members.length < nameLimit :=
        (hrep.2.2.1.2.2.2.1 D (List.mem_of_getElem? hD)).1
      apply spec_bind (member_keys_inner_spec P A rp ra hin members evidence ht he d D hD o hok hl)
      rintro o1 ⟨hok1, hl1, hsub1, hnew1⟩
      have hd1 : d.val + 1 ≤ Usize.max := by have := rp.definitions.property; scalar_tac
      step as ⟨d1, hd1'⟩
      refine ⟨by omega, hok1, ?_, fun dd hdd l hs => ?_, by omega⟩
      · unfold RoomUnit.memBefore at hl1 ⊢
        rw [hd1', TableSpec.sum_take_succ _ _ hD]
        exact hl1
      · by_cases hdd' : dd < d.val
        · obtain ⟨k, hk, h1, h2⟩ := hall dd hdd' l hs
          exact ⟨k, hsub1 k hk, h1, h2⟩
        · have : dd = d.val := by omega
          subst this
          rw [hD] at hs
          exact hnew1 l hs
    · have hge : d.val = P.definitions.length := by
        have : ¬ d.val < rp.definitions.val.length := fun h => hlt ((vec_len_lt _ d).mpr h)
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨hok, fun dd l hs => ?_⟩
      have hdd : dd < P.definitions.length := by
        by_contra h
        rw [List.getElem?_eq_none (by omega)] at hs
        simp at hs
      exact hall dd (by omega) l hs
  · exact ⟨by simp, fun k hk => by simp at hk, by simp, fun dd hdd => absurd hdd (by simp)⟩

/-! ## `layer_counts` -/

/-- The counts of a layer: `levelF` for the members of the rank `R` and the layer `L`, zero for
the others. -/
noncomputable def layerF (Lo Ro Ar : Nat → Nat → Cnt) (R L : Nat) (d l : Nat) : Cnt :=
  if (A.member d l).rank = R ∧ (A.member d l).layer = L then levelF P A N Lo Ro Ar d l
  else Cnt.zero

/-- `layer_counts`: the count of each key of the rank `ranks[q]` and the layer `layer` in the
environment of the tables `low`, `row` and the arguments `args[q]`, zero for every other key. -/
theorem layer_counts_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (r : plan.room.Round) (hp : r.program = rp)
    (ha : r.annotations = ra) (hrows : r.rows.val = cl N) (hk : KeysOk P A r.keys.val)
    (q : Usize) (hq : q.val < r.ranks.val.length) (hqa : q.val < r.args.val.length)
    (layer : Usize) (low row : Slice (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (Lo Ro Ar : Nat → Nat → Cnt) (hlow : TabRep low.val Lo) (hrow : TabRep row.val Ro)
    (harg : ∀ d < P.definitions.length, ∀ l, CntRep (tget (r.args.val[q.val]).val d l) (Ar d l))
    (hzl : ZeroOff P Lo) (hzr : ZeroOff P Ro) :
    plan.room.layer_counts r q layer low row ⦃ v =>
      KeyRep r.keys.val v.val (layerF P A N Lo Ro Ar r.ranks.val[q.val].val layer.val) ⦄ := by
  have hrep : Walkable P := hin.2.2.2.2.1
  have hnd : P.definitions.length < nameLimit := hrep.2.2.1.1
  obtain ⟨rp0, ra0, rows0, keys, ranks, args, fin⟩ := r
  dsimp only at hp ha hrows hk hq hqa harg ⊢
  subst rp ra
  unfold plan.room.layer_counts plan.room.layer_counts_loop alloc.vec.Vec.with_capacity
  dsimp only
  apply loop.spec_decr_nat
    (measure := fun (s : ir.program.Program × alloc.vec.Vec plan.room.Cnt × Usize) =>
      keys.val.length - s.2.2.val)
    (inv := fun s => s.1 = rp0 ∧ s.2.2.val ≤ keys.val.length ∧ s.2.1.val.length = s.2.2.val ∧
      ∀ j (h1 : j < s.2.1.val.length) (hj : j < keys.val.length),
        CntRep s.2.1.val[j] (layerF P A N Lo Ro Ar ranks.val[q.val].val layer.val
          keys.val[j].d.val keys.val[j].label.val))
  · rintro ⟨pp, out, i⟩ ⟨hpp, hi, hl, hrel⟩
    dsimp only at hpp hi hl hrel ⊢
    subst pp
    unfold plan.room.layer_counts_loop.body
    by_cases hin' : i < Slice.len keys
    · have hik : i.val < keys.val.length := (slice_len_lt keys i).mp hin'
      simp only [hin', ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hik), slice_at q (List.getElem?_eq_getElem hq)]
      simp only [bind_ok]
      have hko := hk.1 _ (List.getElem_mem hik)
      have hpush : out.val.length < Usize.max := by have := keys.property; scalar_tac
      have hi1 : i.val + 1 ≤ Usize.max := by have := keys.property; scalar_tac
      have hiff : (keys.val[i.val].rank = ranks.val[q.val] ∧ keys.val[i.val].layer = layer) ↔
          ((A.member keys.val[i.val].d.val keys.val[i.val].label.val).rank = ranks.val[q.val].val ∧
            (A.member keys.val[i.val].d.val keys.val[i.val].label.val).layer = layer.val) := by
        rw [← hko.hrank, ← hko.hlayer]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], by rw [h2]⟩
        · rintro ⟨h1, h2⟩; exact ⟨by scalar_tac, by scalar_tac⟩
      by_cases hat : keys.val[i.val].rank = ranks.val[q.val] ∧ keys.val[i.val].layer = layer
      · simp only [hat.1, hat.2, ↓reduceIte]
        rw [slice_at q (List.getElem?_eq_getElem hqa)]
        simp only [bind_ok, alloc.vec.Vec.index_slice_index]
        have hdl : keys.val[i.val].d.val < P.definitions.length := hko.hd
        have hplt : keys.val[i.val].d.val < nameLimit := by omega
        obtain ⟨D, hD⟩ : ∃ D, P.definitions[keys.val[i.val].d.val]? = some D :=
          ⟨P.definitions[keys.val[i.val].d.val], List.getElem?_eq_getElem hdl⟩
        obtain ⟨hmi, hmD⟩ := hko.hmem D hD
        obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hin.1 ⟨rfl, hplt⟩ hD
        obtain ⟨rm, hrm, hmrep⟩ := PremMember_of_rep hdr (List.getElem?_eq_getElem hmi)
        rw [vec_idx keys.val[i.val].d hrd]
        simp only [bind_ok]
        rw [vec_idx keys.val[i.val].member hrm]
        simp only [bind_ok]
        have hmm := key_member_mem hmD
        have hmem : D.members[keys.val[i.val].member.val] ∈ D.members := hmm.1
        step with PremMemberAnn_rep hin.2.2.1 keys.val[i.val].d keys.val[i.val].label keys.val[i.val].d.val D D.members[keys.val[i.val].member.val]
          ⟨rfl, hplt⟩ hD hmem ⟨hmm.2.symm, hmrep.1.2⟩ as ⟨a, ha⟩
        have henv : EnvRep rp0 ra0 P N ⟨rp0, ra0, rows0, keys.val[i.val].d, low, row,
            alloc.vec.Vec.deref args.val[q.val]⟩ (levelEnv Lo Ro Ar keys.val[i.val].d.val) :=
          ⟨rfl, rfl, hrows, rfl, by simp only [levelEnv]; omega, hlow, hrow,
            fun l => by simp only [levelEnv, deref_val]; exact harg keys.val[i.val].d.val hdl l, fun dd l => by
              rcases hzl dd l with h | h
              · exact Or.inl h
              · rcases hzr dd l with h' | h'
                · exact Or.inl h'
                · exact Or.inr ⟨h, h'⟩⟩
        step with count_of_spec rp0 ra0 P A N hin rows0 keys.val[i.val].d low row
          (alloc.vec.Vec.deref args.val[q.val]) (levelEnv Lo Ro Ar keys.val[i.val].d.val) henv
          (alloc.vec.Vec.deref (alloc.vec.Vec.new plan.room.Cnt))
          (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new, Slice.from_val]; exact List.Forall₂.nil)
          (by simp [alloc.vec.Vec.deref, alloc.vec.Vec.new, Slice.from_val]) rm.expr
          D.members[keys.val[i.val].member.val].expr hmrep.2.2.2
          ⟨D, List.mem_of_getElem? hD, Or.inl ⟨_, hmem, Relation.ReflTransGen.refl⟩⟩ a _ ha false
          as ⟨c, hc⟩
        step with alloc.vec.Vec.push_spec out c hpush as ⟨o1, ho1⟩
        step as ⟨i3, hi3⟩
        refine ⟨by omega, by rw [ho1]; simp [hl, hi3], fun j h1 hj => ?_, by omega⟩
        rw [List.getElem_of_eq ho1 h1]
        by_cases hji : j = i.val
        · subst hji
          simp only [List.getElem_append_right (by omega : out.val.length ≤ i.val), hl,
            Nat.sub_self, List.getElem_cons_zero]
          unfold layerF
          simp only [(hiff.mp hat).1, (hiff.mp hat).2, and_self, ↓reduceIte]
          unfold levelF
          rw [hD]
          simp only [Option.bind_some, hmD]
          rw [← hmm.2]
          exact hc
        · have hjo : j < out.val.length := by rw [ho1] at h1; simp at h1; omega
          rw [List.getElem_append_left hjo]
          exact hrel j hjo hj
      · have hno := (not_congr hiff).mp hat
        by_cases hr : keys.val[i.val].rank = ranks.val[q.val]
        · have hl' : ¬ keys.val[i.val].layer = layer := fun h => hat ⟨hr, h⟩
          simp only [hr, hl', ↓reduceIte]
          simp only [cnt_zero_eq, bind_ok]
          step with alloc.vec.Vec.push_spec out zeroC hpush as ⟨o1, ho1⟩
          step as ⟨i3, hi3⟩
          refine ⟨by omega, by rw [ho1]; simp [hl, hi3], fun j h1 hj => ?_, by omega⟩
          rw [List.getElem_of_eq ho1 h1]
          by_cases hji : j = i.val
          · subst hji
            simp only [List.getElem_append_right (by omega : out.val.length ≤ i.val), hl,
              Nat.sub_self, List.getElem_cons_zero]
            unfold layerF
            simp only [hno, ↓reduceIte]
            exact zeroC_rep
          · have hjo : j < out.val.length := by rw [ho1] at h1; simp at h1; omega
            rw [List.getElem_append_left hjo]
            exact hrel j hjo hj
        · simp only [hr, ↓reduceIte]
          simp only [cnt_zero_eq, bind_ok]
          step with alloc.vec.Vec.push_spec out zeroC hpush as ⟨o1, ho1⟩
          step as ⟨i3, hi3⟩
          refine ⟨by omega, by rw [ho1]; simp [hl, hi3], fun j h1 hj => ?_, by omega⟩
          rw [List.getElem_of_eq ho1 h1]
          by_cases hji : j = i.val
          · subst hji
            simp only [List.getElem_append_right (by omega : out.val.length ≤ i.val), hl,
              Nat.sub_self, List.getElem_cons_zero]
            unfold layerF
            simp only [hno, ↓reduceIte]
            exact zeroC_rep
          · have hjo : j < out.val.length := by rw [ho1] at h1; simp at h1; omega
            rw [List.getElem_append_left hjo]
            exact hrel j hjo hj
    · have hie : i.val = keys.val.length := by
        have : ¬ i.val < keys.val.length := fun h => hin' ((slice_len_lt keys i).mpr h)
        omega
      simp only [hin', ↓reduceIte, spec_ok]
      exact ⟨by omega, fun j h1 hj => hrel j h1 hj⟩
  · exact ⟨rfl, by simp, by simp [alloc.vec.Vec.new], fun j h1 => absurd h1 (by simp [alloc.vec.Vec.new])⟩

end Lemma.Link.RoomQ
