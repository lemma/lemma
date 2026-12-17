module
public import Proofs.Plan.WidthInputs
public import Proofs.Room.Q27Same

/-! `plan::room` (`query_room`), `member_counts` is `Room.member`, `Room.mc (N + 1)` of each first
member of a label: `level` counts the members of the ranks of a round with `n` rows left, the
layers of a rank from the lowest, and `member_counts` repeats it for `0, 1, ..., N + 1` rows left in
a round for each rank, from the lowest. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) (A : Annotations) (N : Nat)

theorem tget_empty (n d l : Nat) :
    tget (List.replicate n (alloc.vec.Vec.new (Usize × plan.room.Cnt))) d l = zeroC := by
  unfold tget
  rw [trow_replicate]
  rfl

theorem same_vec_spec (a b : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt))) :
    plan.room.same_table (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) ⦃ r => r = true → a = b ⦄ :=
  spec_mono (same_table_spec _ _) fun r h hr => by
    have := congrArg (fun s : Slice (alloc.vec.Vec (Usize × plan.room.Cnt)) => s.val) (h hr)
    simp only [deref_val] at this
    exact alloc.vec.Vec.ext _ _ this

theorem deref_mut_cnt (v : alloc.vec.Vec plan.room.Cnt) :
    lift (alloc.vec.Vec.deref_mut v) =
      ok (v.slice, fun s => ({ slice := s } : alloc.vec.Vec plan.room.Cnt)) := rfl

theorem ite_iff {α : Type} {c c' : Prop} [Decidable c] [Decidable c'] (h : c ↔ c') (a b : α) :
    (if c then a else b) = (if c' then a else b) := by
  by_cases hc : c
  · have := h.mp hc
    simp only [hc, this, ↓reduceIte]
  · have : ¬ c' := fun h' => hc (h.mpr h')
    simp only [hc, this, ↓reduceIte]

/-! ## The counts of a round by key -/

/-- The ranks of the keys. -/
def KR (ks : List plan.room.Key) (r : Nat) : Prop := ∃ k ∈ ks, k.rank.val = r

/-- The members of the first `q` ranks of the round with `n` rows left. -/
noncomputable def curQ (n : Nat) (rs : List Nat) (q : Nat) (d l : Nat) : Cnt :=
  if (A.member d l).rank ∈ rs.take q then mc P A N n d l else Cnt.zero

/-- The members of the first `q` ranks of the round below the last one `Rp` with `N + 1` rows
left. -/
noncomputable def lowQ (rs : List Nat) (q Rp : Nat) (d l : Nat) : Cnt :=
  if (A.member d l).rank ∈ rs.take q then finF P A N Rp d l else Cnt.zero

/-- The members of the first `q` ranks of the round with `n - 1` rows left, none at `n = 0`. -/
noncomputable def rowQ (n : Nat) (rs : List Nat) (q : Nat) (d l : Nat) : Cnt :=
  if 0 < n ∧ (A.member d l).rank ∈ rs.take q then mc P A N (n - 1) d l else Cnt.zero

/-- `curQ` with the members of the rank `R` of a layer below `L` (of every layer when not
`more`). -/
noncomputable def curL (n : Nat) (rs : List Nat) (q R : Nat) (more : Bool) (L : Nat) (d l : Nat) :
    Cnt :=
  if (A.member d l).rank ∈ rs.take q ∨
      ((A.member d l).rank = R ∧ (more = false ∨ (A.member d l).layer < L)) then mc P A N n d l
  else Cnt.zero

/-- `lowQ` with the members of the rank `R` of a layer below `L` (of every layer when not `more`)
with `n` rows left. -/
noncomputable def lowL (n : Nat) (rs : List Nat) (q Rp R : Nat) (more : Bool) (L : Nat)
    (d l : Nat) : Cnt :=
  if (A.member d l).rank ∈ rs.take q then finF P A N Rp d l
  else if (A.member d l).rank = R ∧ (more = false ∨ (A.member d l).layer < L) then mc P A N n d l
  else Cnt.zero

theorem mem_take_succ (rs : List Nat) (q : Nat) (hq : q < rs.length) (r : Nat) :
    r ∈ rs.take (q + 1) ↔ r ∈ rs.take q ∨ r = rs[q] := by
  rw [List.take_succ_eq_append_getElem hq, List.mem_append, List.mem_singleton]

/-- The rank of a key is among the first `q` of the round exactly when it is below the rank at
`q`. -/
theorem key_take (ks : List plan.room.Key) (rs : List Nat) (Rp : Nat) (h : RanksOf (KR ks) rs Rp)
    (q : Nat) (hq : q < rs.length) (k : plan.room.Key) (hk : k ∈ ks) :
    k.rank.val ∈ rs.take q ↔ k.rank.val < rs[q] :=
  ranksOf_take h q hq _ ⟨k, hk, rfl⟩

theorem rank_le_last (rs : List Nat) (K : Nat → Prop) (Rp : Nat) (h : RanksOf K rs Rp) (q : Nat)
    (hq : q < rs.length) : rs[q] ≤ Rp :=
  ((h.2.1 _).mp (List.getElem_mem hq)).2

/-! ## The layers of a rank -/

/-- The loop over the layers of the rank `R` at `q` in `level`: each layer of a key of the rank is
counted, from the lowest, with the members below it in `low`. -/
theorem level_layers_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (keys : Slice plan.room.Key) (hk : KeysOk P A keys.val)
    (ranks : Slice Usize) (Rp : Nat) (hrs : RanksOf (KR keys.val) (ranks.val.map (·.val)) Rp)
    (args : Slice (alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt))))
    (fin : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (rows : U128) (hrows : rows.val = cl N)
    (q : Usize) (hq : q.val < ranks.val.length) (hqa : q.val < args.val.length) (rank : Usize)
    (hrank : ranks.val[q.val] = rank)
    (harg : ∀ d < P.definitions.length, ∀ l,
      CntRep (tget (args.val[q.val]).val d l) (argCnt P A N (finF P A N rank.val) d l))
    (n : Nat) (rt : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (hrt : TabRep rt.val (rowF P A N n rank.val))
    (cur low : alloc.vec.Vec plan.room.Cnt) (more : Bool) (layer : Usize)
    (hcur : KeyRep keys.val cur.val
      (curL P A N n (ranks.val.map (·.val)) q.val rank.val more layer.val))
    (hlow : KeyRep keys.val low.val
      (lowL P A N n (ranks.val.map (·.val)) q.val Rp rank.val more layer.val)) :
    plan.room.level_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra rows keys ranks args
      fin rp.definitions cur low q rank more layer rt ⦃ r =>
      KeyRep keys.val r.1.val (curL P A N n (ranks.val.map (·.val)) q.val rank.val false 0) ∧
      KeyRep keys.val r.2.val
        (lowL P A N n (ranks.val.map (·.val)) q.val Rp rank.val false 0) ⦄ := by
  have hdl : rp.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  have hnl : (alloc.vec.Vec.deref rp.definitions).val.length = P.definitions.length := by rw [deref_val, hdl]
  have hqr : q.val < (ranks.val.map (·.val)).length := by rw [List.length_map]; exact hq
  have hrq : (ranks.val.map (·.val))[q.val] = rank.val := by
    simp only [List.getElem_map, hrank]
  have hRp : rank.val ≤ Rp := hrq ▸ rank_le_last (ranks.val.map (·.val)) _ Rp hrs q.val hqr
  -- the rank of a key is among the first `q` exactly when it is below `rank`
  have htk : ∀ k ∈ keys.val, (A.member k.d.val k.label.val).rank ∈ (ranks.val.map (·.val)).take q.val ↔
      (A.member k.d.val k.label.val).rank < rank.val := by
    intro k hk'
    rw [← (hk.1 k hk').hrank, ← hrq]
    exact key_take keys.val (ranks.val.map (·.val)) Rp hrs q.val hqr k hk'
  unfold plan.room.level_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt × Bool × Usize) =>
      if s.2.2.1 then Usize.max + 1 - s.2.2.2.val else 0)
    (inv := fun s =>
      KeyRep keys.val s.1.val (curL P A N n (ranks.val.map (·.val)) q.val rank.val s.2.2.1 s.2.2.2.val) ∧
      KeyRep keys.val s.2.1.val (lowL P A N n (ranks.val.map (·.val)) q.val Rp rank.val s.2.2.1 s.2.2.2.val))
  · rintro ⟨c, lo, m, y⟩ ⟨hc, hlo⟩
    dsimp only at hc hlo ⊢
    unfold plan.room.level_loop0_loop0.body
    cases m
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨keyRep_congr hc fun k _ => by unfold curL; simp,
        keyRep_congr hlo fun k _ => by unfold lowL; simp⟩
    · simp only [↓reduceIte]
      have hlowF : KeyRep keys.val (alloc.vec.Vec.deref lo).val (lowF P A N n rank.val y.val) := by
        rw [deref_val]
        refine keyRep_congr hlo fun k hk' => ?_
        have ht := htk k hk'
        unfold lowL lowF finF
        split_ifs <;> first | rfl | (exfalso; simp_all; omega) | simp_all
      step with table_of_spec P A keys hk (alloc.vec.Vec.deref lo) _ hlowF
        (lowF_zero P A N n rank.val y.val) _ hnl as ⟨lt, hlt, hltl⟩
      step with layer_counts_spec P A N rp ra hin
        ⟨⟨rp.exprs, rp.definitions, rp.measures, rp.root⟩, ra, rows, keys, ranks, args, fin⟩ rfl rfl
        hrows hk q hq hqa y (alloc.vec.Vec.deref lt) (alloc.vec.Vec.deref rt)
        (lowF P A N n rank.val y.val) (rowF P A N n rank.val) (argCnt P A N (finF P A N rank.val))
        (by rw [deref_val]; exact hlt) (by rw [deref_val]; exact hrt) harg
        (lowF_zero P A N n rank.val y.val) (rowF_zero P A N n rank.val) as ⟨vals, hvals⟩
      simp only [deref_mut_cnt, bind_ok]
      step with put_layer_spec P A keys hk (alloc.vec.Vec.deref vals) _ (by rw [deref_val]; exact hvals)
        lo.slice c.slice _ _ hlo hc rank y as ⟨l1, c1, hl1, hc1⟩
      step with next_layer_spec keys rank y false as ⟨m2, y2, hnx⟩
      simp only [hrank] at hl1 hc1
      have hy2 : y2.val ≤ Usize.max := by scalar_tac
      have hy : y.val ≤ Usize.max := by scalar_tac
      obtain ⟨hnt, hnf⟩ := hnx
      have hm1 : m2 = true → y.val < y2.val := fun h => by
        obtain ⟨⟨k, -, ⟨-, hq'⟩, hf⟩, -⟩ := hnt h
        simp only [Bool.false_eq_true, false_or] at hq'
        dsimp only at hf
        omega
      have hkey : ∀ k ∈ keys.val, (m2 = true → ¬ (k.rank.val = rank.val ∧ y.val < k.layer.val ∧
          k.layer.val < y2.val)) ∧ (m2 = false → ¬ (k.rank.val = rank.val ∧ y.val < k.layer.val)) := by
        intro k hk'
        refine ⟨fun h ⟨h1, h2, h3⟩ => ?_, fun h ⟨h1, h2⟩ => ?_⟩
        · have := (hnt h).2 k hk' ⟨UScalar.eq_of_val_eq h1, Or.inr h2⟩
          dsimp only at this
          omega
        · exact hnf h k hk' ⟨UScalar.eq_of_val_eq h1, Or.inr h2⟩
      have hlev : ∀ k ∈ keys.val, (A.member k.d.val k.label.val).rank = rank.val →
          (A.member k.d.val k.label.val).layer = y.val →
          levelF P A N (lowF P A N n rank.val y.val) (rowF P A N n rank.val)
            (argCnt P A N (finF P A N rank.val)) k.d.val k.label.val = mc P A N n k.d.val k.label.val := by
        intro k _ h1 h2
        rw [mc_level, h1, h2]
      refine ⟨keyRep_congr hc1 fun k hk' => ?_, keyRep_congr hl1 fun k hk' => ?_, ?_⟩
      · have ht := htk k hk'
        have hlv := hlev k hk'
        obtain ⟨hk1, hk2⟩ := hkey k hk'
        rw [(hk.1 k hk').hrank, (hk.1 k hk').hlayer] at hk1 hk2
        unfold layerF curL
        generalize A.member k.d.val k.label.val = a at ht hlv hk1 hk2 ⊢
        simp only [ht]
        cases m2
        · have h2 := hk2 rfl
          simp only [true_or, and_true] at h2 ⊢
          split_ifs <;> first | rfl | (exfalso; omega) | exact hlv (by omega) (by omega)
        · have h1 := hk1 rfl
          have hyy := hm1 rfl
          simp only [Bool.true_eq_false, false_or] at h1 ⊢
          split_ifs <;> first | rfl | (exfalso; omega) | exact hlv (by omega) (by omega)
      · have ht := htk k hk'
        have hlv := hlev k hk'
        obtain ⟨hk1, hk2⟩ := hkey k hk'
        rw [(hk.1 k hk').hrank, (hk.1 k hk').hlayer] at hk1 hk2
        unfold layerF lowL
        generalize A.member k.d.val k.label.val = a at ht hlv hk1 hk2 ⊢
        simp only [ht]
        cases m2
        · have h2 := hk2 rfl
          simp only [true_or, and_true] at h2 ⊢
          split_ifs <;> first | rfl | (exfalso; omega) | exact hlv (by omega) (by omega)
        · have h1 := hk1 rfl
          have hyy := hm1 rfl
          simp only [Bool.true_eq_false, false_or] at h1 ⊢
          split_ifs <;> first | rfl | (exfalso; omega) | exact hlv (by omega) (by omega)
      · cases m2
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have := hm1 rfl
          simp only [↓reduceIte]; omega
  · exact ⟨hcur, hlow⟩

/-! ## `level` -/

/-- `level`: the members of the ranks of the round with `n` rows left (`curF n Rp`), from those
with `n - 1` (`prev`, unless `first`, which is `n = 0`). -/
theorem level_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (r : plan.room.Round) (hp : r.program = rp)
    (ha : r.annotations = ra) (hrows : r.rows.val = cl N) (hk : KeysOk P A r.keys.val) (Rp : Nat)
    (hrs : RanksOf (KR r.keys.val) (r.ranks.val.map (·.val)) Rp)
    (hal : r.args.val.length = r.ranks.val.length)
    (hargs : ∀ q (hq : q < r.args.val.length) (hq' : q < r.ranks.val.length),
      ∀ d < P.definitions.length, ∀ l,
        CntRep (tget (r.args.val[q]).val d l) (argCnt P A N (finF P A N (r.ranks.val[q]).val) d l))
    (hfin : TabRep r.fin.val (finF P A N Rp))
    (n : Nat) (first : Bool) (hfirst : first = true ↔ n = 0)
    (prev : Slice (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (hprev : first = false → TabRep prev.val (curF P A N (n - 1) Rp)) :
    plan.room.level r prev first ⦃ t =>
      TabRep t.val (curF P A N n Rp) ∧ t.val.length = P.definitions.length ⦄ := by
  have hdl : rp.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  have hnl : (alloc.vec.Vec.deref rp.definitions).val.length = P.definitions.length := by rw [deref_val, hdl]
  obtain ⟨rp0, ra0, rows0, keys, ranks, args, fin⟩ := r
  dsimp only at hp ha hrows hk hrs hal hargs hfin ⊢
  subst rp ra
  have hrl : (ranks.val.map (·.val)).length = ranks.val.length := List.length_map _
  -- a rank of a key is the rank of its evidence
  have hkr : ∀ k ∈ keys.val, k.rank.val = (A.member k.d.val k.label.val).rank :=
    fun k hk' => (hk.1 k hk').hrank
  have hkle : ∀ k ∈ keys.val, (A.member k.d.val k.label.val).rank ∈ ranks.val.map (·.val) ↔
      (A.member k.d.val k.label.val).rank ≤ Rp := fun k hk' => by
    rw [← hkr k hk', (hrs.2.1 _)]
    exact ⟨fun h => h.2, fun h => ⟨⟨k, hk', rfl⟩, h⟩⟩
  unfold plan.room.level
  step with zero_counts_rep keys.val (Slice.len keys) (by simp)
    (curQ P A N n (ranks.val.map (·.val)) 0) (fun k _ => by unfold curQ; simp) as ⟨c0, hc0⟩
  step with zero_counts_rep keys.val (Slice.len keys) (by simp)
    (lowQ P A N (ranks.val.map (·.val)) 0 Rp) (fun k _ => by unfold lowQ; simp) as ⟨l0, hl0⟩
  step with zero_counts_rep keys.val (Slice.len keys) (by simp)
    (rowQ P A N n (ranks.val.map (·.val)) 0) (fun k _ => by unfold rowQ; simp) as ⟨w0, hw0⟩
  unfold plan.room.level_loop0
  apply spec_bind (Pₘ := fun cur => KeyRep keys.val cur.val
    (curQ P A N n (ranks.val.map (·.val)) ranks.val.length))
  · apply loop.spec_decr_nat
      (measure := fun (s : alloc.vec.Vec plan.room.Cnt × alloc.vec.Vec plan.room.Cnt ×
        alloc.vec.Vec plan.room.Cnt × Usize) => ranks.val.length - s.2.2.2.val)
      (inv := fun s => s.2.2.2.val ≤ ranks.val.length ∧
        KeyRep keys.val s.1.val (curQ P A N n (ranks.val.map (·.val)) s.2.2.2.val) ∧
        KeyRep keys.val s.2.1.val (lowQ P A N (ranks.val.map (·.val)) s.2.2.2.val Rp) ∧
        KeyRep keys.val s.2.2.1.val (rowQ P A N n (ranks.val.map (·.val)) s.2.2.2.val))
    · rintro ⟨c, lo, w, q⟩ ⟨hq, hc, hlo, hw⟩
      dsimp only at hq hc hlo hw ⊢
      unfold plan.room.level_loop0.body
      by_cases hql : q < Slice.len ranks
      · have hql' : q.val < ranks.val.length := (slice_len_lt ranks q).mp hql
        simp only [hql, ↓reduceIte]
        rw [slice_at q (List.getElem?_eq_getElem hql')]
        simp only [bind_ok]
        have hqr : q.val < (ranks.val.map (·.val)).length := by rw [hrl]; exact hql'
        have hrq : (ranks.val.map (·.val))[q.val] = (ranks.val[q.val]).val := by
          simp only [List.getElem_map]
        have hRp : (ranks.val[q.val]).val ≤ Rp := hrq ▸ rank_le_last _ _ Rp hrs q.val hqr
        have htk : ∀ k ∈ keys.val, (A.member k.d.val k.label.val).rank ∈
            (ranks.val.map (·.val)).take q.val ↔
            (A.member k.d.val k.label.val).rank < (ranks.val[q.val]).val := by
          intro k hk'
          rw [← hkr k hk', ← hrq]
          exact key_take keys.val _ Rp hrs q.val hqr k hk'
        have hts : ∀ k ∈ keys.val, (A.member k.d.val k.label.val).rank ∈
            (ranks.val.map (·.val)).take (q.val + 1) ↔
            (A.member k.d.val k.label.val).rank ≤ (ranks.val[q.val]).val := by
          intro k hk'
          rw [mem_take_succ _ _ hqr, htk k hk', hrq]
          omega
        -- the members of a rank not above that at `q` with `n - 1` rows left
        apply spec_bind (Pₘ := fun w1 : alloc.vec.Vec plan.room.Cnt =>
          KeyRep keys.val w1.val (rowQ P A N n (ranks.val.map (·.val)) (q.val + 1)) ∧
          KeyRep keys.val w1.val (rowF P A N n (ranks.val[q.val]).val))
        · cases first
          · have hn : n ≠ 0 := fun h => by have := hfirst.mpr h; cases this
            simp only [Bool.false_eq_true, ↓reduceIte, deref_mut_cnt, bind_ok]
            step with take_rank_spec P A keys hk prev _ (hprev rfl) w.slice _ hw ranks.val[q.val]
              as ⟨s5, hs5⟩
            refine ⟨keyRep_congr hs5 fun k hk' => ?_, keyRep_congr hs5 fun k hk' => ?_⟩
            · have h1 := htk k hk'
              have h2 := hts k hk'
              unfold rowQ curF
              generalize A.member k.d.val k.label.val = a at h1 h2 ⊢
              simp only [h1, h2]
              split_ifs <;> first | rfl | (exfalso; omega)
            · have h1 := htk k hk'
              unfold rowQ curF rowF
              generalize A.member k.d.val k.label.val = a at h1 ⊢
              simp only [h1]
              split_ifs <;> first | rfl | (exfalso; omega)
          · have hn : n = 0 := hfirst.mp rfl
            simp only [↓reduceIte, spec_ok]
            refine ⟨keyRep_congr hw fun k _ => ?_, keyRep_congr hw fun k _ => ?_⟩
            · unfold rowQ; simp [hn]
            · unfold rowQ rowF; simp [hn]
        · rintro w1 ⟨hw1, hw1F⟩
          step with next_layer_spec keys ranks.val[q.val] 0#usize true as ⟨m0, y0, hm0⟩
          have hrowF : KeyRep keys.val (alloc.vec.Vec.deref w1).val
              (rowF P A N n (ranks.val[q.val]).val) := by
            rw [deref_val]; exact hw1F
          step with table_of_spec P A keys hk (alloc.vec.Vec.deref w1) _ hrowF
            (rowF_zero P A N n (ranks.val[q.val]).val) _ hnl as ⟨rt, hrt, hrtl⟩
          -- no member of the rank at `q` is counted yet
          have hnone : ∀ k ∈ keys.val, ¬ ((A.member k.d.val k.label.val).rank = (ranks.val[q.val]).val ∧
              (m0 = false ∨ (A.member k.d.val k.label.val).layer < y0.val)) := by
            rintro k hk' ⟨h1, h2⟩
            rw [← hkr k hk'] at h1
            rw [← (hk.1 k hk').hlayer] at h2
            have hkq : k.rank = ranks.val[q.val] := UScalar.eq_of_val_eq h1
            cases m0
            · exact hm0.2 rfl k hk' ⟨hkq, Or.inl trivial⟩
            · have := hm0.1 rfl
              have h3 := this.2 k hk' ⟨hkq, Or.inl trivial⟩
              dsimp only at h3
              simp only [Bool.true_eq_false, false_or] at h2
              omega
          have hc' : KeyRep keys.val c.val
              (curL P A N n (ranks.val.map (·.val)) q.val (ranks.val[q.val]).val m0 y0.val) :=
            keyRep_congr hc fun k hk' => by
              unfold curQ curL
              exact ite_iff (or_iff_left (hnone k hk')).symm _ _
          have hlo' : KeyRep keys.val lo.val
              (lowL P A N n (ranks.val.map (·.val)) q.val Rp (ranks.val[q.val]).val m0 y0.val) :=
            keyRep_congr hlo fun k hk' => by
              unfold lowQ lowL
              simp only [hnone k hk', ↓reduceIte]
          step with level_layers_spec P A N rp0 ra0 hin keys hk ranks Rp hrs args fin rows0 hrows q
            hql' (by omega) ranks.val[q.val] rfl
            (hargs q.val (by omega) hql') n rt hrt c lo m0 y0 hc' hlo' as ⟨c1, l1, hc1, hl1⟩
          simp only [deref_mut_cnt, bind_ok]
          step with take_rank_spec P A keys hk fin _ hfin l1.slice _ hl1 ranks.val[q.val]
            as ⟨s6, hs6⟩
          have hq1 : q.val + 1 ≤ Usize.max := by have := ranks.property; scalar_tac
          step as ⟨q1, hq1'⟩
          refine ⟨by omega, ?_, ?_, ?_, by omega⟩
          · rw [hq1']
            refine keyRep_congr hc1 fun k hk' => ?_
            have h1 := htk k hk'
            have h2 := hts k hk'
            unfold curL curQ
            generalize A.member k.d.val k.label.val = a at h1 h2 ⊢
            simp only [h1, h2]
            split_ifs <;> first | rfl | (exfalso; simp_all; omega)
          · rw [hq1']
            refine keyRep_congr hs6 fun k hk' => ?_
            have h1 := htk k hk'
            have h2 := hts k hk'
            unfold lowL lowQ
            generalize A.member k.d.val k.label.val = a at h1 h2 ⊢
            simp only [h1, h2]
            split_ifs <;> first | rfl | (exfalso; omega)
          · rw [hq1']; exact hw1
      · have hqe : q.val = ranks.val.length := by
          have : ¬ q.val < ranks.val.length := fun h => hql ((slice_len_lt ranks q).mpr h)
          omega
        simp only [hql, ↓reduceIte, spec_ok]
        rw [← hqe]
        exact hc
    · exact ⟨by simp, hc0, hl0, hw0⟩
  · intro cur hcur
    have hcurF : KeyRep keys.val (alloc.vec.Vec.deref cur).val (curF P A N n Rp) := by
      rw [deref_val]
      refine keyRep_congr hcur fun k hk' => ?_
      unfold curQ curF
      rw [← hrl, List.take_length]
      exact ite_iff (hkle k hk') _ _
    exact table_of_spec P A keys hk _ _ hcurF (curF_zero P A N n Rp) _ hnl

/-! ## `member_counts` -/

/-- The loop of a round of `member_counts`: the members of the ranks of the round with `0, 1, ...`
rows left, until a level gives back the one before it or the rows are `N + 1`. -/
theorem members_settle_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (keys : Slice plan.room.Key) (hk : KeysOk P A keys.val)
    (ranks : Slice Usize) (Rp : Nat) (hrs : RanksOf (KR keys.val) (ranks.val.map (·.val)) Rp)
    (args : Slice (alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt))))
    (hal : args.val.length = ranks.val.length)
    (hargs : ∀ q (hq : q < args.val.length) (hq' : q < ranks.val.length),
      ∀ d < P.definitions.length, ∀ l,
        CntRep (tget (args.val[q]).val d l) (argCnt P A N (finF P A N (ranks.val[q]).val) d l))
    (fin : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (hfin : TabRep fin.val (finF P A N Rp))
    (rows : U128) (hrows : rows.val = N) (hN : N < 2 ^ 64)
    (at0 : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)))
    (hat0 : TabRep at0.val (curF P A N 0 Rp) ∧ at0.val.length = P.definitions.length) :
    plan.room.member_counts_loop0_loop0 rp.exprs rp.definitions rp.measures rp.root ra rows rows
      keys ranks args fin at0 0#u128 false ⦃ r =>
      TabRep r.val (curF P A N (N + 1) Rp) ∧ r.val.length = P.definitions.length ⦄ := by
  have hcl : rows.val = cl N := by rw [hrows, cl_of_le (by unfold planCap; omega)]
  obtain ⟨f1, hf1e, hf1⟩ := Lemma.Proofs.spec_imp_exists
    (sat_add_spec rows 1#u128 (by unfold planCap; simp))
  have hf1v : f1.val = N + 1 := by
    have h1 : (1#u128 : U128).val = 1 := rfl
    rw [hf1, hrows, h1]
    exact min_eq_left (by unfold planCap; omega)
  unfold plan.room.member_counts_loop0_loop0
  apply fix2_loop_spec _ (N + 1) (by scalar_tac)
    (fun v => plan.room.level ⟨⟨rp.exprs, rp.definitions, rp.measures, rp.root⟩, ra, rows, keys,
      ranks, args, fin⟩ (alloc.vec.Vec.deref v) false)
    (fun a b => plan.room.same_table (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b))
    same_vec_spec (R := fun j v => TabRep v.val (curF P A N j Rp) ∧
      v.val.length = P.definitions.length)
  · intro v j
    unfold plan.room.member_counts_loop0_loop0.body
    simp
  · intro v j hj
    unfold plan.room.member_counts_loop0_loop0.body
    have : ¬ j < f1 := by scalar_tac
    simp only [Bool.false_eq_true, ↓reduceIte, hf1e, bind_ok, this]
  · intro v j hj
    unfold plan.room.member_counts_loop0_loop0.body
    have : j < f1 := by scalar_tac
    simp only [Bool.false_eq_true, ↓reduceIte, hf1e, bind_ok, this]
  · rintro j v ⟨hv, -⟩
    exact level_spec P A N rp ra hin _ rfl rfl hcl hk Rp hrs hal hargs hfin (j + 1) false
      (by simp) (alloc.vec.Vec.deref v) (fun _ => by simpa using hv)
  · exact hat0

/-- A member of the program has a key, whose rank is that of its evidence. -/
theorem key_of_member (keys : List plan.room.Key) (hk : KeysOk P A keys) (dd l : Nat)
    (hs : ((P.definitions[dd]?).bind (·.member l)).isSome) :
    KR keys (A.member dd l).rank := by
  obtain ⟨k, hk', h1, h2⟩ := hk.2 dd l hs
  exact ⟨k, hk', by rw [(hk.1 k hk').hrank, h1, h2]⟩

/-- The members of the ranks up to `R` are those below the next rank `R'` of a key. -/
theorem curF_finF (keys : List plan.room.Key) (hk : KeysOk P A keys) (R R' : Nat) (hlt : R < R')
    (hmin : ∀ k ∈ keys, R < k.rank.val → R' ≤ k.rank.val) :
    curF P A N (N + 1) R = finF P A N R' := by
  funext dd l
  unfold curF finF
  by_cases hs : ((P.definitions[dd]?).bind (·.member l)).isSome
  · obtain ⟨k, hk', hr⟩ := key_of_member P A keys hk dd l hs
    have := hmin k hk'
    split_ifs <;> first | rfl | omega
  · have hn := Option.not_isSome_iff_eq_none.mp hs
    split_ifs <;> simp [mc_none P A N _ dd l hn]

/-- The members of the ranks up to the last rank of a key are all of them. -/
theorem curF_member (keys : List plan.room.Key) (hk : KeysOk P A keys) (R : Nat)
    (hmax : ∀ k ∈ keys, k.rank.val ≤ R) :
    curF P A N (N + 1) R = member P A N := by
  funext dd l
  unfold curF member
  by_cases hs : ((P.definitions[dd]?).bind (·.member l)).isSome
  · obtain ⟨k, hk', hr⟩ := key_of_member P A keys hk dd l hs
    have := hmax k hk'
    split_ifs <;> first | rfl | omega
  · have hn := Option.not_isSome_iff_eq_none.mp hs
    split_ifs <;> simp [mc_none P A N _ dd l hn]

/-- `member_counts`: `Room.member`, the counts of the first member of each label. -/
theorem member_counts_spec [policy : ReadPolicy P] (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (hin : BudgetInputs rp ra P A) (rows : U128) (hrows : rows.val = N) (hN : N < 2 ^ 64)
    (sup : Slice (alloc.vec.Vec (Usize × U128)))
    (hsup : ∀ dd l, (mgetU sup.val dd l).val = cl (readSupply P A N dd l)) :
    plan.room.member_counts rp ra rows sup ⦃ r =>
      TabRep r.val (member P A N) ∧ r.val.length = P.definitions.length ⦄ := by
  have hdl : rp.definitions.val.length = P.definitions.length := hin.1.1.length_eq
  have hnl : (alloc.vec.Vec.len rp.definitions).val = P.definitions.length := by simp [hdl]
  have hcl : rows.val = cl N := by rw [hrows, cl_of_le (by unfold planCap; omega)]
  unfold plan.room.member_counts
  step with member_keys_spec P A rp ra hin as ⟨keys, hk⟩
  step with empty_table_spec (alloc.vec.Vec.len rp.definitions) as ⟨fin0, hfin0⟩
  rw [hnl] at hfin0
  step with next_rank_spec (alloc.vec.Vec.deref keys) 0#usize true as ⟨m0, r0, hm0⟩
  simp only [deref_val] at hm0
  have hkrs : ∀ (rs : List Nat), rs.Pairwise (· < ·) → (∀ r ∈ rs, KR keys.val r) →
      rs.length ≤ keys.val.length := by
    intro rs hp hm
    have h1 : rs.Nodup := hp.nodup
    have h2 := List.Nodup.length_le_of_subset h1 (l₂ := keys.val.map (·.rank.val)) (fun r hr => by
      obtain ⟨k, hk', rfl⟩ := hm r hr
      exact List.mem_map.mpr ⟨k, hk', rfl⟩)
    simpa using h2
  unfold plan.room.member_counts_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt)) ×
      alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec (Usize × plan.room.Cnt))) ×
      Bool × Usize) => if s.2.2.2.1 then Usize.max + 1 - s.2.2.2.2.val else 0)
    (inv := fun s => s.2.2.1.val.length = s.2.1.val.length ∧
      (∀ q (hq : q < s.2.2.1.val.length) (hq' : q < s.2.1.val.length),
        ∀ d < P.definitions.length, ∀ l, CntRep (tget (s.2.2.1.val[q]).val d l)
          (argCnt P A N (finF P A N (s.2.1.val[q]).val) d l)) ∧
      s.1.val.length = P.definitions.length ∧
      (s.2.2.2.1 = true → TabRep s.1.val (finF P A N s.2.2.2.2.val) ∧
        RanksOf (KR keys.val) (s.2.1.val.map (·.val) ++ [s.2.2.2.2.val]) s.2.2.2.2.val) ∧
      (s.2.2.2.1 = false → TabRep s.1.val (member P A N)))
  · rintro ⟨fin, ranks, args, more, rank⟩ ⟨hal, hargs, hfl, hmore, hdone⟩
    dsimp only at hal hargs hfl hmore hdone ⊢
    unfold plan.room.member_counts_loop0.body
    cases more
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨hdone rfl, hfl⟩
    · simp only [↓reduceIte]
      obtain ⟨hfin, hrs⟩ := hmore rfl
      have hlen1 : (ranks.val.map (·.val) ++ [rank.val]).length ≤ keys.val.length :=
        hkrs _ hrs.1 fun r hr => ((hrs.2.1 r).mp hr).1
      simp only [List.length_append, List.length_map, List.length_singleton] at hlen1
      have hkl := keys.property
      step with alloc.vec.Vec.push_spec ranks rank (by scalar_tac) as ⟨ranks1, hranks1⟩
      step with argument_counts_spec P A N rp ra hin rows hcl (alloc.vec.Vec.deref fin)
        (finF P A N rank.val) (by rw [deref_val]; exact hfin) (finF_zero P A N rank.val) sup hsup
        as ⟨v2, hv2⟩
      step with alloc.vec.Vec.push_spec args v2 (by scalar_tac) as ⟨args1, hargs1⟩
      step with empty_table_spec (alloc.vec.Vec.len rp.definitions) as ⟨none1, hnone1⟩
      clear hnone1
      have hrs1 : RanksOf (KR keys.val) ((alloc.vec.Vec.deref ranks1).val.map (·.val)) rank.val := by
        rw [deref_val, hranks1, List.map_append]; exact hrs
      have hal1 : (alloc.vec.Vec.deref args1).val.length = (alloc.vec.Vec.deref ranks1).val.length := by
        rw [deref_val, deref_val, hargs1, hranks1]; simp [hal]
      have hargs1' : ∀ q (hq : q < (alloc.vec.Vec.deref args1).val.length)
          (hq' : q < (alloc.vec.Vec.deref ranks1).val.length), ∀ d < P.definitions.length, ∀ l,
          CntRep (tget ((alloc.vec.Vec.deref args1).val[q]).val d l)
            (argCnt P A N (finF P A N ((alloc.vec.Vec.deref ranks1).val[q]).val) d l) := by
        intro q hq hq' d hd l
        simp only [deref_val] at hq hq' ⊢
        rw [List.getElem_of_eq hargs1 hq, List.getElem_of_eq hranks1 hq']
        by_cases hqo : q < args.val.length
        · rw [List.getElem_append_left hqo, List.getElem_append_left (by omega)]
          exact hargs q hqo (by omega) d hd l
        · have hqe : q = args.val.length := by
            have := List.getElem_of_eq hargs1 hq
            rw [hargs1] at hq; simp at hq; omega
          subst hqe
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
          rw [List.getElem_append_right (by omega)]
          simp only [hal, Nat.sub_self, List.getElem_cons_zero]
          exact hv2 d hd l
      step with level_spec P A N rp ra hin
        ⟨⟨rp.exprs, rp.definitions, rp.measures, rp.root⟩, ra, rows, alloc.vec.Vec.deref keys,
          alloc.vec.Vec.deref ranks1, alloc.vec.Vec.deref args1, alloc.vec.Vec.deref fin⟩ rfl rfl hcl
        (by rw [deref_val]; exact hk) rank.val (by rw [deref_val]; exact hrs1) hal1 hargs1'
        (by rw [deref_val]; exact hfin) 0 true (by simp) (alloc.vec.Vec.deref none1)
        (fun h => by cases h) as ⟨at0, hat0, hat0l⟩
      step with members_settle_spec P A N rp ra hin (alloc.vec.Vec.deref keys)
        (by rw [deref_val]; exact hk) (alloc.vec.Vec.deref ranks1) rank.val
        (by rw [deref_val]; exact hrs1) (alloc.vec.Vec.deref args1) hal1 hargs1'
        (alloc.vec.Vec.deref fin) (by rw [deref_val]; exact hfin) rows hrows hN at0 ⟨hat0, hat0l⟩
        as ⟨at1, hat1, hat1l⟩
      step with next_rank_spec (alloc.vec.Vec.deref keys) rank false as ⟨m, y, hm⟩
      simp only [deref_val] at hm
      have hy : y.val ≤ Usize.max := by scalar_tac
      have hr : rank.val ≤ Usize.max := by scalar_tac
      obtain ⟨hmt, hmf⟩ := hm
      dsimp only at hmt hmf
      refine ⟨by simpa using hal1, fun q hq hq' d hd l => by
          simpa using hargs1' q (by simpa using hq) (by simpa using hq') d hd l, hat1l,
        fun hmy => ?_, fun hmy => ?_, ?_⟩
      · obtain ⟨⟨k0, hk0, hq0, hy0⟩, hmin⟩ := hmt hmy
        simp only [Bool.false_eq_true, false_or] at hq0 hmin
        have hlt : rank.val < y.val := by omega
        refine ⟨?_, ?_⟩
        · rw [← curF_finF P A N keys.val hk rank.val y.val hlt fun k hk' h => hmin k hk' h]
          exact hat1
        · rw [hranks1, List.map_append]
          exact ranksOf_next hrs ⟨k0, hk0, hy0⟩ hlt fun r ⟨k, hk', hkr⟩ h => by
            rw [← hkr] at h ⊢; exact hmin k hk' h
      · have hmax := hmf hmy
        simp only [Bool.false_eq_true, false_or, not_lt] at hmax
        rw [← curF_member P A N keys.val hk rank.val hmax]
        exact hat1
      · cases m
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · obtain ⟨⟨k0, hk0, hq0, hy0⟩, -⟩ := hmt rfl
          simp only [Bool.false_eq_true, false_or] at hq0
          simp only [↓reduceIte]; omega
  · refine ⟨by simp, fun q hq => absurd hq (by simp), by rw [hfin0]; simp, fun hm => ?_,
      fun hm => ?_⟩
    · obtain ⟨⟨k0, hk0, -, hy0⟩, hmin⟩ := hm0.1 hm
      refine ⟨fun d l => ?_, ?_⟩
      · rw [hfin0, tget_empty]
        have hz : finF P A N r0.val d l = Cnt.zero := by
          unfold finF
          by_cases hs : ((P.definitions[d]?).bind (·.member l)).isSome
          · obtain ⟨k, hk', hr⟩ := key_of_member P A keys.val hk d l hs
            have := hmin k hk' (by simp)
            dsimp only at this
            split_ifs <;> first | rfl | omega
          · have hn := Option.not_isSome_iff_eq_none.mp hs
            split_ifs <;> simp [mc_none P A N _ d l hn]
        rw [hz]; exact zeroC_rep
      · exact ranksOf_first ⟨k0, hk0, hy0⟩ fun r ⟨k, hk', hkr⟩ => by
          rw [← hkr]; exact hmin k hk' (by simp)
    · intro d l
      rw [hfin0, tget_empty]
      have hz : member P A N d l = Cnt.zero := by
        by_cases hs : ((P.definitions[d]?).bind (·.member l)).isSome
        · obtain ⟨k, hk', -⟩ := key_of_member P A keys.val hk d l hs
          exact absurd (by simp) (hm0.2 hm k hk')
        · exact mc_none P A N _ d l (Option.not_isSome_iff_eq_none.mp hs)
      rw [hz]; exact zeroC_rep

end Lemma.Link.RoomQ
