module
public import Proofs.Query.RustWorldEnsure4

/-! Part C9a of goal 5, continued: the invariant after a turn of `World::ensure` whose `advance`
stopped with a place, the places wanted and the place `q` pushed.

The top stays on the stack, now waiting and fresh (its count is the count now); the places pushed
are lower than it, and the place `q`, not finished, is the new top. So either the count of the
places not finished fell, or it stayed and one more place waiting is fresh. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

/-- Every entry above `p` of `A ++ B` is related, from the entries of `A` above `p` and those of
`B`. -/
theorem above_append {α : Type} {Aa B : List α} {p : Nat} (R : α → Prop)
    (hA : ∀ (q : Nat) (hq : q < Aa.length), p < q → R Aa[q]) (hB : ∀ u ∈ B, R u) :
    ∀ (q : Nat) (hq : q < (Aa ++ B).length), p < q → R (Aa ++ B)[q] := by
  intro q hq hpq
  by_cases hl : q < Aa.length
  · rw [List.getElem_append_left hl]
    exact hA q hl hpq
  · rw [List.getElem_append_right (by omega)]
    exact hB _ (List.getElem_mem _)

/-- The last entry of `A ++ (B ++ [x])`. -/
theorem last_append {α : Type} (Aa B : List α) (x : α) :
    ∃ (q : Nat) (hq : q < (Aa ++ (B ++ [x])).length), Aa.length ≤ q ∧ (Aa ++ (B ++ [x]))[q] = x :=
  ⟨Aa.length + B.length, by simp, by omega, by
    rw [List.getElem_append_right (by omega)]
    simp⟩

section Err

variable {nodes : List ir.program.Node} {wid : Bool} {gc : Nat → Nat} {G : List Key → Prop}
  {Ask : List Key → Place → Prop} {D : Finset Place} {π : Place} {W0 : eval.query.world.World}
  {heap1 : eval.heap.Heap} {ps1 : List Place} {T1 : List Key} {a0 Q0 : Nat}

/-- **A turn whose `advance` stopped**: from the world `Wy` (places `psy`, roots met `Ty`) after
`advance`, and the world `Wf` (places `psf`) after the places wanted (`Ls`) and the place `q` (the
id `iq`) are pushed, all of them `Pushable`; the flags of `Wf` are those of `W` and the top. -/
theorem turn_err (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D) (hgc : Monotone gc)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {st : List Usize} {t : Usize}
    {ps : List Place} {T : List Key} {aw : Nat → Nat} {e : Nat}
    (I : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 W heap (st ++ [t]) ps T aw e)
    {ρ : Place} (hρ : ps[t.val]? = some ρ)
    {Wy Wf : eval.query.world.World} {heapy : eval.heap.Heap} {psy psf : List Place}
    {Ty : List Key} (hext : HeapExtends heap heapy) (hwf : WfHeap nodes heapy)
    (hctx : Wf.ctx = W.ctx)
    (hfin : ∀ i : Nat, W.finished.val[i]? = some true → Wf.finished.val[i]? = some true)
    (hcy : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      Wy.canon.val[i]? = some (some j))
    (hcf : ∀ (i : Nat) (j : Usize), Wy.canon.val[i]? = some (some j) →
      Wf.canon.val[i]? = some (some j))
    (hfl : ∀ i : Nat, Wf.waiting.val[i]? = some true ↔ (i = t.val ∨ W.waiting.val[i]? = some true))
    (hwant : Wf.wanted.val = []) (hpy : ps <+: psy) (hpf : psy <+: psf) (hT : T <+: Ty) (hG : G Ty)
    (hrep : WorldRep nodes heapy Wf w wid psf Ty)
    {Ls : List Usize} {iq : Usize}
    (hN : ∀ u ∈ Ls ++ [iq], ∃ σ, psf[u.val]? = some σ ∧ Pushable w A Ask Wy psy Ty t.val ρ σ)
    {σq : Place} (hq : psf[iq.val]? = some σq) (hqf : ¬ IsFin Wf psf σq)
    (hly : load Wy heapy psy ≤ advB kidsG gc (load W heap ps))
    (hTy : Ty.length + Wy.reached.entries.val.length ≤
      T.length + W.reached.entries.val.length + advB kidsG gc (load W heap ps))
    (hLs : Ls.length ≤ advB kidsG gc (load W heap ps))
    (hlf : load Wf heapy psf ≤ load Wy heapy psy + Ls.length + 1)
    (hrf : Wf.reached = Wy.reached) :
    EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 Wf heapy (st ++ [t] ++ (Ls ++ [iq])) psf
      Ty (Function.update aw t.val (unfinCount D Wf psf)) (e + 1) ∧
      Lex3 (emeas D W0 Wf psf (Function.update aw t.val (unfinCount D Wf psf))
        (st ++ [t] ++ (Ls ++ [iq]))) (emeas D W0 W ps aw (st ++ [t])) := by
  have het : Entry w A Ask W ps T π t.val := I.entries t (by simp)
  have hnout := top_not_outer I.outerHigh het
  have hρπ : ν w A ρ ≤ ν w A π := by
    obtain ⟨σ', h', hle, -⟩ := het
    rw [hρ] at h'
    cases h'
    exact hle
  have hps : ps <+: psf := hpy.trans hpf
  have hnd : psf.Nodup := hrep.table.2.1
  have hcan : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      Wf.canon.val[i]? = some (some j) := fun i j h => hcf i j (hcy i j h)
  set cnt := unfinCount D W ps with hcnt
  set cf := unfinCount D Wf psf with hcf'
  set aw' := Function.update aw t.val cf with haw'
  have hcfle : cf ≤ cnt := unfinCount_mono D hfin hps
  have hours : ∀ i : Nat, Ours W0 Wf i ↔ Ours W0 W i ∨ i = t.val := by
    intro i
    unfold Ours
    rw [hfl i]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inr h1
      · exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨Or.inr h1, h2⟩
      · subst h1; exact ⟨Or.inl rfl, hnout⟩
  have htps : t.val < ps.length := (List.getElem?_eq_some_iff.mp hρ).1
  -- the places pushed are lower than the top, and entries
  have hNlw : ∀ u ∈ Ls ++ [iq], Lw w A Wf psf u.val t.val := by
    intro u hu
    obtain ⟨σ, hσ, hpu⟩ := hN u hu
    exact pushable_lw hpu (getElem?_of_prefix hpy hρ) hcf hpf hnd hσ
  have hNent : ∀ u ∈ Ls ++ [iq], Entry w A Ask Wf psf Ty π u.val := by
    intro u hu
    obtain ⟨σ, hσ, hpu⟩ := hN u hu
    exact pushable_entry hAskP hpu hρπ hcf hpf (List.prefix_refl _) hnd hσ
  have hlast : ∃ (q : Nat) (hq : q < (st ++ [t] ++ (Ls ++ [iq])).length), st.length < q ∧
      ∃ σ, psf[(st ++ [t] ++ (Ls ++ [iq]))[q].val]? = some σ ∧ ¬ IsFin Wf psf σ := by
    obtain ⟨q, hq', hle, he⟩ := last_append (st ++ [t]) Ls iq
    refine ⟨q, hq', ?_, σq, ?_, hqf⟩
    · simp at hle; omega
    · rw [he]; exact hq
  have J : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 Wf heapy
      (st ++ [t] ++ (Ls ++ [iq])) psf Ty aw' (e + 1) := by
    refine ⟨heapExtends_trans I.ext hext, hwf, hctx.trans I.ctx, gv_requestRep_ext hext I.req,
      fun i h => hfin i (I.fin i h), fun i j h => hcan i j (I.canon i j h),
      fun i h => (hfl i).mpr (Or.inr (I.outer i h)), I.w0len.trans hps.length_le, hwant,
      I.psPre.trans hps, I.TPre.trans hT, hG, hrep, ?_, ?_, outerHigh_mono I.w0len hps I.outerHigh,
      ?_, hcfle.trans I.cntLe, I.a0Le, ?_, ?_⟩
    · -- entries
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact entry_mono hAskP hcan hps hT (I.entries u hu)
      · exact hNent u hu
    · -- ord
      intro i hi
      by_cases hit : i = t.val
      · subst hit
        refine ⟨st.length, by simp, by simp, ?_, Or.inr ?_⟩
        · refine above_append (fun u : Usize => Lw w A Wf psf u.val t.val) (fun q hq hpq => ?_) hNlw
          simp at hq
          omega
        · obtain ⟨q, hq, hlt, hσ⟩ := hlast
          exact ⟨q, hq, hlt, hσ⟩
      · have hiW : Ours W0 W i := ((hours i).mp hi).resolve_right hit
        obtain ⟨p, hp, hpt, habove, hti, -⟩ := ours_below I.ord hiW hit
        refine ⟨p, by simp; omega, ?_, ?_, Or.inr ?_⟩
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hp]; exact hpt
        · refine above_append (fun u : Usize => Lw w A Wf psf u.val i)
            (above_append (fun u : Usize => Lw w A Wf psf u.val i)
              (fun q hq hpq => lw_mono hcan hps (habove q hq hpq)) (fun u hu => ?_))
            (fun u hu => lw_trans (hNlw u hu) (lw_mono hcan hps hti))
          rw [List.mem_singleton] at hu
          subst hu
          exact lw_mono hcan hps hti
        · obtain ⟨q, hq, hlt, hσ⟩ := hlast
          exact ⟨q, hq, by omega, hσ⟩
    · -- awLe
      intro i hi
      by_cases hit : i = t.val
      · subst hit
        rw [haw', Function.update_self]
      · rw [haw', Function.update_of_ne hit]
        rcases (hours i).mp hi with hiW | hit'
        · exact hcfle.trans (I.awLe i hiW)
        · exact absurd hit' hit
    · -- eLe
      show e + 1 ≤ (D.card + 1) * (a0 - cf) + (fresh W0 Wf psf aw' cf).card
      have hE := I.eLe
      rw [← hcnt] at hE
      have hfrW := fresh_le hD I cnt
      have hc := I.cntLe
      rcases Nat.lt_or_ge cf cnt with hlt | hge
      · have hx : a0 - cnt + 1 ≤ a0 - cf := by omega
        have := Nat.mul_le_mul_left (D.card + 1) hx
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      · have heq : cf = cnt := le_antisymm hcfle hge
        have hsub : insert t.val (fresh W0 W ps aw cnt) ⊆ fresh W0 Wf psf aw' cf := by
          intro i hi
          rw [Finset.mem_insert] at hi
          unfold fresh
          rw [Finset.mem_filter, Finset.mem_range]
          rcases hi with hit | hi
          · subst hit
            refine ⟨lt_of_lt_of_le htps hps.length_le, (hours _).mpr (Or.inr rfl), ?_⟩
            rw [haw', Function.update_self]
          · unfold fresh at hi
            rw [Finset.mem_filter, Finset.mem_range] at hi
            obtain ⟨hil, hio, hia⟩ := hi
            have hit : i ≠ t.val := by
              rintro rfl
              have := ours_top I.ord hio
              omega
            refine ⟨lt_of_lt_of_le hil hps.length_le, (hours i).mpr (Or.inl hio), ?_⟩
            rw [haw', Function.update_of_ne hit, heq]
            exact hia
        have hnot : t.val ∉ fresh W0 W ps aw cnt := by
          intro hm
          unfold fresh at hm
          rw [Finset.mem_filter] at hm
          have := ours_top I.ord hm.2.1
          omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hcard
        rw [heq]
        rw [heq] at hcard
        omega
    · -- load
      have hQ := I.load
      have hH := grows_ensH hgc
      have hB : advB kidsG gc (load W heap ps) ≤
          advB kidsG gc (load W heap ps + (st ++ [t]).length + T.length +
            W.reached.entries.val.length) := advB_mono grows_kidsG hgc (by omega)
      rw [Function.iterate_succ_apply']
      refine le_trans ?_ (hH.1 hQ)
      rw [hrf]
      simp only [List.length_append, List.length_singleton] at hB hQ ⊢
      unfold ensH
      omega
  refine ⟨J, ?_⟩
  unfold emeas Lex3
  rcases Nat.lt_or_ge cf cnt with hlt | hge
  · exact Or.inl hlt
  · have heq : cf = cnt := le_antisymm hcfle hge
    right
    refine ⟨heq, Or.inl ?_⟩
    have hfJ := fresh_le hD J cf
    have hfW := fresh_le hD I cnt
    -- one more place is fresh
    have hsub : insert t.val (fresh W0 W ps aw cnt) ⊆ fresh W0 Wf psf aw' cf := by
      intro i hi
      rw [Finset.mem_insert] at hi
      unfold fresh
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hi with hit | hi
      · subst hit
        refine ⟨lt_of_lt_of_le htps hps.length_le, (hours _).mpr (Or.inr rfl), ?_⟩
        rw [haw', Function.update_self]
      · unfold fresh at hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨hil, hio, hia⟩ := hi
        have hit : i ≠ t.val := by
          rintro rfl
          have := ours_top I.ord hio
          omega
        refine ⟨lt_of_lt_of_le hil hps.length_le, (hours i).mpr (Or.inl hio), ?_⟩
        rw [haw', Function.update_of_ne hit, heq]
        exact hia
    have hnot : t.val ∉ fresh W0 W ps aw cnt := by
      intro hm
      unfold fresh at hm
      rw [Finset.mem_filter] at hm
      have := ours_top I.ord hm.2.1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    show D.card - (fresh W0 Wf psf aw' cf).card < D.card - (fresh W0 W ps aw cnt).card
    omega

/-- What a turn needs of the places asked for: a place on the walk of a place asked for is asked
for and lower; a canonical place is as high; a place the record of a canonical place demands is
asked for and lower. -/
structure AskSteps (w : World) (A : Annotations) (G : List Key → Prop)
    (Ask : List Key → Place → Prop) : Prop where
  walk : ∀ (T : List Key) (ρ π σ : Place) (s n : Nat), G T → Ask T ρ → Loop w T 0 ρ s π →
    FirstRoot (Place.path π) s n → WalkDem w (ToRoot ((Place.path π).take n)) σ →
    Ask T σ ∧ ν w A σ < ν w A ρ
  canon : ∀ (T : List Key) (ρ c : Place), G T → Ask T ρ → Done w T ρ c → ν w A c = ν w A ρ
  demand : ∀ (T : List Key) (ρ c σ : Place), G T → Ask T ρ → Done w T ρ c → Done w T c c →
    Demands w c σ → Ask T σ ∧ ν w A σ < ν w A c

/-- **The bridge**: the place `q` of a step of `advance` that stopped, and the places wanted, are
`Pushable`. -/
theorem err_pushable (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ)
    (hS : AskSteps w A G Ask)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {st : List Usize} {t : Usize}
    {ps : List Place} {T : List Key} {aw : Nat → Nat} {e : Nat}
    (I : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 W heap (st ++ [t]) ps T aw e)
    {ρ : Place} (hρ : ps[t.val]? = some ρ) {v0 : alloc.vec.Vec Bool}
    {Wy : eval.query.world.World} {heapy : eval.heap.Heap} {psy : List Place} {Ty : List Key}
    (hk : KeepsW { W with waiting := v0 } Wy) (hpy : ps <+: psy) (hTy : T <+: Ty) (hG : G Ty)
    {σq : Place} {B : Nat}
    (hcase : (Wy.wanted = W.wanted ∧ W.canon.val[t.val]? = some none ∧
            ∃ π s n, Loop w Ty 0 ρ s π ∧ FirstRoot (Place.path π) s n ∧
            WalkDem w (ToRoot ((Place.path π).take n)) σq) ∨
         (Wy.wanted = W.wanted ∧ Done w Ty ρ σq ∧ σq ≠ ρ ∧ ∃ j : Usize, psy[j.val]? = some σq ∧
            Wy.canon.val[t.val]? = some (some j) ∧ Wy.canon.val[j.val]? = some (some j)) ∨
         (Done w Ty ρ ρ ∧ Demands w ρ σq ∧ Wy.wanted.val.length ≤ B ∧
            ∀ x ∈ Wy.wanted.val, x ∈ W.wanted.val ∨
            ∃ σ', PlaceRep nodes heapy x σ' ∧ Demands w ρ σ')) :
    Pushable w A Ask Wy psy Ty t.val ρ σq ∧ Wy.wanted.val.length ≤ B ∧
      ∀ x ∈ Wy.wanted.val, ∃ σ, PlaceRep nodes heapy x σ ∧ Pushable w A Ask Wy psy Ty t.val ρ σ := by
  obtain ⟨-, kc, -, -⟩ := hk
  have hwW : W.wanted.val = [] := I.wanted
  have hρy : psy[t.val]? = some ρ := getElem?_of_prefix hpy hρ
  -- the top: asked for, or the canonical place of one, decided as itself
  have het : Ask Ty ρ ∨ (∃ ρ', Ask Ty ρ' ∧ Done w Ty ρ' ρ ∧
      ∃ c : Usize, W.canon.val[t.val]? = some (some c) ∧ c.val = t.val) := by
    obtain ⟨σ, hσ, -, hor⟩ := I.entries t (by simp)
    rw [hρ] at hσ
    cases hσ
    rcases hor with h | ⟨ρ', h1, h2, h3⟩
    · exact Or.inl (hAskP _ _ _ hTy h)
    · exact Or.inr ⟨ρ', hAskP _ _ _ hTy h1, done_prefix hTy h2, h3⟩
  have hdem : Done w Ty ρ ρ → ∀ σ, Demands w ρ σ → Pushable w A Ask Wy psy Ty t.val ρ σ := by
    intro hd σ hq
    rcases het with ha | ⟨ρ', ha, hd', -⟩
    · obtain ⟨h1, h2⟩ := hS.demand Ty ρ ρ σ hG ha hd hd hq
      exact ⟨Or.inl h2, Or.inl h1⟩
    · obtain ⟨h1, h2⟩ := hS.demand Ty ρ' ρ σ hG ha hd' hd hq
      exact ⟨Or.inl h2, Or.inl h1⟩
  rcases hcase with ⟨hw, hcn, π', s, n, hl, hf, hwd⟩ | ⟨hw, hd, hne, j, hj, hcj, hjj⟩ |
      ⟨hd, hq, hB, hx⟩
  · have ha : Ask Ty ρ := by
      rcases het with ha | ⟨-, -, -, c, hc, -⟩
      · exact ha
      · rw [hc] at hcn; cases hcn
    obtain ⟨h1, h2⟩ := hS.walk Ty ρ π' σq s n hG ha hl hf hwd
    refine ⟨⟨Or.inl h2, Or.inl h1⟩, by rw [hw, hwW]; simp, fun x hx => ?_⟩
    rw [hw, hwW] at hx
    cases hx
  · have hjt : j.val ≠ t.val := by
      intro he
      rw [he, hρy] at hj
      cases hj
      exact hne rfl
    have ha : Ask Ty ρ := by
      rcases het with ha | ⟨-, -, -, c, hc, hcv⟩
      · exact ha
      · have := kc _ _ hc
        change Wy.canon.val[t.val]? = some (some c) at this
        rw [hcj] at this
        cases this
        exact absurd hcv hjt
    refine ⟨⟨Or.inr ⟨hS.canon Ty ρ σq hG ha hd, ⟨j, hcj, hjt⟩, j, hj, hjj⟩,
      Or.inr ⟨ρ, ha, hd, j, hj, hjj⟩⟩, by rw [hw, hwW]; simp, fun x hx => ?_⟩
    rw [hw, hwW] at hx
    cases hx
  · refine ⟨hdem hd σq hq, hB, fun x hx' => ?_⟩
    rcases hx x hx' with hx | ⟨σ', hσ', hq'⟩
    · rw [hwW] at hx; cases hx
    · exact ⟨σ', hσ', hdem hd σ' hq'⟩

end Err

end Lemma.Link.QueryWorld
