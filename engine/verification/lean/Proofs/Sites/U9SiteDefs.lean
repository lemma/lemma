module
public import Proofs.Sites.U8AppAgree
import all Aeneas.Data.List.List

/-! `graph::site_definitions`: the walk with a stack from the root along the edges of `site_edges`
marks exactly the definitions that the root reaches along them (`site_definitions_spec`). With the
edges of `site_edges_spec` these are the site definitions (`Hnf.SiteDef`, `siteDef_iff_reach`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- An edge of the Rust from `d` to `f`. -/
def REdge (E : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (d f : Nat) : Prop :=
  ∃ v, E[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f

/-- The definition `d` is marked. -/
def Marked (s : List Bool) (d : Nat) : Prop := s[d]? = some true

instance (s : List Bool) (d : Nat) : Decidable (Marked s d) := inferInstanceAs (Decidable (_ = _))

/-- The edges of the marked definitions. -/
def markW (E : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (s : List Bool) : Nat :=
  ((List.range s.length).map fun d => if Marked s d then ((E[d]?).map (·.val.length)).getD 0
    else 0).sum

/-- The marked definitions. -/
def markC (s : List Bool) : Nat :=
  ((List.range s.length).map fun d => if Marked s d then 1 else 0).sum

/-- What the walk keeps: the marks are as many as the definitions; the marked definitions and those
on the stack are reached from the root; the edges of a marked definition lead to a marked one, one
on the stack or one beyond the definitions; so does the root; and the stack is no longer than the
edges of the marked definitions and one. -/
def SInv (E : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (n root : Nat) (s : List Bool)
    (st : List Usize) : Prop :=
  s.length = n ∧
  (∀ d, Marked s d → Relation.ReflTransGen (REdge E) root d) ∧
  (∀ x ∈ st, Relation.ReflTransGen (REdge E) root x.val) ∧
  (∀ d f, Marked s d → REdge E d f → f < n → Marked s f ∨ ∃ x ∈ st, x.val = f) ∧
  (root < n → Marked s root ∨ ∃ x ∈ st, x.val = root) ∧
  st.length ≤ 1 + markW E s

theorem sum_map_range_getD {α : Type} (f : α → Nat) (E : List α) :
    ((List.range E.length).map fun d => ((E[d]?).map f).getD 0).sum = (E.map f).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < E.length := by simpa using h1
  simp [List.getElem?_eq_getElem hi]

theorem markW_le (E : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (s : List Bool)
    (hl : s.length = E.length) : markW E s ≤ edgeCount E := by
  unfold markW edgeCount
  rw [hl, ← sum_map_range_getD (fun v : alloc.vec.Vec (eval.heap.Seg × Usize) => v.val.length) E]
  apply List.sum_le_sum
  intro d _
  split <;> omega

theorem markC_le (s : List Bool) : markC s ≤ s.length := by
  unfold markC
  calc _ ≤ ((List.range s.length).map fun _ => 1).sum := List.sum_le_sum fun d _ => by split <;> omega
    _ = s.length := by simp

theorem marked_set {s : List Bool} {d e : Nat} (hd : d < s.length) :
    Marked (s.set d true) e ↔ e = d ∨ Marked s e := by
  unfold Marked
  rw [List.getElem?_set]
  by_cases h : d = e
  · subst h; simp [hd]
  · simp [h, Ne.symm h]

theorem markW_set (E : List (alloc.vec.Vec (eval.heap.Seg × Usize))) {s : List Bool} {d : Nat}
    (hd : d < s.length) (hn : ¬ Marked s d) :
    markW E (s.set d true) = markW E s + ((E[d]?).map (·.val.length)).getD 0 := by
  unfold markW
  rw [List.length_set]
  refine sum_range_update _ d _ _ _ hd (fun i hi => ?_) ?_
  · have : Marked (s.set d true) i ↔ Marked s i := by
      rw [marked_set hd]; simp [hi]
    by_cases hm : Marked s i
    · simp [hm, this.mpr hm]
    · have h2 : ¬ Marked (s.set d true) i := fun h => hm (this.mp h)
      simp [hm, h2]
  · have : Marked (s.set d true) d := (marked_set hd).mpr (Or.inl rfl)
    simp [this, hn]

theorem markC_set {s : List Bool} {d : Nat} (hd : d < s.length) (hn : ¬ Marked s d) :
    markC (s.set d true) = markC s + 1 := by
  unfold markC
  rw [List.length_set]
  refine sum_range_update _ d _ _ _ hd (fun i hi => ?_) ?_
  · have : Marked (s.set d true) i ↔ Marked s i := by
      rw [marked_set hd]; simp [hi]
    by_cases hm : Marked s i
    · simp [hm, this.mpr hm]
    · have h2 : ¬ Marked (s.set d true) i := fun h => hm (this.mp h)
      simp [hm, h2]
  · have : Marked (s.set d true) d := (marked_set hd).mpr (Or.inl rfl)
    simp [this, hn]

theorem marked_lt {s : List Bool} {d : Nat} (h : Marked s d) : d < s.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- The loop that pushes the ends of the edges of `d`. -/
theorem sd_inner_spec (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize))) (d : Usize)
    {v : alloc.vec.Vec (eval.heap.Seg × Usize)} (hv : edges.val[d.val]? = some v)
    (stack : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ v.val.length)
    (hroom : stack.val.length + (v.val.length - i.val) < Usize.max) :
    eval.query.graph.site_definitions_loop0_loop0 edges stack d i ⦃ st' =>
      st'.val = stack.val ++ (v.val.drop i.val).map (·.2) ⦄ := by
  unfold eval.query.graph.site_definitions_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => v.val.length - q.2.val)
    (inv := fun q => i.val ≤ q.2.val ∧ q.2.val ≤ v.val.length ∧
      q.1.val ++ (v.val.drop q.2.val).map (·.2) = stack.val ++ (v.val.drop i.val).map (·.2) ∧
      q.1.val.length + (v.val.length - q.2.val) < Usize.max)
  · rintro ⟨st, j⟩ ⟨hij, hj, heq, hr⟩
    dsimp only at hij hj heq hr ⊢
    unfold eval.query.graph.site_definitions_loop0_loop0.body
    rw [slice_at d hv, bind_ok]
    by_cases hlt : j < alloc.vec.Vec.len v
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < v.val.length := (vec_len_lt v j).mp hlt
      obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ x, v.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      step with alloc.vec.Vec.push_spec st x2 (by omega) as ⟨st1, hst1⟩
      step as ⟨j1, hj1⟩
      have hj1' : j1.val = j.val + 1 := by scalar_tac
      have hst1l : st1.val.length = st.val.length + 1 := by rw [hst1]; simp
      refine ⟨by omega, by omega, ?_, by omega, by omega⟩
      rw [hst1, hj1', ← heq, List.drop_eq_getElem_cons hlt']
      have : v.val[j.val] = (x1, x2) := (List.getElem?_eq_some_iff.mp hx).2
      simp [this]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = v.val.length := by
        have := (vec_len_lt v j).not.mp hlt; omega
      rw [this, List.drop_length, List.map_nil, List.append_nil] at heq
      exact heq
  · exact ⟨le_refl _, hi, rfl, hroom⟩

theorem reach_tail {E : List (alloc.vec.Vec (eval.heap.Seg × Usize))} {root d f : Nat}
    (h : Relation.ReflTransGen (REdge E) root d) (he : REdge E d f) :
    Relation.ReflTransGen (REdge E) root f := Relation.ReflTransGen.tail h he

/-- The walk of `site_definitions`. -/
theorem sd_outer_spec (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize))) (n : Usize)
    (root : Nat) (hn : edges.val.length = n.val)
    (hcount : edgeCount edges.val + 1 < Usize.max)
    (is_site : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize)
    (hI : SInv edges.val n.val root is_site.val stack.val) :
    eval.query.graph.site_definitions_loop0 edges n is_site stack ⦃ s =>
      s.val.length = n.val ∧ ∀ dd < n.val,
        (s.val[dd]? = some true ↔ Relation.ReflTransGen (REdge edges.val) root dd) ⦄ := by
  unfold eval.query.graph.site_definitions_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Bool × alloc.vec.Vec Usize =>
      (n.val - markC q.1.val) * (edgeCount edges.val + 2) + q.2.val.length)
    (inv := fun q => SInv edges.val n.val root q.1.val q.2.val)
  · rintro ⟨s, st⟩ hI
    dsimp only at hI ⊢
    obtain ⟨hsl, hsr, hstr, hcl, hroot, hstl⟩ := hI
    unfold eval.query.graph.site_definitions_loop0.body
    simp only [alloc.vec.Vec.is_empty, bind_ok]
    by_cases he : st.val.length = 0
    · have hst : st.val = [] := List.eq_nil_of_length_eq_zero he
      simp only [alloc.vec.Vec.length, he, decide_true, ↓reduceIte, spec_ok]
      refine ⟨hsl, fun dd hdd => ⟨fun h => hsr dd h, fun h => ?_⟩⟩
      suffices H : ∀ x, Relation.ReflTransGen (REdge edges.val) root x → x < n.val → Marked s.val x
        from H dd h hdd
      intro x hx
      induction hx with
      | refl =>
        intro hr
        rcases hroot hr with h | ⟨y, hy, -⟩
        · exact h
        · rw [hst] at hy; cases hy
      | @tail y z hy hyz ih =>
        intro hz
        have hyn : y < n.val := by
          obtain ⟨v, hv, -⟩ := hyz
          rw [← hn]; exact (List.getElem?_eq_some_iff.mp hv).1
        rcases hcl y z (ih hyn) hyz hz with h | ⟨w, hw, -⟩
        · exact h
        · rw [hst] at hw; cases hw
    · simp only [alloc.vec.Vec.length, he, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlen : (alloc.vec.Vec.len st).val = st.val.length := alloc.vec.Vec.len_val st
      obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
        (by simp; omega)
      rw [hi, bind_ok]
      have hiv' : i.val = st.val.length - 1 := by simp at hiv; omega
      obtain ⟨d, hd⟩ : ∃ d, st.val[i.val]? = some d :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [vec_index_ok hd, bind_ok]
      obtain ⟨st1, hst1e, hst1⟩ := spec_imp_exists
        (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl))
      rw [hst1e, bind_ok]
      have hst1' : st1.val = st.val.take i.val := by
        rw [hst1]
        simp [List.resize, Nat.sub_eq_zero_of_le (show i.val ≤ st.val.length by omega)]
      have hsplit : st.val = st1.val ++ [d] := by
        rw [hst1']
        conv_lhs => rw [← List.take_append_drop i.val st.val]
        congr 1
        rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
        have : st.val[i.val] = d := (List.getElem?_eq_some_iff.mp hd).2
        rw [this]
      have hst1l : st1.val.length + 1 = st.val.length := by rw [hsplit]; simp
      have hdr : Relation.ReflTransGen (REdge edges.val) root d.val :=
        hstr d (by rw [hsplit]; simp)
      have hstr1 : ∀ x ∈ st1.val, Relation.ReflTransGen (REdge edges.val) root x.val :=
        fun x hx => hstr x (by rw [hsplit]; simp [hx])
      have hmeas : markC s.val ≤ n.val := hsl ▸ markC_le s.val
      by_cases hdn : d < n
      · have hdn' : d.val < n.val := hdn
        simp only [hdn, ↓reduceIte]
        have hds : d.val < s.val.length := by omega
        obtain ⟨b1, hb1⟩ : ∃ b, s.val[d.val]? = some b := ⟨_, List.getElem?_eq_getElem hds⟩
        rw [vec_index_ok hb1, bind_ok]
        cases b1 with
        | true =>
          simp only [↓reduceIte, spec_ok]
          refine ⟨⟨hsl, hsr, hstr1, fun a f ha hf hfn => ?_, fun hr => ?_, by omega⟩, by omega⟩
          · rcases hcl a f ha hf hfn with h | ⟨y, hy, hyf⟩
            · exact Or.inl h
            · rw [hsplit] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact Or.inr ⟨y, hy, hyf⟩
              · simp only [List.mem_singleton] at hy
                subst hy
                rw [← hyf]
                exact Or.inl hb1
          · rcases hroot hr with h | ⟨y, hy, hyf⟩
            · exact Or.inl h
            · rw [hsplit] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact Or.inr ⟨y, hy, hyf⟩
              · simp only [List.mem_singleton] at hy
                subst hy
                rw [← hyf]
                exact Or.inl hb1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hnm : ¬ Marked s.val d.val := by unfold Marked; rw [hb1]; simp
          obtain ⟨v, hv⟩ : ∃ v, edges.val[d.val]? = some v :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hmw := markW_le edges.val s.val (by omega)
          have hmw' := markW_set edges.val hds hnm
          rw [hv] at hmw'
          simp only [Option.map_some, Option.getD_some] at hmw'
          have hmw2 := markW_le edges.val (s.val.set d.val true) (by simp; omega)
          simp only [alloc.vec.Vec.index_mut_slice_index]
          rw [vec_idx_mut d hb1, bind_ok]
          step with sd_inner_spec edges d hv st1 0#usize (by simp) (by simp; omega) as
            ⟨st2, hst2⟩
          simp only [List.drop_zero] at hst2
          have hset : (s.set d true).val = s.val.set d.val true := by simp
          have hmc := markC_set hds hnm
          refine ⟨⟨?_, fun a ha => ?_, fun x hx => ?_, fun a f ha hf hfn => ?_, fun hr => ?_, ?_⟩,
            ?_⟩
          · rw [hset]; simp [hsl]
          · rw [hset] at ha
            rcases (marked_set hds).mp ha with rfl | ha
            · exact hdr
            · exact hsr a ha
          · rw [hst2] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hstr1 x hx
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact reach_tail hdr ⟨v, hv, y, hy, rfl⟩
          · rw [hset] at ha ⊢
            rcases (marked_set hds).mp ha with rfl | ha
            · obtain ⟨v', hv', y, hy, hyf⟩ := hf
              rw [hv] at hv'
              obtain rfl := Option.some.inj hv'
              refine Or.inr ⟨y.2, ?_, hyf⟩
              rw [hst2]
              exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
            · rcases hcl a f ha hf hfn with h | ⟨y, hy, hyf⟩
              · exact Or.inl ((marked_set hds).mpr (Or.inr h))
              · rw [hsplit] at hy
                rcases List.mem_append.mp hy with hy | hy
                · exact Or.inr ⟨y, by rw [hst2]; exact List.mem_append_left _ hy, hyf⟩
                · simp only [List.mem_singleton] at hy
                  subst hy
                  exact Or.inl ((marked_set hds).mpr (Or.inl hyf.symm))
          · rw [hset]
            rcases hroot hr with h | ⟨y, hy, hyf⟩
            · exact Or.inl ((marked_set hds).mpr (Or.inr h))
            · rw [hsplit] at hy
              rcases List.mem_append.mp hy with hy | hy
              · exact Or.inr ⟨y, by rw [hst2]; exact List.mem_append_left _ hy, hyf⟩
              · simp only [List.mem_singleton] at hy
                subst hy
                exact Or.inl ((marked_set hds).mpr (Or.inl hyf.symm))
          · rw [hst2, hset, hmw']
            simp
            omega
          · rw [hst2, hset, hmc]
            simp only [List.length_append, List.length_map]
            have hmc2 : markC (s.val.set d.val true) ≤ n.val := by
              have := markC_le (s.val.set d.val true); simp at this; omega
            rw [hmc] at hmc2
            have hk : n.val - markC s.val = (n.val - (markC s.val + 1)) + 1 := by omega
            rw [hk, Nat.add_mul]
            have : v.val.length ≤ edgeCount edges.val := by omega
            omega
      · simp only [hdn, ↓reduceIte, spec_ok]
        have hdn' : n.val ≤ d.val := Nat.le_of_not_lt hdn
        refine ⟨⟨hsl, hsr, hstr1, fun a f ha hf hfn => ?_, fun hr => ?_, by omega⟩, by omega⟩
        · rcases hcl a f ha hf hfn with h | ⟨y, hy, hyf⟩
          · exact Or.inl h
          · rw [hsplit] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact Or.inr ⟨y, hy, hyf⟩
            · simp only [List.mem_singleton] at hy
              subst hy; omega
        · rcases hroot hr with h | ⟨y, hy, hyf⟩
          · exact Or.inl h
          · rw [hsplit] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact Or.inr ⟨y, hy, hyf⟩
            · simp only [List.mem_singleton] at hy
              subst hy; omega
  · exact hI

/-- An edge of `site_edges` is a site edge. -/
theorem edgeOk_siteEdge {P : Program} {A : Annotations} {d : Nat} {x : eval.heap.Seg × Usize}
    (h : EdgeOk P A d x) : SiteEdge P A d x.2.val := by
  rcases h with ⟨nm, -, l, args, h⟩ | ⟨lab, D, m, -, hD, hm, hg, ht⟩
  · exact Or.inl ⟨nm.val, l, args, h⟩
  · exact Or.inr ⟨D, lab.val, m, hD, hm, hg, ht⟩

/-- `site_definitions` marks the site definitions (`Hnf.SiteDef`), given the edges that
`site_edges_spec` says. -/
theorem site_definitions_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (hn : ctx.program.definitions.val.length = P.definitions.length)
    (hroot : ctx.program.root.val = P.root)
    (hlen : edges.val.length = P.definitions.length)
    (hok : ∀ d v, edges.val[d]? = some v → ∀ x ∈ v.val, EdgeOk P A d x)
    (hall : ∀ d f, SiteEdge P A d f → ∃ v, edges.val[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    (hcount : edgeCount edges.val + 1 < Usize.max) :
    eval.query.graph.site_definitions ctx edges ⦃ s =>
      s.val.length = P.definitions.length ∧
      ∀ dd < P.definitions.length, (s.val[dd]? = some true ↔ SiteDef P A dd) ⦄ := by
  have heq : ∀ a b, REdge edges.val a b ↔ SiteEdge P A a b := by
    intro a b
    constructor
    · rintro ⟨v, hv, x, hx, rfl⟩
      exact edgeOk_siteEdge (hok a v hv x hx)
    · intro h
      exact hall a b h
  have hreach : ∀ dd, Relation.ReflTransGen (REdge edges.val) P.root dd ↔
      Relation.ReflTransGen (SiteEdge P A) P.root dd := by
    intro dd
    constructor
    · exact Relation.ReflTransGen.mono (fun a b h => (heq a b).mp h) P.root dd
    · exact Relation.ReflTransGen.mono (fun a b h => (heq a b).mpr h) P.root dd
  unfold eval.query.graph.site_definitions
  have hnl : (alloc.vec.Vec.len ctx.program.definitions).val = P.definitions.length := by
    rw [alloc.vec.Vec.len_val]; exact hn
  dsimp only
  obtain ⟨is0, his0e, his0, -⟩ := spec_imp_exists (alloc.vec.from_elem_spec core.clone.CloneBool
    false (alloc.vec.Vec.len ctx.program.definitions) (by rfl))
  rw [his0e, bind_ok]
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) ctx.program.root
    (by simp; scalar_tac) as ⟨st0, hst0⟩
  have hI : SInv edges.val (alloc.vec.Vec.len ctx.program.definitions).val P.root is0.val st0.val := by
    have hnm : ∀ d, ¬ Marked is0.val d := by
      intro d h
      unfold Marked at h
      rw [his0, List.getElem?_replicate] at h
      split at h <;> simp at h
    refine ⟨by rw [his0]; simp, fun d h => (hnm d h).elim, fun x hx => ?_,
      fun a f ha => (hnm a ha).elim, fun _ => Or.inr ⟨ctx.program.root, ?_, hroot⟩, ?_⟩
    · rw [hst0] at hx
      simp at hx
      subst hx
      rw [hroot]
    · rw [hst0]; simp
    · rw [hst0]; simp
  refine spec_mono (sd_outer_spec edges _ P.root (by rw [hlen, hnl]) hcount is0 st0 hI) ?_
  rintro s ⟨hsl, hs⟩
  refine ⟨by rw [hsl, hnl], fun dd hdd => ?_⟩
  rw [hs dd (by rw [hnl]; exact hdd), hreach, siteDef_iff_reach]

end Lemma.Link.RoomUnit
