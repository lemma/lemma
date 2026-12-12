module
public import Proofs.Query.RoomCountCntReadBounds
public import Proofs.Query.RoomCountCntFin
public import Proofs.Query.RustWorldRulesKey

/-! Local counts of far places and their occurrence charges in the widening world. -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.BoundProof Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits}
  {ch : Key → Key} {π₀ π : Place} {rec : Place → ARec → Prop}

/-- Only noncanonical sources outside the supplied amount charge contribute far places. -/
theorem restOf_atMost {S : Set Place} {m n : Nat}
    (hS : AtMost S m)
    (hsrc : ∀ τ, MayReadOwn w π τ ∨ ElemFar w π τ →
      ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ → τ ∈ S)
    (hrec : ∀ τ ∈ S, AtMost {σ | σ = τ ∨ ∃ a, rec τ a ∧ σ ∈ a.reads ++ a.families} n)
    (hens : ∀ τ, MayReadOwn w π τ ∨ ElemFar w π τ → Ens .query w ch π₀ τ) :
    AtMost (RestOf w ch π₀ rec π) (m * n) := by
  refine (hS.biUnion hrec).mono (fun σ hσ => ?_) le_rfl
  rcases hσ with ⟨hnc, hns, hr | hf | ⟨τ, a, hτ, hτc, ha, hmem⟩⟩
  · exact ⟨σ, hsrc σ (Or.inl hr) hnc (fun h => hns (Or.inl h)), Or.inl rfl⟩
  · exact ⟨σ, hsrc σ (Or.inr hf) hnc (fun h => hns (Or.inl h)), Or.inl rfl⟩
  · exact ⟨τ, hsrc τ hτ hτc (fun h => hns (Or.inr ⟨τ, a, hens τ hτ, h, ha, hmem⟩)),
      Or.inr ⟨a, ha, hmem⟩⟩

/-- A place has no far places when each source is canonical or belongs to the supplied walk. -/
theorem restOf_eq_empty
    (hsrc : ∀ τ, MayReadOwn w π τ ∨ ElemFar w π τ → Canon w ch 0 τ τ ∨ SupWalk w τ)
    (hens : ∀ τ, MayReadOwn w π τ ∨ ElemFar w π τ → Ens .query w ch π₀ τ) :
    RestOf w ch π₀ rec π = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro σ ⟨hnc, hns, hr | hf | ⟨τ, a, hτ, hτc, ha, hmem⟩⟩
  · exact (hsrc σ (Or.inl hr)).elim hnc (fun h => hns (Or.inl h))
  · exact (hsrc σ (Or.inr hf)).elim hnc (fun h => hns (Or.inl h))
  · exact (hsrc τ hτ).elim hτc (fun h => hns (Or.inr ⟨τ, a, hens τ hτ, h, ha, hmem⟩))

/-- If every source stays on the instance path, none of its records is charged as far. -/
theorem restOf_samePath (hfx : FixedFrom w ch 0 (Place.path π))
    (hread : ∀ τ, MayReadOwn w π τ → Place.path τ = Place.path π)
    (hfar : ∀ τ, ¬ ElemFar w π τ) : RestOf w ch π₀ rec π = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  have hc : ∀ τ, (MayReadOwn w π τ ∨ ElemFar w π τ) → Canon w ch 0 τ τ := by
    rintro τ (hr | hf)
    · exact canonical_samePath hfx (hread τ hr)
    · exact (hfar τ hf).elim
  rintro σ ⟨hnc, -, hr | hf | ⟨τ, a, hτ, hτc, ha, hmem⟩⟩
  · exact hnc (hc σ (Or.inl hr))
  · exact hnc (hc σ (Or.inr hf))
  · exact hτc (hc τ hτ)

/-- The forms that only read within their instance have no far places. -/
theorem restOf_local {Φ : Frame} {e : Expr}
    (hfx : FixedFrom w ch 0 (Place.path ⟨Φ, e⟩))
    (hgiven : ∀ l fb, e ≠ .given l fb) (hbinder : ∀ k, e ≠ .binder k)
    (hproj : ∀ x l ds ty, e ≠ .project x l ds ty)
    (hpick : e.picksFrom? = none) (hkey : ∀ x, e ≠ .unique x ∧ e ≠ .index x)
    (hunit : ∀ fs, e ≠ .unit fs) :
    RestOf w ch π₀ rec ⟨Φ, e⟩ = ∅ := by
  refine restOf_samePath hfx (fun τ hr => ?_) (fun τ hf => ?_)
  · cases read_class hgiven hr with
    | part => rfl
    | size => rfl
    | «name» => rfl
    | binder he => exact (hbinder _ he).elim
    | member he => exact (hproj _ _ _ _ he).elim
    | cond => rfl
    | body0 => rfl
    | elem0 he => exact (hbinder _ he).elim
    | usize he => exact (hunit _ he).elim
    | pick hx =>
      rcases hx with hx | hx | hx
      · rw [hpick] at hx
        cases hx
      · exact ((hkey _).1 hx).elim
      · exact ((hkey _).2 hx).elim
    | key hx =>
      rcases hx with hx | hx
      · exact ((hkey _).1 hx).elim
      · exact ((hkey _).2 hx).elim
  · cases hf with
    | member => exact hproj _ _ _ _ rfl
    | picked hx => rw [hpick] at hx; cases hx
    | head => simp [Expr.picksFrom?] at hpick
    | tail => simp [Expr.picksFrom?] at hpick
    | found => simp [Expr.picksFrom?] at hpick

/-- The fallback of a given stays at its frame. A bound argument stays on a prefix of
the canonical instance path, so it and the image of its record are also outside this charge. -/
theorem restOf_given_unsupplied {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hfx : FixedFrom w ch 0 (Place.path ⟨Φ, .given l fb⟩))
    (hreq : w.ctx.req (Φ.keyOf l) = none)
    (harg : ∀ e Ψ, Φ.instance.argument l = some (.pending e Ψ) →
      Ψ.instance.path <+: Φ.instance.path)
    (hens : ∀ τ, MayReadOwn w ⟨Φ, .given l fb⟩ τ ∨ ElemFar w ⟨Φ, .given l fb⟩ τ →
      Ens .query w ch π₀ τ) :
    RestOf w ch π₀ rec ⟨Φ, .given l fb⟩ = ∅ := by
  refine restOf_eq_empty (fun τ h => Or.inl ?_) hens
  rcases h with hr | hf
  · rcases given_read_cases hreq hr with ⟨t, ht, hm⟩ | ⟨hn, e, hfb, rfl⟩
    · cases t with
      | ready => simp [Thunk.reads] at hm
      | pending x Ψ =>
        simp only [Thunk.reads, List.mem_singleton] at hm
        subst τ
        obtain ⟨tail, hpath⟩ := harg x Ψ ht
        apply canon_of_fixedFrom
        intro n hn hlt
        have hle := hn.le_length
        change Ψ.instance.path ++ tail = Φ.instance.path at hpath
        have hroot : RootAt (Φ.instance.path) n := by
          rw [← hpath]
          exact (rootAt_append hle).mpr hn
        have hf := hfx n hroot hlt
        change Sited w (Φ.instance.path.take n) ∧ ch (Φ.instance.path.take n) =
          Φ.instance.path.take n at hf
        rw [← hpath, List.take_append_of_le_length hle] at hf
        exact hf
    · exact canonical_samePath hfx rfl
  · cases hf with
    | picked hx => simp [Expr.picksFrom?] at hx

/-- The noncanonical sources of a projection are members at instances of the operand.
The selected members and the images of their records share the materialization charge. -/
theorem restOf_project_atMost {Φ : Frame} {x : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
    {k : Cnt} {m : Nat}
    (hfx : FixedFrom w ch 0 (Place.path ⟨Φ, .project x l ds ty⟩))
    (hk : CntB w ⟨Φ, x⟩ k)
    (hrec : ∀ τ ∈ MemberFar w ⟨Φ, .project x l ds ty⟩,
      AtMost {σ | σ = τ ∨ ∃ a, rec τ a ∧ σ ∈ a.reads ++ a.families} m)
    (hens : ∀ τ, MayReadOwn w ⟨Φ, .project x l ds ty⟩ τ ∨
      ElemFar w ⟨Φ, .project x l ds ty⟩ τ → Ens .query w ch π₀ τ) :
    AtMost (RestOf w ch π₀ rec ⟨Φ, .project x l ds ty⟩) (k.v * m) := by
  have hc := member_atMost (w := w) (Φ := Φ) (e := .project x l ds ty) (K := fun _ => k)
    (fun i y hi _ => by
      have hy : y = x := by
        simpa [Expr.parts] using List.mem_of_getElem? hi
      subst y
      exact hk)
  have hc' : AtMost (MemberFar w ⟨Φ, .project x l ds ty⟩) k.v := by
    refine hc.mono ?_ (by simp [cMember])
    rintro σ ⟨Ψ, y, l', ds', ty', j, D, mm, he, hj, hD, hm, rfl⟩
    cases he
    exact ⟨x, l, ds, ty, j, D, mm, rfl, hj, hD, hm, rfl⟩
  refine restOf_atMost hc' (fun τ h hnc _ => ?_) hrec hens
  rcases h with hr | hf
  · cases read_class (fun k fb h => by cases h) hr with
    | part => exact (hnc (canonical_samePath hfx rfl)).elim
    | size he => cases he
    | «name» he => cases he
    | binder he => cases he
    | member he hj hD hm =>
      cases he
      exact ⟨Φ, x, l, ds, ty, _, _, _, rfl, hj, hD, hm, rfl⟩
    | cond hb => simp [Expr.bodyOp?] at hb
    | body0 hb => simp [Expr.bodyOp?] at hb
    | pick hx => rcases hx with h | h | h <;> cases h
    | elem0 he => cases he
    | key hx => rcases hx with h | h <;> cases h
    | usize he => cases he
  · cases hf with
    | member hj hD hm => exact ⟨Φ, x, l, ds, ty, _, _, _, rfl, hj, hD, hm, rfl⟩
    | picked hx => simp [Expr.picksFrom?] at hx

/-- The noncanonical sources of a pick are pending elements of its operand. -/
theorem restOf_pick_atMost {Φ : Frame} {e l : Expr} {k : Cnt} {m : Nat}
    (hp : e.picksFrom? = some l) (hfx : FixedFrom w ch 0 (Place.path ⟨Φ, e⟩))
    (hk : CntB w ⟨Φ, l⟩ k)
    (hrec : ∀ τ ∈ ElemPl w ⟨Φ, l⟩,
      AtMost {σ | σ = τ ∨ ∃ a, rec τ a ∧ σ ∈ a.reads ++ a.families} m)
    (hens : ∀ τ, MayReadOwn w ⟨Φ, e⟩ τ ∨ ElemFar w ⟨Φ, e⟩ τ → Ens .query w ch π₀ τ) :
    AtMost (RestOf w ch π₀ rec ⟨Φ, e⟩) (k.el * m) := by
  have hng : ∀ j fb, e ≠ .given j fb := fun j fb he => by
    simp [he, Expr.picksFrom?] at hp
  refine restOf_atMost hk.el (fun τ h hnc _ => ?_) hrec hens
  rcases h with hr | hf
  · cases read_class hng hr with
    | part => exact (hnc (canonical_samePath hfx rfl)).elim
    | size he => simp [he, Expr.picksFrom?] at hp
    | «name» he => simp [he, Expr.picksFrom?] at hp
    | binder he => simp [he, Expr.picksFrom?] at hp
    | member he => simp [he, Expr.picksFrom?] at hp
    | cond => exact (hnc (canonical_samePath hfx rfl)).elim
    | body0 => exact (hnc (canonical_samePath hfx rfl)).elim
    | elem0 he => simp [he, Expr.picksFrom?] at hp
    | key hx => rcases hx with he | he <;> simp [he, Expr.picksFrom?] at hp
    | usize he => simp [he, Expr.picksFrom?] at hp
    | pick hx ht hσ =>
      rcases hx with hx | he | he
      · rw [hp] at hx
        cases hx
        exact thunk_reads_elemPl ht hσ
      · simp [he, Expr.picksFrom?] at hp
      · simp [he, Expr.picksFrom?] at hp
  · cases hf with
    | member => simp [Expr.picksFrom?] at hp
    | picked hx ht =>
      rw [hp] at hx
      cases hx
      exact ht
    | head hl hv =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hp
      subst hp
      exact .list hl hv List.mem_cons_self
    | tail hl hv ht =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hp
      subst hp
      exact .list hl hv (List.mem_of_getLast? ht)
    | found hl hv ht =>
      simp only [Expr.picksFrom?, Option.some.injEq] at hp
      subst hp
      exact .list hl hv (List.mem_of_getElem? ht)

/-- The noncanonical sources of a unit expression are the sizes of its factors. Each
size contributes at most itself and its row to the far places. -/
theorem restOf_unit_atMost {Φ : Frame} {fs : List (Expr × Nat × Nat × Int)} {K : Nat → Cnt}
    (hfx : FixedFrom w ch 0 (Place.path ⟨Φ, .unit fs⟩))
    (hK : ∀ i x, (Expr.unit fs).parts[i]? = some x → CntB w ⟨Φ, x⟩ (K i))
    (hrep : ∀ τ a, rec τ a → ARec.Rep w τ a)
    (hsize : SizeFamsRec w rec)
    (hens : ∀ τ, MayReadOwn w ⟨Φ, .unit fs⟩ τ ∨ ElemFar w ⟨Φ, .unit fs⟩ τ →
      Ens .query w ch π₀ τ) :
    AtMost (RestOf w ch π₀ rec ⟨Φ, .unit fs⟩) (cUsize K (.unit fs) * 2) := by
  refine restOf_atMost (usize_atMost (fun i x hi _ => hK i x hi)) (fun τ h hnc _ => ?_) ?_ hens
  · rcases h with hr | hf
    · cases read_class (fun k fb h => by cases h) hr with
      | part => exact (hnc (canonical_samePath hfx rfl)).elim
      | size he => cases he
      | «name» he => cases he
      | binder he => cases he
      | member he => cases he
      | cond hb => simp [Expr.bodyOp?] at hb
      | body0 hb => simp [Expr.bodyOp?] at hb
      | pick hx => rcases hx with h | h | h <;> cases h
      | elem0 he => cases he
      | key hx => rcases hx with h | h <;> cases h
      | usize he hf hj =>
        cases he
        exact ⟨fs, _, _, rfl, hf, hj, rfl⟩
    · cases hf with
      | picked hx => simp [Expr.picksFrom?] at hx
  · rintro τ ⟨fs', f, j, he, hf, hj, rfl⟩
    have hc : AtMost {σ | SizeRow w ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ σ} 1 :=
      AtMost.sub_one fun _ h _ h' => sizeRow_unique h h'
    refine ((AtMost.singleton (⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ : Place)).union hc).mono
      (fun σ hσ => ?_) le_rfl
    rcases hσ with h | ⟨a, ha, hmem⟩
    · exact Or.inl h
    · rcases List.mem_append.mp hmem with hr | hf
      · exact Or.inr (rep_size_reads (hrep _ a ha) σ hr)
      · exact hsize _ a _ _ _ ha rfl σ hf

/-- The weights lifted to one frame of a node contribute at most one place's weight. -/
theorem node_sum_le_of_frame {lf : Place → Place} {s : Finset Place}
    (hinj : Set.InjOn lf (↑s : Set Place))
    {n : Expr × Nat × Bool × Ann × Finset Frame} {r : Place → Nat}
    (b : Frame → Nat)
    (hb : ∀ Φ ∈ n.2.2.2.2, ∀ π ∈ s, lf π = ⟨Φ, n.1⟩ → r π ≤ b Φ) :
    (n.2.2.2.2.toList.map fun Φ =>
      ∑ π ∈ s.filter (fun π => lf π = ⟨Φ, n.1⟩), r π).sum ≤
      (n.2.2.2.2.toList.map b).sum := by
  refine list_sum_le _ _ _ fun Φ hΦ => ?_
  let t := s.filter fun π => lf π = ⟨Φ, n.1⟩
  have ht : t.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    obtain ⟨hxS, hxe⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hye⟩ := Finset.mem_filter.mp hy
    exact hinj hxS hyS (hxe.trans hye.symm)
  calc
    ∑ π ∈ t, r π ≤ ∑ _π ∈ t, b Φ :=
      Finset.sum_le_sum fun π hπ =>
        hb Φ (Finset.mem_toList.mp hΦ) π (Finset.mem_filter.mp hπ).1 (Finset.mem_filter.mp hπ).2
    _ = t.card * b Φ := by simp
    _ ≤ b Φ := by simpa using Nat.mul_le_mul_right (b Φ) ht


/-- The occurrence paired with a widening node applies to every canonical place lifted
into it. The weight proof can use the site's legitimacy and the positional environments. -/
theorem query_node_weight {c : Ctx} {es : List Entry} {e : Entry} {s : Finset Place}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec)
    {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d)
    {x : (Expr × Nat × Bool × Ann × Finset Frame) × Occ}
    (hx : x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A s d)
      (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro))
    {r : Place → Nat} (b : Frame → Nat)
    (hb : NodePos (c.widening A L) A liftF x.1 x.2 →
      ∀ Φ ∈ x.1.2.2.2.2, ∀ π ∈ s, liftP π = ⟨Φ, x.1.1⟩ →
        GoodP (c.widening A L) A π → HoldF (LegitA (c.widening A L) A) π.frame → r π ≤ b Φ) :
    (x.1.2.2.2.2.toList.map fun Φ =>
      ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩), r π).sum ≤
      (x.1.2.2.2.2.toList.map b).sum := by
  have hN : ∀ (key : Key) n, (c.widening A L).ctx.req key = some (.rows n) → n ≤ L.rows :=
    hN_of_reqRowsIn hS.intake.2.2
  have hpos := rootNodes_pos (famW_widening hS) L.rows hN (le_refl _) false
    (gMemo (c.widening A L) A) liftOK_liftF hD hro
    (instS_defn (w := c.widening A L) (A := A) s d)
    (c.prog.framesOf A L.rows d) (c.prog.framesOf A L.rows d)
  have hxp := forall₂_mem_zip hpos x hx
  refine node_sum_le_of_frame (lift_widening hS hT he hch hrep s hs).1 b
    (fun Φ hΦ π hπ hl => ?_)
  obtain ⟨hg, hcw⟩ := ids_cw_widening hS hT he hch hrep (hs π hπ).1
  exact hb hxp Φ hΦ π hπ hl hg (legitA_of_cw hcw)

end Lemma.Link.RoomCount.CntS

namespace Lemma.Link.QueryWorld

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place} {T : List Key} {wid : Bool}

/-- The non-given program records in the query table fit the planner's record maximum. -/
theorem finRec_query_reads_le_rrmax {c : Ctx} {A : Annotations} {L : Limits}
    {es : List Entry} {e : Entry} {ch : Key → Key}
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (hch : ClassChoice (c.widening A L) ch)
    (hW : WorldRep nodes heap W (c.widening A L) wid ps T) {Φ : Frame} {x : Expr} {a : ARec}
    (hπ : Ids .query (c.widening A L) ch e.place (FinRec nodes W heap ps) ⟨Φ, x⟩)
    (ha : FinRec nodes W heap ps ⟨Φ, x⟩ a) (hs : ¬ x.IsSizeOf)
    (hng : ∀ l fb, x ≠ .given l fb) :
    a.reads.length ≤ rrmax c.prog A L.rows := by
  obtain ⟨os, ann, S⟩ := query_site hS hT he hch (fun _ _ h => finRec_exact hW h) hπ hs
  exact finRec_reads_le hW ha
    (reads_le_rrmax (Lemma.Ir.QueryDepthW.Family.famW_widening hS) L.rows
      (hN_of_reqRowsIn hS.intake.2.2) (le_refl _) S hs hng)

end Lemma.Link.QueryWorld
