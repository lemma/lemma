module
public import Proofs.QueryFiniteReadsChain

/-! The `given`: its argument, the value the request supplies
(`ReadsSup`, finitely many places by `QueryFiniteReadsChain`), its fallback, and what reading a unit
that a value of its shape may name may read (`UnitReads`): the places on the way to an instance, of
which there are finitely many chains (`finChains`, part (c)), the size of a unit of the program in
it, and its members. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## The units of a program -/

/-- The measures and units that some definition of the program has a size for. -/
def finBSizeKeys (P : Program) : Set (Nat × Nat) :=
  {mu | ∃ (dd : Nat) (e : Expr), (P.definitions[dd]?).bind (fun D : Definition => D.size mu.1 mu.2) = some e}

theorem finB_sizeKeys_finite (P : Program) : (finBSizeKeys P).Finite := by
  refine (Set.Finite.biUnion (List.finite_toSet P.definitions) fun D _ =>
    Set.Finite.biUnion (List.finite_toSet D.tables) fun t _ =>
      List.finite_toSet (t.rows.map fun r => (t.measure, r.name))).subset ?_
  rintro ⟨m, u⟩ ⟨dd, e, he⟩
  obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
  unfold Definition.size at hsz
  obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.mp hsz
  obtain ⟨r, hr', -⟩ := Option.map_eq_some_iff.mp hr
  have htm : t.measure = m := by simpa using List.find?_some ht
  have hrn : r.name = u := by simpa using List.find?_some hr'
  refine Set.mem_biUnion (List.mem_of_getElem? hD) (Set.mem_biUnion
    (List.mem_of_find?_eq_some ht) ?_)
  subst htm hrn
  exact List.mem_map_of_mem (f := fun r : UnitRow => (t.measure, r.name))
    (List.mem_of_find?_eq_some hr')

/-! ## Reading a unit along a path in the world -/

/-- The chains of `AInstanceAt` whose places `π` reads. -/
def finBChains (w : World) (π : Place) : Set (Key × Instance × List Place) :=
  {x | AInstanceAt w x.1 x.2.1 x.2.2 ∧ ∀ ρ ∈ x.2.2, MayRead' w π ρ}

/-- What reading a unit at a path may read, from `π`: the places on the way to an instance whose
places `π` reads, a size of the program in it, or a member of it. -/
def finBUnitCover (w : World) (π : Place) : Set Place :=
  ⋃ x ∈ finBChains w π, ({ρ | ρ ∈ x.2.2} ∪
    (⋃ mu ∈ finBSizeKeys w.ctx.prog, {(⟨x.2.1.sizeFrame, .sizeOf mu.1 mu.2⟩ : Place)}) ∪
    finBMembers w.ctx.prog x.2.1)

theorem finB_unitCover_finite {π : Place} (hC : (finBChains w π).Finite) :
    (finBUnitCover w π).Finite :=
  Set.Finite.biUnion hC fun x _ => ((List.finite_toSet x.2.2).union (Set.Finite.biUnion
    (finB_sizeKeys_finite w.ctx.prog) fun _ _ => Set.finite_singleton _)).union
      (finB_members_finite w.ctx.prog x.2.1)

theorem finB_unitReads_mem {π : Place} {f : Key × Nat × Nat × Int} {rs : List Place}
    (h : UnitReads w f rs) (hm : ∀ ρ ∈ rs, MayRead' w π ρ)
    (hsk : (f.2.1, f.2.2.1) ∈ finBSizeKeys w.ctx.prog) : ∀ ρ ∈ rs, ρ ∈ finBUnitCover w π := by
  cases h with
  | @size f κ i rs0 _ hi =>
    intro ρ hρ
    refine Set.mem_biUnion (x := (κ, i, rs0))
      ⟨hi, fun r h' => hm r (List.mem_append_left _ h')⟩ ?_
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact Or.inl (Or.inl hρ)
    · simp only [List.mem_singleton] at hρ
      exact Or.inl (Or.inr (Set.mem_biUnion hsk hρ))
  | @list f κ q rest i rs0 l j D m _ _ hi hD hm' _ =>
    intro ρ hρ
    refine Set.mem_biUnion (x := (κ, i, rs0))
      ⟨hi, fun r h' => hm r (List.mem_append_left _ h')⟩ ?_
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact Or.inl (Or.inl hρ)
    · simp only [List.mem_singleton] at hρ
      exact Or.inr ⟨D, l, m, hD, hm', hρ⟩

/-- A unit that a value of the shape of a member names has a size in the program. -/
theorem finB_sizeKey_of {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal} (h : Shape c d l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) : (f.2.1, f.2.2.1) ∈ finBSizeKeys c.prog := by
  obtain ⟨dd, e, -, he, -⟩ := (RKP.shape_names h hf).1
  exact ⟨dd, e, he⟩

/-! ## The `given` -/

theorem finB_reads_given (hR : RankedWorld w A) (hC : finChains w A) {Φ : Frame} {l : Nat}
    {fb : Option Expr} (hg : GoodP w A ⟨Φ, .given l fb⟩) (hIH : finIH w A ⟨Φ, .given l fb⟩) :
    (finBReads w ⟨Φ, .given l fb⟩).Finite := by
  have hCh : (finBChains w ⟨Φ, .given l fb⟩).Finite := hC _ hg hIH
  refine ((((finB_parts_finite Φ (.given l fb)).union (Set.Finite.biUnion
      (fin_option (Φ.instance.argument l) id) fun t _ => List.finite_toSet t.reads)).union
    (Set.Finite.biUnion (fin_option (w.ctx.req (Φ.instance.path ++ [.label l])) id) fun rv _ =>
      finB_supCover_finite hR hIH rv)).union (finB_unitCover_finite hCh)).subset ?_
  rintro ρ ⟨M, rs, o, h, hr, hρ⟩
  have hlow := fun x (hx : x ∈ rs) => finB_low hR hg h hr hx
  have hmr : ∀ x ∈ rs, MayRead' w ⟨Φ, .given l fb⟩ x := fun x hx => MayRead'.step h hr hx
  cases h with
  | step hs =>
    cases hs with
    | givenBound hb hF =>
      rw [Lemma.Ir.QuerySimStepList.forces_reads hF] at hρ
      exact Or.inl (Or.inl (Or.inr (Set.mem_biUnion ⟨_, hb, rfl⟩ hρ)))
    | givenSupplied _ _ _ hreq hRS =>
      exact Or.inl (Or.inr (Set.mem_biUnion ⟨_, hreq, rfl⟩
        (finB_readsSup_mem hRS hr hlow ρ hρ)))
    | givenFallback =>
      simp only [List.mem_singleton] at hρ
      exact Or.inl (Or.inl (Or.inl ⟨_, by simp [Expr.parts], hρ⟩))
    | givenPresent => simp at hρ
  | supplied => simp at hρ
  | openReads _ _ _ _ hsh hf hu =>
    exact Or.inr (finB_unitReads_mem hu hmr (finB_sizeKey_of hsh hf) ρ hρ)
  | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx

/-! ## Reading a supplied value in the world -/

theorem finB_supReads (hC : finChains w A) : finSupReads w A := by
  intro π hg hIH
  have hCh : (finBChains w π).Finite := hC _ hg hIH
  refine (finB_unitCover_finite hCh).subset ?_
  rintro ρ ⟨Φ, l, fb, D, m, rv, f, rs, rfl, hb, hD, hm, hreq, hsh, hf, hu, hρ⟩
  exact finB_unitReads_mem hu (fun x hx => MayRead'.supplied hb hD hm hreq hsh hf hu hx)
    (finB_sizeKey_of hsh hf) ρ hρ

/-! ## The rule of a place -/

theorem finB_stepReads (hR : RankedWorld w A) (hC : finChains w A) : finStepReads w A := by
  intro π hg hIH
  show (finBReads w π).Finite
  obtain ⟨Φ, e⟩ := π
  cases e with
  | boolean => exact finB_reads_simple (Or.inl ⟨_, rfl⟩)
  | number => exact finB_reads_simple (Or.inr (Or.inl ⟨_, rfl⟩))
  | text => exact finB_reads_simple (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
  | self => exact finB_reads_simple (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | apply => exact finB_reads_simple (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩)))))
  | list => exact finB_reads_simple (by simp)
  | prim => exact finB_reads_simple (by simp)
  | range => exact finB_reads_simple (by simp)
  | isVeto x =>
    refine finB_partsOnly fun M rs o h ρ hρ => ?_
    have hs := finB_step_or h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    cases hs
    exact ⟨x, by simp [Expr.parts], List.mem_singleton.mp hρ⟩
  | lower => exact finB_reads_simple (by simp)
  | upper => exact finB_reads_simple (by simp)
  | member => exact finB_reads_simple (by simp)
  | and => exact finB_reads_simple (by simp)
  | or => exact finB_reads_simple (by simp)
  | choose => exact finB_reads_simple (by simp)
  | violate => exact finB_reads_simple (by simp)
  | append => exact finB_reads_simple (by simp)
  | top => exact finB_reads_simple (by simp)
  | lookup => exact finB_reads_simple (by simp)
  | «name» => exact finB_reads_name
  | binder => exact finB_reads_binder
  | sizeOf => exact finB_reads_sizeOf
  | project => exact finB_reads_project hR hg hIH
  | unit => exact finB_reads_unit hR hg hIH
  | given => exact finB_reads_given hR hC hg hIH
  | map => exact finB_reads_listOp hR rfl hg hIH
  | filter => exact finB_reads_listOp hR rfl hg hIH
  | sort => exact finB_reads_listOp hR rfl hg hIH
  | find => exact finB_reads_listOp hR rfl hg hIH
  | any => exact finB_reads_listOp hR rfl hg hIH
  | all => exact finB_reads_listOp hR rfl hg hIH
  | sum => exact finB_reads_listOp hR rfl hg hIH
  | product => exact finB_reads_listOp hR rfl hg hIH
  | first => exact finB_reads_first hR hg hIH
  | last => exact finB_reads_last hR hg hIH
  | unique => exact finB_reads_keys hR (Or.inl rfl) hg hIH
  | index => exact finB_reads_keys hR (Or.inr rfl) hg hIH

end Rank

end QueryDepthW

end Lemma.Ir
