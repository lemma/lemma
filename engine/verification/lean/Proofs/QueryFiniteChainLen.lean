module
public import Proofs.ApplicationFirst
public import Proofs.QueryFiniteParts
public import Proofs.QueryTwoPin
public import Proofs.Order

/-! The length of a chain (`finChainLen`): the key of an instance that `AInstanceAt`
reaches passes through at most one row more than a good place's path may (`World.rowDepth`), and
between two rows it applies definitions of strictly smaller numbers (`Program.dnum`, from
`Program.Acyclic`), so at most as many as the program has definitions. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-- The instance that `AInstanceAt` reaches is at its key. -/
theorem _root_.Lemma.Ir.AInstanceAt.path_eq {w : World} {p : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w p i rs) : i.path = p := by
  cases h with
  | root => rfl
  | app _ _ _ hp => exact hp
  | row _ _ _ _ _ _ hp => exact hp

/-- A row adds a row to a key. -/
theorem finC_rows_row (k : Key) (l j : Nat) :
    Key.rows (k ++ [.label l, .position j]) = Key.rows k + 1 := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

/-- An application adds no row to a key. -/
theorem finC_rows_app (k : Key) (n : Nat) : Key.rows (k ++ [.application n]) = Key.rows k := by
  simpa using RKB.rows_app k n []

/-- The number of a definition is at most the number of definitions. -/
theorem finC_dnum_le (P : Program) (A : Annotations) (d : Nat) :
    P.dnum A d ≤ P.definitions.length := by
  unfold Program.dnum reachCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-- The application with a name in a definition, in the evidence of a plan, is an application of a
definition that the definition applies. -/
theorem finC_applies {P : Program} {A : Annotations} (hsh : Shaped P A) {d n : Nat}
    {l : Option Nat} {e : Expr} (h : (Evidence.ofPlan P A).application d n = some (l, e)) :
    ∃ f args, e = .apply f n args ∧ P.Applies A d f := by
  change P.application A d n = some (l, e) at h
  have hs := Program.application_at hsh h
  obtain ⟨D, hD, r, hr, -, o, ho, -, hoe, f, args, he⟩ := hs
  refine ⟨f, args, he, ⟨(d, f, args, o.2.1, o.2.2), ?_, rfl, rfl⟩⟩
  unfold Program.applications
  refine List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hD, ?_⟩
  refine List.mem_filterMap.mpr ⟨o, ?_, ?_⟩
  · unfold Definition.occs Definition.roots
    exact List.mem_flatMap.mpr ⟨r.2, List.mem_map_of_mem hr, ho⟩
  · simp only
    rw [hoe, he]

/-- The rows and applications of the key of a chain: each application lowers the number of the
definition of the instance, each row adds two parts and at most the number of definitions. -/
theorem finC_inv {w : World} {A : Annotations} (hsh : Shaped w.ctx.prog A) (hsc : Scoped w.ctx.prog A)
    (hann : w.ctx.ann = A) :
    ∀ {κ : Key} {i : Instance} {rs : List Place}, AInstanceAt w κ i rs →
      κ.length + w.ctx.prog.dnum A i.definition ≤
        Key.rows κ * (w.ctx.prog.definitions.length + 2) + w.ctx.prog.definitions.length
  | _, _, _, .root => by
    have := finC_dnum_le w.ctx.prog A w.ctx.prog.root
    change 0 + w.ctx.prog.dnum A w.ctx.prog.root ≤ Key.rows [] * _ + _
    simp only [Key.rows, Key.rowsRev, List.reverse_nil, List.map_nil, Nat.zero_mul]
    omega
  | _, _, _, .app (p := p) (i := i) (j := j) (n := n) hi he h hp => by
    have ih := finC_inv hsh hsc hann hi
    unfold Ctx.evidence at he
    rw [hann] at he
    obtain ⟨f, args, rfl, happ⟩ := finC_applies hsh he
    have hj := QueryTwo.apply_invC h
    have hjd : j.definition = f := by
      rw [hj]
      exact (fun d q a => (rfl : (Instance.mk d q a).definition = d)) _ _ _
    have hlt := Program.dnum_lt hsc happ
    rw [hjd, finC_rows_app, List.length_append, List.length_singleton]
    omega
  | _, _, _, .row (p := p) (r := r) (l := l) (k := k) hi _ _ _ _ _ _ => by
    have ih := finC_inv hsh hsc hann hi
    have hr := finC_dnum_le w.ctx.prog A r.definition
    rw [finC_rows_row, List.length_append]
    simp only [List.length_cons, List.length_nil]
    rw [Nat.add_mul]
    omega

/-- A good place is at a good instance. -/
theorem finC_good_rows {w : World} {A : Annotations} {π : Place} (h : GoodP w A π) :
    Key.rows π.frame.instance.path ≤ w.rowDepth := by
  obtain ⟨⟨i, bs, ow⟩, e⟩ := π
  cases h with
  | mk _ hf =>
    cases hf with
    | mk hi _ =>
      cases hi with
      | mk hr _ _ _ => exact hr

theorem finC_frame_inst (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) :
    (Frame.mk i bs ow).instance = i := rfl

/-- The key of a chain whose places are good passes through at most one row more than
`World.rowDepth`. -/
theorem finC_rows_le {w : World} {A : Annotations} {κ : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w κ i rs) (hg : ∀ ρ ∈ rs, GoodP w A ρ) : Key.rows κ ≤ w.rowDepth + 1 := by
  cases h with
  | root => simp [Key.rows, Key.rowsRev]
  | app hi _ _ _ =>
    have := finC_good_rows (hg _ (List.mem_append_right _ (List.mem_singleton_self _)))
    dsimp only [Instance.frameOf] at this
    rw [finC_frame_inst, AInstanceAt.path_eq hi] at this
    rw [finC_rows_app]
    omega
  | row hi _ _ _ _ _ _ =>
    have := finC_good_rows
      (hg _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
    dsimp only [Instance.frame] at this
    rw [finC_frame_inst, AInstanceAt.path_eq hi] at this
    rw [finC_rows_row]
    omega

/-- The bound on the length of a chain. -/
noncomputable def finCBound (w : World) : Nat :=
  (w.rowDepth + 1) * (w.ctx.prog.definitions.length + 2) + w.ctx.prog.definitions.length

/-- (c) In a ranked world of a scoped program, the chains whose places a good place reads are at
most `finCBound` long. -/
theorem finC_chainLen {w : World} {A : Annotations} (hR : RankedWorld w A)
    (hsh : Shaped w.ctx.prog A) (hsc : Scoped w.ctx.prog A) (hann : w.ctx.ann = A) :
    finChainLen w A (finCBound w) := by
  intro π κ i rs hg hi hrd
  have h1 := finC_inv hsh hsc hann hi
  have h2 := finC_rows_le hi fun ρ hρ => (hR.read hg (hrd ρ hρ)).1
  have h3 := Nat.mul_le_mul_right (w.ctx.prog.definitions.length + 2) h2
  unfold finCBound
  omega

end Rank

end QueryDepthW

end Lemma.Ir
