module

public import Proofs.Query.QueryAStepOther
public import Proofs.Query.QueryAStepCover2
public import Proofs.Query.RustSearchLeafCount

/-! Coverage of the per-occurrence heap charges at project, first, last and the body operators.
`leafCount` counts only leaves. The search at project and at either end of a list can also
visit its root and one additional branch for each operand witness. Their step costs come from
the generated code. Map has a zero-growth root lookup and at most one materializing step.
The other body operators use the pinned-list and elementwise bounds. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Ir Lemma.Link.QueryLists

/-- The cells of one leaf call of an occurrence over its concrete places. -/
noncomputable def leafC (P : Program) (A : Annotations) (N : Nat) (o : Room.Occ) : Nat :=
  o.F * Room.s0 o.W o.e + 4 * o.rcC P A N false + 4 * o.R false

theorem cells_ge (P : Program) (A : Annotations) (N : Nat) (o : Room.Occ) :
    Room.Λ P A N true o.C o.e o.a * leafC P A N o + 15 * o.rdC P A N false + 16 * o.F ≤
      Room.Occ.cells P A N false o := by
  have h2 : 15 * o.rdC P A N false ≤
      3 * (5 + o.W.ops.length) * (o.rdC P A N false + o.sa * o.rdW P A N) :=
    Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  have h3 : 16 * o.F ≤ (16 + o.W.ops.length) * o.F := Nat.mul_le_mul_right _ (by omega)
  unfold Room.Occ.cells leafC
  omega

open Lemma.Link.QuerySearch Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.Demand

/-- The two possible demands of a map: its operand and the body at the unknown element.
The one read of the underlying step is the operand. -/
theorem asDem_map_le_two (w : World) (Φ : Ir.Frame) (l b : Expr) :
    asDem w ⟨Φ, .map l b⟩ ≤ 2 := by
  let ps : List Place := [⟨Φ, l⟩, ⟨Φ.extend (.map l b) (.pending l Φ) 0, b⟩]
  have hsub : {p | Demands w ⟨Φ, .map l b⟩ p} ⊆ (ps.toFinset : Set Place) := by
    intro p hd
    apply List.mem_toFinset.mpr
    change Demands w ⟨Φ, .map l b⟩ p at hd
    cases hd with
    | unit hu => obtain ⟨_, _, _, _, _, _, he, -⟩ := hu; cases he
    | read hr =>
      cases hr with
      | step ha _ hmem =>
        cases ha with
        | step hs _ _ _ =>
          rw [map_read_eq hs] at hmem
          obtain rfl := List.mem_singleton.mp hmem
          exact List.mem_cons_self
        | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
      | listOf hb =>
        simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact List.mem_cons_self
      | body hb =>
        simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact List.mem_cons_of_mem _ List.mem_cons_self
      | pick hx => simp [Expr.picksFrom?] at hx
      | keyElem hx => rcases hx with h | h <;> cases h
      | keyPlace hx => rcases hx with h | h <;> cases h
  have hn := Set.ncard_le_ncard hsub ps.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at hn
  exact hn.trans ps.toFinset_card_le

/-- The planner's leaf allowance for every actual run of a Pass search. -/
def PassLeaves (w : World) (π : Place) (cap : Nat) : Prop :=
  ∀ R gs, RunGiven w π R gs → leafCount (SK w.ctx R gs .pass π) [] gs.length ≤ cap

/-- Each project, first or last step reads the operand first and at most one more place.
The root and its witnesses therefore account for every possible internal node. -/
theorem asT_two_reads {w : World} {A : Annotations} {π p : Place} {cap : Nat}
    (hre : OutcomeReach.Reached w A π) (hel : ¬ π.IsElement)
    (hfam : TS.SearchFam π.expr) (hsize : ∀ mm u, π.expr ≠ .sizeOf mm u)
    (hreads : ∀ M rs o, Step w.ctx M π rs o → ∃ tl, rs = p :: tl ∧ tl.length ≤ 1)
    (hleaves : PassLeaves w π cap) : asT w π .pass ≤ cap + 1 + asWit w p := by
  obtain ⟨LL, H, -, hW⟩ := reached_hyp hre
  refine csSup_le' ?_
  rintro _ ⟨R, gs, hrun, rfl⟩
  have hcap := hleaves R gs hrun
  obtain ⟨-, hA, hd, hn⟩ := hrun
  let K := SK w.ctx R gs .pass π
  have ht : SearchTotal w.ctx π K [] := searchTotal_witnesses H (qWorld_rowsFixed hW) hA
    (fun q hq => OutcomeReach.reached_good (OutcomeReach.reached_demand hre (hd q hq)))
    (OutcomeReach.reached_good hre) hel hfam (fun h => nomatch h)
    (fun m u he => (hsize m u he).elim)
  change tsize K [] gs.length ≤ _
  cases hk : K [] with
  | leaf => rw [tsize_leaf (by rw [hk]; trivial)]; omega
  | branch q ws =>
    obtain ⟨hneed, hq, hws, -⟩ := kindOf_branch hk
    obtain ⟨M, rs, o, -, hs, hm⟩ := stepRes_need hneed (ht [] (.nil []))
    obtain ⟨tl, rfl, -⟩ := hreads M rs o hs
    have he : p = q := by simpa [firstMissing, nodeEntries, Memo.ofEntries] using hm
    subst q
    have hlen : ∀ M rs o, Step w.ctx M π rs o → rs.length ≤ 2 := by
      intro M rs o hs
      obtain ⟨tl, rfl, htl⟩ := hreads M rs o hs
      simp only [List.length_cons]; omega
    have hT := tsize_two_reads hk (grandchildren_leaf_of_reads ht hlen hk) gs.length
    have hw := witnesses_le_asWit (hA p hq) (hn p hq) w.ctx .pass
    rw [hws] at hT
    change leafCount K [] gs.length ≤ cap at hcap
    omega

/-- **The count the planner's cells must cover at `project`, `first`/`last` and the body
operators** (sl-run-21, a named premise for LC/LCN), at an occurrence `o` of `π.expr`. -/
def OtherCount (w : World) (A : Annotations) (N : Nat) (Cost Db : Place → Nat) (π : Place)
    (o : Room.Occ) : Prop :=
  match π.expr with
  | .project e .. =>
    PassLeaves w π (Room.Λ w.ctx.prog A N true o.C o.e o.a) ∧
      asDem w π ≤ o.rdC w.ctx.prog A N false ∧
      asWit w ⟨π.frame, e⟩ ≤ 3 + (o.kidC w.ctx.prog A N 0).v
  | .first l | .last l =>
    PassLeaves w π (Room.Λ w.ctx.prog A N true o.C o.e o.a) ∧
      asWit w ⟨π.frame, l⟩ ≤ Room.Λ w.ctx.prog A N true o.C o.e o.a ∧
      asDem w π ≤ o.rdC w.ctx.prog A N false
  | .map _ _ =>
    Cost π ≤ leafC w.ctx.prog A N o
  | .find l _ | .any l _ | .all l _ => pinLen w ⟨π.frame, l⟩ ≤ o.L false
  | .filter l _ | .sort l _ _ | .sum l _ _ | .product l _ =>
    pinLen w ⟨π.frame, l⟩ ≤ o.L false ∧
      Db π ≤ Room.Λ w.ctx.prog A N true o.C o.e o.a * (o.F * Room.s0 o.W o.e)
  | _ => False

theorem s0_ge (W : Room.Env) (e : Expr) : 28 ≤ Room.s0 W e := by
  unfold Room.s0; omega

/-- At an operator with `rd1 ≥ 1`, the reads of a leaf call count the elements of the operand. -/
theorem L_le_rcC (P : Program) (A : Annotations) (N : Nat) (o : Room.Occ) (h : 1 ≤ Room.rd1 P o.e) :
    o.L false ≤ o.rcC P A N false := by
  unfold Room.Occ.rcC
  have : o.L false ≤ Room.rd1 P o.e * o.L false := Nat.le_mul_of_pos_left _ h
  omega

/-- **Coverage at `project`, `first`/`last` and the body operators**: with `OtherCount` at an
occurrence `o` of `π.expr` with a frame, `drAS` at `dxOf` is within the planner's cells of `o`. -/
theorem cover_other (w : World) (A : Annotations) (N : Nat) (Cr Cost Db Ck : Place → Nat)
    (π : Place) (o : Room.Occ) (he : o.e = π.expr) (hF : 1 ≤ o.F)
    (hre : OutcomeReach.Reached w A π) (hC : OtherCount w A N Cost Db π o) :
    drAS w Cr Cost (dxOf w Cr Cost Db) Ck π ≤ Room.Occ.cells w.ctx.prog A N false o := by
  have hc := cells_ge w.ctx.prog A N o
  have hs0 : 28 ≤ o.F * Room.s0 o.W o.e := by
    have := Nat.mul_le_mul hF (s0_ge o.W o.e); omega
  obtain ⟨Φ, x⟩ := π
  simp only at he
  have hlfF : o.F * Room.s0 o.W o.e + 4 * o.rcC w.ctx.prog A N false ≤ leafC w.ctx.prog A N o := by
    unfold leafC; omega
  dsimp only [OtherCount] at hC
  cases x with
  | project e lab ds ty =>
    obtain ⟨hL, hD, hW⟩ := hC
    have hT := asT_two_reads (p := ⟨Φ, e⟩) hre (by rintro ⟨k, hk, -⟩; cases hk)
      (Or.inl (Or.inl trivial)) (fun _ _ h => by cases h)
      (fun _ _ _ hs => project_read_tail hs) hL
    have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .project e lab ds ty⟩ =
        asT w ⟨Φ, .project e lab ds ty⟩ .pass * 12 + min (Cr ⟨Φ, .project e lab ds ty⟩) 2 +
          asDem w ⟨Φ, .project e lab ds ty⟩ + asWit w ⟨Φ, e⟩ := rfl
    have hrd : o.rdC w.ctx.prog A N false = o.F * (1 + (o.kidC w.ctx.prog A N 0).v) := by
      unfold Room.Occ.rdC Room.Occ.kidC; rw [he]; simp [Room.rd0, Room.rd, Room.rd1]
    have hv : 1 + (o.kidC w.ctx.prog A N 0).v ≤ o.rdC w.ctx.prog A N false := by
      rw [hrd]; exact Nat.le_mul_of_pos_left _ hF
    have hpos : 1 ≤ Room.Λ w.ctx.prog A N true o.C o.e o.a := by rw [he]; simp [Room.Λ]
    have hlf : 36 ≤ leafC w.ctx.prog A N o := by
      have hrc : o.rcC w.ctx.prog A N false = o.F * 2 := by
        unfold Room.Occ.rcC; rw [he]; simp [Room.rc, Room.rd1]
      omega
    have hmul := Nat.mul_le_mul_left (Room.Λ w.ctx.prog A N true o.C o.e o.a) hlf
    rw [hd]; omega
  | first l | last l =>
    obtain ⟨hL, hW, hD⟩ := hC
    have hmul := Nat.mul_le_mul_left (Room.Λ w.ctx.prog A N true o.C o.e o.a)
      (show 28 ≤ leafC w.ctx.prog A N o by omega)
    first
    | (have hT := asT_two_reads (p := ⟨Φ, l⟩) hre (end_notElement (first := true))
         (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))) (fun _ _ h => by cases h)
         (fun _ _ _ hs => end_read_tail true hs) hL
       change asT w ⟨Φ, .first l⟩ .pass * 12 + min (Cr ⟨Φ, .first l⟩) 2 +
         (asDem w ⟨Φ, .first l⟩ - 2 ^ 56) + 2 * asWit w ⟨Φ, l⟩ ≤ _
       omega)
    | (have hT := asT_two_reads (p := ⟨Φ, l⟩) hre (end_notElement (first := false))
         (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))) (fun _ _ h => by cases h)
         (fun _ _ _ hs => end_read_tail false hs) hL
       change asT w ⟨Φ, .last l⟩ .pass * 12 + min (Cr ⟨Φ, .last l⟩) 2 +
         (asDem w ⟨Φ, .last l⟩ - 2 ^ 56) + 2 * asWit w ⟨Φ, l⟩ ≤ _
       omega)
  | map l b =>
    have hCo : Cost ⟨Φ, .map l b⟩ ≤ leafC w.ctx.prog A N o := hC
    have hD := asDem_map_le_two w Φ l b
    have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .map l b⟩ =
        Cost ⟨Φ, .map l b⟩ + 10 + min (Cr ⟨Φ, .map l b⟩) 1 + asDem w ⟨Φ, .map l b⟩ := rfl
    have hΛ1 : Room.Λ w.ctx.prog A N true o.C o.e o.a = 1 := by rw [he]; rfl
    rw [hΛ1, Nat.one_mul] at hc
    rw [hd]
    omega
  | find l b | any l b | all l b =>
    have hΛ1 : Room.Λ w.ctx.prog A N true o.C o.e o.a = 1 := by rw [he]; rfl
    have hr := L_le_rcC w.ctx.prog A N o (by rw [he]; simp [Room.rd1])
    rw [hΛ1] at hc
    first
    | (have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .find l b⟩ =
          4 * pinLen w ⟨Φ, l⟩ + 3 := rfl
       have hC' : pinLen w ⟨Φ, l⟩ ≤ o.L false := hC
       rw [hd]; omega)
    | (have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .any l b⟩ =
          4 * pinLen w ⟨Φ, l⟩ + 3 := rfl
       have hC' : pinLen w ⟨Φ, l⟩ ≤ o.L false := hC
       rw [hd]; omega)
    | (have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .all l b⟩ =
          4 * pinLen w ⟨Φ, l⟩ + 3 := rfl
       have hC' : pinLen w ⟨Φ, l⟩ ≤ o.L false := hC
       rw [hd]; omega)
  | filter l b | sort l b _ | sum l b _ | product l b =>
    obtain ⟨hP, hDb⟩ := hC
    have hΛ1 : Room.Λ w.ctx.prog A N true o.C o.e o.a = 1 := by rw [he]; rfl
    have hr := L_le_rcC w.ctx.prog A N o (by rw [he]; simp [Room.rd1])
    rw [hΛ1] at hc hDb
    first
    | (have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .filter l b⟩ =
          Db ⟨Φ, .filter l b⟩ + (4 * pinLen w ⟨Φ, l⟩ + 3) := rfl
       rw [hd]; omega)
    | (rename_i d
       have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .sort l b d⟩ =
          Db ⟨Φ, .sort l b d⟩ + (4 * pinLen w ⟨Φ, l⟩ + 3) := rfl
       rw [hd]; omega)
    | (rename_i ty
       have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .sum l b ty⟩ =
          Db ⟨Φ, .sum l b ty⟩ + (4 * pinLen w ⟨Φ, l⟩ + 3) := rfl
       rw [hd]; omega)
    | (have hd : drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ, .product l b⟩ =
          Db ⟨Φ, .product l b⟩ + (4 * pinLen w ⟨Φ, l⟩ + 3) := rfl
       rw [hd]; omega)
  | _ => exact hC.elim

end Lemma.Link.QueryAStep
