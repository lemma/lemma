module
public import Proofs.QueryRankGood

/-! What the induction over the world proves
(`RKOut`, `RKEl`, `RKRead`, `RKForce`, `RKMemo`, `RKStep`; the keys, instances and units are
`RKR.Keys`, `RKP.Inst` and `RKP.Unit` in their groups), and the facts that
every group of rules uses: good values below a place are below every place above it, rigid values
are good, the member of a good instance is good, and the rank of a `given` is that of its member. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## What the induction proves -/

/-- The values of an outcome of a good place are below it. -/
def RKOut (w : World) (A : Annotations) (π : Place) (o : Outcome) : Prop :=
  GoodP w A π → OutRk w A π o

/-- An element of the lists of a good place is below it. -/
def RKEl (w : World) (A : Annotations) (π : Place) (t : Thunk) : Prop :=
  GoodP w A π → GoodT w A π t

/-- A place that a good place may read is good and below it. -/
def RKRead (w : World) (A : Annotations) (π ρ : Place) : Prop :=
  GoodP w A π → GoodP w A ρ ∧ μ w A ρ < μ w A π

/-- Forcing a thunk below a place gives values below it. -/
def RKForce (w : World) (A : Annotations) (t : Thunk) (o : Outcome) : Prop :=
  ∀ κ, GoodT w A κ t → OutRk w A κ o

/-- The outcomes of the reads in a memo: outcomes in the world, below their places when good. -/
def RKMemo (w : World) (A : Annotations) (M : Memo) (rs : List Place) : Prop :=
  ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o' ∧ RKOut w A r o'

/-- The rule of a good place reads good places below it and gives values below it. -/
def RKStep (w : World) (A : Annotations) (M : Memo) (π : Place) (rs : List Place)
    (o : Outcome) : Prop :=
  GoodP w A π → RKMemo w A M rs →
    (∀ r ∈ rs, GoodP w A r ∧ μ w A r < μ w A π) ∧ OutRk w A π o

/-! ## Values below a place -/

mutual

theorem _root_.Lemma.Ir.GoodT.mono {κ κ' : Place} {t : Thunk} (h : GoodT w A κ t) (hle : μ w A κ ≤ μ w A κ') :
    GoodT w A κ' t :=
  match h with
  | .ready hv => .ready (GoodV.mono hv hle)
  | .pending hg hl => .pending hg (le_trans hl hle)
termination_by structural h

theorem _root_.Lemma.Ir.GoodV.mono {κ κ' : Place} {v : Value} (h : GoodV w A κ v) (hle : μ w A κ ≤ μ w A κ') :
    GoodV w A κ' v :=
  match h with
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .radical => .radical
  | .text => .text
  | .range ha hb => .range (GoodV.mono ha hle) (GoodV.mono hb hle)
  | .list ht => .list fun t h' => GoodT.mono (ht t h') hle
  | .inst hi => .inst hi
  | .keyed hi hv => .keyed hi fun r hr x hx => GoodV.mono (hv r hr x hx) hle
termination_by structural h

end

theorem OutRk.mono {κ κ' : Place} {o : Outcome} (h : OutRk w A κ o) (hle : μ w A κ ≤ μ w A κ') :
    OutRk w A κ' o := fun v hv => (h v hv).mono hle

/-- A rigid value is good below every place. -/
theorem goodV_rigid {κ : Place} {v : Value} (h : v.Rigid) : GoodV w A κ v := by
  induction h with
  | scalar hv =>
    rename_i v
    cases v with
    | bool => exact .bool
    | num => exact .num
    | amt => exact .amt
    | radical => exact .radical
    | text => exact .text
    | _ => simp [view] at hv
  | range _ _ iha ihb => exact .range iha ihb

theorem outRk_rigid {κ : Place} {o : Outcome} (h : ∀ v, o = .val v → v.Rigid) : OutRk w A κ o :=
  fun v hv => goodV_rigid (h v hv)

theorem outRk_noValue {κ : Place} {o : Outcome} (h : o.NoValue) : OutRk w A κ o :=
  fun v hv => (h v hv).elim

/-! ## Members and `given` -/

/-- The member of a good, well-typed instance is a good place with the rank and layer of the
annotation of the member. -/
theorem member_good (H : TS.Hyp w A L) {j : Instance} {D : Definition} {l : Nat} {m : MemberDecl}
    (hj : GoodI w A j) (hT : InstTyW w.ctx.prog A j)
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
    GoodP w A ⟨j.frame l, m.expr⟩ ∧
      TiedW w A ⟨j.frame l, m.expr⟩ (A.member j.definition l).rank (A.member j.definition l).layer := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  have hocc : OccR w.ctx.prog A j.definition ⟨j.definition, []⟩ [] []
      (j.frame l).operators (j.frame l).owner m.expr (A.member j.definition l) := by
    simp only [Instance.frame, Frame.operators, Frame.bound, Frame.owner, List.map_nil]
    rw [← hlab]
    exact OccR.member hD hmem
  have ht := tiedW_of (π := ⟨j.frame l, m.expr⟩) (H.setup.structural.member_not_sizeOf hD hm) rfl hocc
    (TS.frameW_member hT l)
  refine ⟨GoodP.mk ⟨_, _, ht⟩ ?_, ht⟩
  rcases j with ⟨d, p, args⟩
  exact GoodF.mk hj (fun k t jj op hk => by simp at hk)

/-- A tied occurrence of a `given` has the rank and the layer of its member. -/
theorem tiedW_given (H : TS.Hyp w A L) {Φ : Frame} {l : Nat} {fb : Option Expr} {r l' : Nat}
    (h : TiedW w A ⟨Φ, .given l fb⟩ r l') :
    r = (A.member Φ.instance.definition l).rank ∧ l' = (A.member Φ.instance.definition l).layer := by
  obtain ⟨d, Γ, ns, ops, a, hd, hocc, -, hm⟩ := h
  obtain ⟨-, -, ha, -⟩ := occGivenRoot w.ctx A L d Γ ns l fb a H.setup hocc.toOcc
  have hd' : d = Φ.instance.definition := hd
  subst hd'
  obtain ⟨h1, h2⟩ : a.rank = r ∧ a.layer = l' := hm
  rw [ha] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- A place of the frame of a good place, with a tied occurrence, is good. -/
theorem goodP_same {Φ : Frame} {e p : Expr} (hg : GoodP w A ⟨Φ, e⟩) (ht : ∃ r l, TiedW w A ⟨Φ, p⟩ r l) :
    GoodP w A ⟨Φ, p⟩ := GoodP.mk ht hg.inv.2

end Rank

end QueryDepthW

end Lemma.Ir
