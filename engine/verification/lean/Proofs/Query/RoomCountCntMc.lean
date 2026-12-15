module
public import Proofs.Query.RoomCountCntStruct

/-! Layer 9 of the room (route B), CNT, `cnt_sound` part 12: **the member counts bound the member
places** (`mc_ok`), by induction on the measure of `Room.mc`: the rank of the member, the rows left
and its layer. A name of a member below it lowers the layer or the rank, a row lowers the rows left,
a lower read the rank. The counts of the arguments (`argCnt`) are a premise (`ArgSound`). -/

@[expose] public section

namespace Lemma.Link.RoomCount.CntS

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.FrameHold

variable {w : World} {A : Annotations} {L : Limits}

/-- The member place `l` of a good, well-typed, legit instance is a site, with the evidence of the
member. -/
theorem member_site_check {K : Check} {j : Instance} {D : Definition} {l : Nat} {m : MemberDecl}
    (hGI : GoodI w A j) (hIT : InstTyW w.ctx.prog A j) (hH : HoldI K j)
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
    Site w A (j.frame l) [] m.expr (A.member j.definition l) K := by
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = l := by simpa using List.find?_some hm
  have hocc : OccR w.ctx.prog A j.definition ⟨j.definition, []⟩ [] []
      (j.frame l).operators (j.frame l).owner m.expr (A.member j.definition l) := by
    simp only [Instance.frame, Frame.operators, Frame.bound, Frame.owner, List.map_nil]
    rw [← hlab]
    exact OccR.member hD hmem
  refine ⟨⟨⟨j.definition, []⟩, [], hocc, TS.frameW_member hIT l⟩, ?_, ?_⟩
  · exact GoodF.mk hGI (fun k t p op h => by simp at h)
  · exact HoldF.mk hH (fun b hb => by simp at hb) (fun k b h => by simp at h)

theorem member_site {j : Instance} {D : Definition} {l : Nat} {m : MemberDecl}
    (hGI : GoodI w A j) (hIT : InstTyW w.ctx.prog A j) (hH : HoldI (LegitA w A) j)
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
    Site w A (j.frame l) [] m.expr (A.member j.definition l) :=
  member_site_check hGI hIT hH hD hm

/-- A row of a path passes through one more row. -/
theorem rows_row (p : Key) (x y : Nat) :
    Key.rows (p ++ [.label x, .position y]) = Key.rows p + 1 := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

/-- `M` bounds the member places of a rank below `R`. -/
def MOK (w : World) (A : Annotations) (M : Nat → Nat → Cnt) (R : Nat) : Prop :=
  ∀ j l D m, GoodI w A j → InstTyW w.ctx.prog A j → HoldI (LegitA w A) j →
    w.ctx.prog.definitions[j.definition]? = some D → D.member l = some m →
    (A.member j.definition l).rank < R → CntOK w ⟨j.frame l, m.expr⟩ (M j.definition l)

/-- **The counts of the arguments** (`argCnt`) bound the argument places of a good instance, when the
member counts they read bound the member places of a rank below the member the argument binds. -/
def ArgSound (w : World) (A : Annotations) (N : Nat) : Prop :=
  ∀ (M : Nat → Nat → Cnt) (R : Nat), MOK w A M R → ∀ j l x Ψ, GoodI w A j →
    InstTyW w.ctx.prog A j → HoldI (LegitA w A) j → j.argument l = some (.pending x Ψ) →
    (A.member j.definition l).rank ≤ R →
    CntOK w ⟨Ψ, x⟩ (argCnt w.ctx.prog A N M j.definition l)

/-- **The member counts bound the member places** with `n` rows left: of a good, well-typed, legit
instance at a path of at least `N + 1 - n` rows. -/
theorem mc_ok (F : FamWorld w A L) (N : Nat)
    (hN : ∀ (key : Key) n, w.ctx.req key = some (.rows n) → n ≤ N) (hR : w.rowLimit ≤ N)
    (hArg : ArgSound w A N) :
    ∀ r n y d l (j : Instance) (D : Definition) (m : MemberDecl), (A.member d l).rank = r →
      (A.member d l).layer = y → j.definition = d → GoodI w A j → InstTyW w.ctx.prog A j →
      HoldI (LegitA w A) j → w.ctx.prog.definitions[d]? = some D → D.member l = some m →
      N + 1 - Key.rows j.path ≤ n → CntOK w ⟨j.frame l, m.expr⟩ (mc w.ctx.prog A N n d l) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ihy =>
  intro d l j D m hr hy hjd hGI hIT hH hD hm hn
  subst hjd
  have lower : ∀ (j' : Instance) l' D' m', GoodI w A j' → InstTyW w.ctx.prog A j' →
      HoldI (LegitA w A) j' → w.ctx.prog.definitions[j'.definition]? = some D' →
      D'.member l' = some m' → (A.member j'.definition l').rank < r →
      CntOK w ⟨j'.frame l', m'.expr⟩ (mc w.ctx.prog A N (N + 1) j'.definition l') :=
    fun j' l' D' m' hG' hT' hH' hD' hm' hlt =>
      ihr _ hlt (N + 1) _ j'.definition l' j' D' m' rfl rfl rfl hG' hT' hH' hD' hm' (Nat.sub_le _ _)
  rw [mc]
  simp only [hD, Option.bind_some, hm]
  show CntOK w _ (cntF w.ctx.prog A N false (SizeOf.sizeOf m.expr + 1) _ m.expr _)
  refine cnt_struct F N hN _ m.expr _ _ (j.frame l) [] (A.member j.definition l) True
    (Nat.lt_succ_self _) (member_site hGI hIT hH hD hm) (notAbove_refl _) ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    (Or.inl trivial)
  · intro k t pos op l' b hk
    simp [Instance.frame, Frame.bound] at hk
  · intro l' D' m' hD' hm' hb
    dsimp only [Instance.frame, Frame.instance] at hD' hb ⊢
    split
    · split
      · exact lower j l' D' m' hGI hIT hH hD' hm' (hr ▸ ‹_›)
      · rcases hb with hb | ⟨heq, hly⟩
        · exact absurd hb ‹_›
        · exact ihy _ (hy ▸ hly) j.definition l' j D' m' (hr ▸ heq) rfl rfl hGI hIT hH hD' hm' hn
    · exact absurd hb ‹_›
  · intro j' l' D' m' hG' hT' hH' hD' hm' hlt
    dsimp only
    split
    · exact lower j' l' D' m' hG' hT' hH' hD' hm' (hr ▸ hlt)
    · rename_i hneg
      exact absurd (Or.inl hlt) hneg
  · intro j' l' D' m' hrow hG' hT' hH' hD' hm' hle
    obtain ⟨D0, m0, k0, -, -, -, rfl⟩ := hrow
    have hpath : Key.rows (Instance.mk j.definition
        (j.path ++ [Segment.label m0.label, Segment.position k0]) []).path = Key.rows j.path + 1 :=
      rows_row _ _ _
    have hrw : Key.rows j.path + 1 ≤ w.rowLimit := by
      rw [← hpath]
      cases hG' with
      | mk h _ => exact h
    have hpos : 0 < n := by omega
    have hn' : N + 1 - Key.rows (Instance.mk j.definition
        (j.path ++ [Segment.label m0.label, Segment.position k0]) []).path ≤ n - 1 := by
      rw [hpath]; omega
    have hle' : (A.member j.definition l').rank ≤ (A.member j.definition l).rank := hle
    simp only [hpos, hle, and_self, ↓reduceDIte]
    by_cases hlt : (A.member j.definition l').rank < (A.member j.definition l).rank
    · exact ihr _ (hr ▸ hlt) (n - 1) _ j.definition l'
        (Instance.mk j.definition (j.path ++ [Segment.label m0.label, Segment.position k0]) []) D' m'
        rfl rfl rfl hG' hT' hH' hD' hm' hn'
    · exact ihn (n - 1) (by omega) _ j.definition l'
        (Instance.mk j.definition (j.path ++ [Segment.label m0.label, Segment.position k0]) []) D' m'
        (by omega) rfl rfl hG' hT' hH' hD' hm' hn'
  · intro _ l' x Ψ hx hle
    refine hArg _ (A.member j.definition l).rank (fun j' l'' D' m' hG' hT' hH' hD' hm' hlt => ?_)
      j l' x Ψ hGI hIT hH hx hle
    simp only [hlt, ↓reduceDIte]
    exact lower j' l'' D' m' hG' hT' hH' hD' hm' (hr ▸ hlt)

end Lemma.Link.RoomCount.CntS
