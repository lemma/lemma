module

public import Proofs.Query.RustAStepAdd

/-! sl-run-4: the two sides of the coverage counterexample (`QueryAStepCover`): the world side at a
`violate` of number literals and the planner's cells of its occurrence.

At a `violate g es ty` whose operands are `k` distinct number literals, in any world and any frame:
- the place demands its `k` operands and nothing else (`demands_violate_iff`), so `asDem = k` and
  `asWitMax ≥ 3` (`asWit ≥ 3` at every place);
- the full-tree charge `searchDrTree` is at least `5 * treeSize 3 k + k`, for every `Cr`, `Cost`
  (`searchDrTree_violate_ge`), and at least `21 * treeSize 3 k + k` when `Cost ≥ 16` (which `FoldStatic`
  asks, `hCostN`);
- the planner's cells of an occurrence of it with `F` frames, no operator around it and no abstract
  frame are `48 F + 19 k F + 4 total` (`cells_violate`), linear in `k`.
So `searchDrTree ≤ Occ.cells o` fails at `k = 4`, `F = 1`, `total = 0` (`coverTree_fails`: `609 > 124`), and at
every `F`, `total` for `k` large enough. The Rust adds no cell there at all: `strict_fold` of a
`violate` whose operands are values gives `Plain(true, ∅)` without a search (astep.rs:575). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Ir Lemma.Ir.Demand Lemma.Link.QuerySearch

/-! ## The world side -/

/-- The places of number literals in one frame. -/
def numPlaces (Φ : Ir.Frame) (qs : List ℚ) : List Place := qs.map fun q => ⟨Φ, .number q⟩

/-- A memo that gives every number literal its value. -/
def numMemo : Memo := fun ρ => match ρ.expr with
  | .number q => some (.val (.num q))
  | _ => none

theorem gets_num (Φ : Ir.Frame) : ∀ qs : List ℚ,
    Gets numMemo ((qs.map Expr.number).map fun e => (⟨Φ, e⟩ : Place))
      (qs.map fun q => Outcome.val (.num q))
  | [] => Gets.nil
  | q :: qs => Gets.cons (by simp [numMemo]) (gets_num Φ qs)

theorem strict_num (qs : List ℚ) (f : List Value → Option Outcome) :
    strict (qs.map fun q => Outcome.val (.num q)) f = f (qs.map Value.num) := by
  have h1 : (qs.map fun q => Outcome.val (.num q)).all Outcome.IsVal = true := by
    simp [Outcome.IsVal]
  have h2 : ∀ qs : List ℚ, (qs.map fun q => Outcome.val (.num q)).mapM Outcome.value? =
      some (qs.map Value.num) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons q qs ih => simp [List.mapM_cons, Outcome.value?, ih]
  simp only [strict, h1, ↓reduceIte, h2, Option.bind_some]

theorem mayOut_num (w : World) (Φ : Ir.Frame) (q : ℚ) :
    MayOut w ⟨Φ, .number q⟩ (.val (.num q)) :=
  MayOut.step (M := numMemo) (rs := [])
    (AStep.step Step.number (fun ⟨k, hk, _⟩ => by cases hk) (fun l b h => by cases h) Value.DepthLE.num)
    (fun r hr => by cases hr)

/-- **The operands are read**: a `violate` of number literals reads each of them. -/
theorem mayRead_violate (w : World) (Φ : Ir.Frame) (g : Nat) (qs : List ℚ) (ty : Ty) {q : ℚ}
    (hq : q ∈ qs) : MayRead' w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ ⟨Φ, .number q⟩ := by
  have hs := strict_num qs (fun vs => some (w.ctx.raise Φ (.stated g vs)))
  refine MayRead'.step (M := numMemo)
    (AStep.step (Step.violate (gets_num Φ qs) hs) (fun ⟨k, hk, _⟩ => by cases hk)
      (fun l b h => by cases h) (by simp [Ctx.raise, Outcome.DepthLE])) ?_ ?_
  · intro r hr o' ho
    simp only [List.map_map, List.mem_map, Function.comp] at hr
    obtain ⟨p, -, rfl⟩ := hr
    simp only [numMemo, Option.some.injEq] at ho
    subst ho
    exact mayOut_num w Φ p
  · simp only [List.map_map, List.mem_map, Function.comp]
    exact ⟨q, hq, rfl⟩

/-- **What a `violate` of number literals demands**: exactly its operands. -/
theorem demands_violate_iff (w : World) (Φ : Ir.Frame) (g : Nat) (qs : List ℚ) (ty : Ty)
    (ρ : Place) :
    Demands w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ ρ ↔ ρ ∈ numPlaces Φ qs := by
  constructor
  · intro h
    rcases h with ⟨h⟩ | ⟨hf, -⟩
    · cases h with
      | step ha _ hρ =>
        cases ha with
        | step hs _ _ _ =>
          cases hs with
          | violate _ _ =>
            simpa [numPlaces, List.map_map, Function.comp] using hρ
        | keys hx _ _ _ _ => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
      | listOf hb _ => simp [Expr.bodyOp?] at hb
      | body hb _ _ => simp [Expr.bodyOp?] at hb
      | pick hx _ _ _ => simp [Expr.picksFrom?] at hx
      | keyElem hx _ _ _ => rcases hx with hx | hx <;> cases hx
      | keyPlace hx _ _ _ _ _ _ => rcases hx with hx | hx <;> cases hx
    · obtain ⟨_, _, _, _, _, _, hπ, -⟩ := hf
      cases hπ
  · intro h
    simp only [numPlaces, List.mem_map] at h
    obtain ⟨q, hq, rfl⟩ := h
    exact Demands.read (mayRead_violate w Φ g qs ty hq)

theorem asDem_violate (w : World) (Φ : Ir.Frame) (g : Nat) (qs : List ℚ) (ty : Ty)
    (hnd : qs.Nodup) : asDem w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ = qs.length := by
  unfold asDem
  have he : {ρ | Demands w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ ρ} =
      ↑(numPlaces Φ qs).toFinset := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    exact demands_violate_iff w Φ g qs ty ρ
  have hnd' : (numPlaces Φ qs).Nodup :=
    hnd.map fun a b h => by cases h; rfl
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd']
  simp [numPlaces]

theorem asWitMax_violate_ge (w : World) (Φ : Ir.Frame) (g : Nat) (qs : List ℚ) (ty : Ty)
    (hne : qs ≠ []) : 3 ≤ asWitMax w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil qs hne
  have hfin : {ρ | Demands w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ ρ}.Finite := by
    refine (numPlaces Φ qs).finite_toSet.subset fun ρ hρ => ?_
    exact (demands_violate_iff w Φ g qs ty ρ).mp hρ
  have hd : Demands w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ ⟨Φ, .number q⟩ :=
    (demands_violate_iff w Φ g qs ty _).mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
  exact (show 3 ≤ asWit w ⟨Φ, .number q⟩ by unfold asWit; omega).trans (asWit_le_max hfin hd)

/-- **The full-tree charge `searchDrTree` at a `violate` of `k` distinct number literals**, for every
`Cr`, `Cost`: at least `(Cost + 5) * treeSize 3 k + k`. -/
theorem searchDrTree_violate_ge (w : World) (Φ : Ir.Frame) (g : Nat) (qs : List ℚ) (ty : Ty)
    (Cr Cost : Nat) (hnd : qs.Nodup) (hne : qs ≠ []) :
    (Cost + 5) * treeSize 3 qs.length + qs.length ≤
      searchDrTree w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ Cr Cost := by
  have hD := asDem_violate w Φ g qs ty hnd
  have hB := asWitMax_violate_ge w Φ g qs ty hne
  have hT : treeSize 3 qs.length ≤ asTree w ⟨Φ, .violate g (qs.map Expr.number) ty⟩ := by
    unfold asTree
    rw [hD]
    exact treeSize_mono_B hB _
  unfold searchDrTree
  rw [hD]
  have := Nat.mul_le_mul hT (show Cost + 5 ≤ Cost + Cr + 5 by omega)
  rw [Nat.mul_comm] at this
  omega

/-! ## The planner side -/

/-- **The planner's cells of an occurrence of `violate g es ty`** with no list operator around it
(`W.ops = []`), no abstract frame, `F` frames: `48 F + 19 |es| F + 4 total`. -/
theorem cells_violate (P : Program) (A : Annotations) (N : Nat) (d : Nat) (W C : Room.Env)
    (g : Nat) (es : List Expr) (ty : Ty) (a : Ann) (F : Nat) (pr : Bool) (hW : W.ops = []) :
    Room.Occ.cells P A N false ⟨d, W, C, .violate g es ty, a, F, [], pr⟩ =
      48 * F + 19 * es.length * F + 4 * a.total := by
  simp [Room.Occ.cells, Room.Λ, Room.s0, Room.shape, hW, Room.Occ.rcC, Room.Occ.rdC, Room.rc,
    Room.rd0, Room.rd, Room.rd1, Room.Occ.R, Room.Occ.sa, Room.Occ.keyFrames, Expr.parts]
  ring

/-- **The planner's cells of an occurrence of `and es` or `or es`** with a frame at least: at least
`|es| + 1` (the witnesses of its reads and the rules outside the step). -/
theorem cells_junction_ge (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (o : Room.Occ)
    (es : List Expr) (he : o.e = .and es ∨ o.e = .or es) (hF : 1 ≤ o.F) :
    es.length + 1 ≤ Room.Occ.cells P A N reg o := by
  have hrd : o.F * es.length ≤ o.rdC P A N reg := by
    rcases he with he | he <;>
      simp [Room.Occ.rdC, he, Room.rd0, Room.rd, Room.rd1, Expr.parts]
  have h1 : es.length ≤ o.F * es.length := Nat.le_mul_of_pos_left _ hF
  have h2 : o.rdC P A N reg ≤ 3 * (5 + o.W.ops.length) * (o.rdC P A N reg + o.sa * o.rdW P A N) := by
    have : o.rdC P A N reg ≤ o.rdC P A N reg + o.sa * o.rdW P A N := Nat.le_add_right _ _
    exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h3 : 1 ≤ (16 + o.W.ops.length) * o.F := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  unfold Room.Occ.cells
  omega

end Lemma.Link.QueryAStep
