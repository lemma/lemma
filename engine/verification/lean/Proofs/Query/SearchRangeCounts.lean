module
public import Proofs.Query.SearchRangeStep
public import Proofs.Steps.SideAnswer
public import Proofs.Room.Q39Occs
public import Proofs.Plan.OccRep
public import Proofs.Query.RoomCountRenKb
public import Proofs.Query.RustLists2KeyedTyped

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room

namespace Lemma.Link.QuerySearch

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.TS Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.OutcomeReach

variable {P : Program} {A : Annotations} {N : Nat} {o : Room.Occ}
  {w : World} {π : Place} {L : Limits}

theorem good_site (good : GoodP w A π) (ordinary : ¬ π.expr.IsSizeOf) (N : Nat) :
    ∃ o ∈ occs w.ctx.prog A N, o.e = π.expr ∧
      ∃ d Γ ns, PlaceTyW w.ctx.prog A π d Γ ns o.a := by
  obtain ⟨⟨_, _, d, Γ, ns, ops, a, -, occ, frame, -⟩, -⟩ := good
  obtain ⟨D, hd, r, hr, E, k, hk, sub, -⟩ := RoomCount.occR_occE (N := N) occ ordinary
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have inside : (d, E, π.expr, a) ∈ allOcc w.ctx.prog A N :=
    List.mem_flatMap.mpr ⟨(D, d), List.mem_zipIdx_iff_getElem?.mpr hd,
      List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨_, sub (E, π.expr, a) (by simp [occEF]), rfl⟩⟩⟩
  have mapped := List.mem_map_of_mem (f := Prod.snd) inside
  rw [RoomQ.allOcc_tri _ _ _ false (w.ctx.prog.framesOf A N)] at mapped
  obtain ⟨x, mem, eq⟩ := List.mem_map.mp mapped
  have ex : x.e = π.expr := congrArg (fun t => t.2.1) eq
  have ax : x.a = a := congrArg (fun t => t.2.2) eq
  exact ⟨x, mem, ex, d, Γ, ns, ax.symm ▸ occ.toOcc, frame⟩

theorem good_operand (hyp : Hyp w A L) (good : GoodP w A π) (ordinary : ¬ π.expr.IsSizeOf)
    {v ts} (may : MayOut w π (.val v)) (list : v.asList? = some ts) (N : Nat) :
    ∃ o ∈ occs w.ctx.prog A N, ts.length ≤ o.a.length := by
  obtain ⟨x, mem, -, d, Γ, ns, typed⟩ := good_site good ordinary N
  obtain ⟨T, ty⟩ := infra.occTyped w.ctx A L d Γ ns π.expr x.a hyp.setup typed.1 ordinary
  exact ⟨x, mem, (valTyW_elems (mayOut_ok hyp may v rfl
    (not_rigid_of_asList list) d Γ ns x.a typed T ty) list).1⟩

/-- The operand vector of a translated node has the arity charged by its occurrence. -/
theorem nodeParts_room (plan : partsmax P A N * bPlace ≤ AddressWidth.w32.roomLimit)
    (site : o ∈ occs P A N) {nodes : List ir.program.Node} {i : Nat} {node : ir.program.Node}
    (rep : ExprRep nodes i o.e) (get : nodes[i]? = some node) :
    (nodeParts node).length * idBytes ≤ AddressWidth.w32.roomLimit := by
  have size : o.e.parts.length ≤ partsmax P A N := by
    rw [partsmax, RoomQ.maxOcc_eq P A N false (P.framesOf A N)]
    exact le_foldr_max_of_mem (List.mem_map_of_mem (f := fun x : Room.Occ => x.e.parts.length) site)
  rw [(rep.parts_rep get).length_eq]
  exact (Nat.mul_le_mul size (show idBytes ≤ bPlace by decide)).trans plan

/-- Each of the two operand lists of append has its own occurrence. The
planner charges one outcome per position, enough for both lists' IDs. -/
theorem append_room (charge : Lmax P A N * bOutcome ≤ AddressWidth.w32.roomLimit)
    {left right : Room.Occ} (a : left ∈ occs P A N) (b : right ∈ occs P A N)
    {m n : Nat} (hm : m ≤ left.a.length) (hn : n ≤ right.a.length) :
    (m + n) * idBytes ≤ AddressWidth.w32.roomLimit := by
  have bound (x : Room.Occ) (mem : x ∈ occs P A N) : x.a.length ≤ Lmax P A N := by
    rw [Lmax, RoomQ.maxOcc_eq P A N false (P.framesOf A N)]
    exact (Nat.le_succ _).trans (le_foldr_max_of_mem
      (List.mem_map_of_mem (f := fun y : Room.Occ => len y.a) mem))
  have ml := hm.trans (bound left a)
  have nl := hn.trans (bound right b)
  unfold bOutcome at charge
  unfold idBytes
  omega

end Lemma.Link.QuerySearch
