module
public import Proofs.BoundCover

/-! The cover of the answer (`Program.bound`): the nodes of the roots, closed under the parts of an
expression, so that a place that a rule reads is a place of a node when the place that reads it is. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

theorem mem_zip_of_mem_left {α β : Type} : ∀ {l1 : List α} {l2 : List β} {x : α}, x ∈ l1 →
    l1.length = l2.length → ∃ y, (x, y) ∈ l1.zip l2
  | [], _, _, h, _ => by simp at h
  | a :: as, [], _, _, hl => by simp at hl
  | a :: as, b :: bs, x, h, hl => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := mem_zip_of_mem_left h (by simpa using hl)
      exact ⟨y, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hy⟩

theorem kids_other {M : Memo} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    (hb : e.bodyOp? = none) (hF : Ann.Fits a e) {x : Expr} (hx : x ∈ e.parts) :
    ∃ ax, (x, ax, F, b, S) ∈ Expr.kids M S F b a e := by
  obtain ⟨y, hy⟩ := mem_zip_of_mem_left hx (by cases hF with | node hl _ => exact hl.symm)
  refine ⟨y, ?_⟩
  simp only [Expr.kids, hb]
  exact List.mem_map.mpr ⟨(x, y), hy, rfl⟩

theorem kids_body {M : Memo} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e l bd : Expr}
    (hb : e.bodyOp? = some (l, bd)) (hF : Ann.Fits a e) :
    ∃ al ab, a.parts = [al, ab] ∧ Expr.kids M S F b a e =
      [(l, al, F, b, S), (bd, ab, al.total + F, true, bodyFrames M e l S)] := by
  have hp := Expr.parts_of_bodyOp hb
  obtain ⟨al, ab, hab⟩ : ∃ al ab, a.parts = [al, ab] := by
    cases hF with
    | node hl _ =>
      rw [hp] at hl
      obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hl
      exact ⟨x, y, hxy⟩
  refine ⟨al, ab, hab, ?_⟩
  simp [Expr.kids, hb, hp, hab]

theorem kids_fits {M : Memo} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    (hF : Ann.Fits a e) {c : Expr × Ann × Nat × Bool × Finset Frame}
    (hc : c ∈ Expr.kids M S F b a e) : Ann.Fits c.2.1 c.1 := by
  have hm : (c.1, c.2.1, c.2.2.1, c.2.2.2.1) ∈ Expr.children F b a e := by
    rw [← kids_map M S F b a e]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  exact Expr.fits_child hF hm

theorem kids_size {M : Memo} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool × Finset Frame} (hc : c ∈ Expr.kids M S F b a e) :
    SizeOf.sizeOf c.1 < SizeOf.sizeOf e := by
  have hm : (c.1, c.2.1, c.2.2.1, c.2.2.2.1) ∈ Expr.children F b a e := by
    rw [← kids_map M S F b a e]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  exact Expr.children_size hm

/-- The nodes of an occurrence, and their kids, are nodes of it, when the fuel is enough. -/
theorem occS_closed (M : Memo) : ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann)
    (e : Expr), SizeOf.sizeOf e < k → Ann.Fits a e →
    ∀ n ∈ Expr.occS M k S F b a e, Ann.Fits n.2.2.2.1 n.1 ∧
      ∀ c ∈ Expr.kids M n.2.2.2.2 n.2.1 n.2.2.1 n.2.2.2.1 n.1,
        (c.1, c.2.2.1, c.2.2.2.1, c.2.1, c.2.2.2.2) ∈ Expr.occS M k S F b a e
  | 0, S, F, b, a, e, hk, _ => by omega
  | k + 1, S, F, b, a, e, hk, hF => by
    intro n hn
    rw [Expr.occS] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · refine ⟨hF, fun c hc => ?_⟩
      have h1 : SizeOf.sizeOf c.1 < SizeOf.sizeOf e := kids_size hc
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Expr.occS]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
      rw [Expr.occS]
      exact List.mem_cons_self
    · obtain ⟨c0, hc0, hn⟩ := List.mem_flatMap.mp hn
      have h1 := kids_size hc0
      obtain ⟨hf, hk'⟩ := occS_closed M k c0.2.2.2.2 c0.2.2.1 c0.2.2.2.1 c0.2.1 c0.1 (by omega)
        (kids_fits hF hc0) n hn
      refine ⟨hf, fun c hc => ?_⟩
      rw [Expr.occS]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c0, hc0, hk' c hc⟩)

theorem rootNodes_closed (M : Memo) (I : Finset Instance) (F0 : Nat) (ro : Option Nat × Expr × Ann)
    (hF : Ann.Fits ro.2.2 ro.2.1) :
    ∀ n ∈ rootNodes M I F0 ro, Ann.Fits n.2.2.2.1 n.1 ∧
      ∀ c ∈ Expr.kids M n.2.2.2.2 n.2.1 n.2.2.1 n.2.2.2.1 n.1,
        (c.1, c.2.2.1, c.2.2.2.1, c.2.1, c.2.2.2.2) ∈ rootNodes M I F0 ro := by
  intro n hn
  exact occS_closed M _ _ _ _ _ _ (Nat.lt_succ_self _) hF n hn

theorem rootNodes_head (M : Memo) (I : Finset Instance) (F0 : Nat) (ro : Option Nat × Expr × Ann) :
    (ro.2.1, F0, false, ro.2.2, rootFrames I ro.1) ∈ rootNodes M I F0 ro := by
  unfold rootNodes
  rw [Expr.occS]
  exact List.mem_cons_self

end BoundProof

end Lemma.Ir
