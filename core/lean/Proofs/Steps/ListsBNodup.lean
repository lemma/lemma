module
public import Specification.Link.Steps

/-! Package S3 part B: the places that a rule over the elements of a list reads are distinct (the
frame of an element holds its position), so the distinct places that it reads are as many as the
elements and the list. -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir

theorem lb_elementPlaces_get' (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr) (k : Nat)
    (hk : k < ts.length) :
    (elementPlaces op Φ ts e)[k]? = some ⟨Φ.extend op ts[k] (k + 1), e⟩ := by
  simp [elementPlaces, List.getElem?_mapIdx, List.getElem?_eq_getElem hk]

theorem lb_extend_ne_self (Φ : Frame) (op : Expr) (t : Ir.Thunk) (j : Nat) : Φ.extend op t j ≠ Φ := by
  intro h
  have := congrArg (fun f : Frame => f.bound.length) h
  simp only [Frame.extend, Frame.bound, List.length_cons] at this
  omega

theorem lb_extend_inj {Φ : Frame} {op : Expr} {t t' : Ir.Thunk} {j j' : Nat}
    (h : Φ.extend op t j = Φ.extend op t' j') : t = t' ∧ j = j' := by
  simp only [Frame.extend, Frame.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
  exact h

theorem lb_elementPlaces_nodup (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr) :
    (elementPlaces op Φ ts e).Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj
  have hl : (elementPlaces op Φ ts e).length = ts.length := by simp [elementPlaces]
  have hj' : j < ts.length := by omega
  have hi' : i < ts.length := by omega
  rw [lb_elementPlaces_get' op Φ ts e i hi', lb_elementPlaces_get' op Φ ts e j hj']
  intro h
  have h1 := Option.some.inj h
  have h2 := congrArg Place.frame h1
  have := (lb_extend_inj h2).2
  omega

theorem lb_reads_nodup (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (l e : Expr) :
    (⟨Φ, l⟩ :: elementPlaces op Φ ts e : List Place).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, lb_elementPlaces_nodup op Φ ts e⟩
  intro hm
  obtain ⟨k, hk, hkk⟩ := List.getElem_of_mem hm
  have hl : (elementPlaces op Φ ts e).length = ts.length := by simp [elementPlaces]
  have hk' : k < ts.length := by omega
  have h1 := lb_elementPlaces_get' op Φ ts e k hk'
  rw [List.getElem?_eq_getElem hk, hkk] at h1
  have h2 := congrArg Place.frame (Option.some.inj h1)
  exact lb_extend_ne_self Φ op ts[k] (k + 1) h2.symm

open Classical in
theorem lb_reads_dedup_length (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (l e : Expr) :
    (⟨Φ, l⟩ :: elementPlaces op Φ ts e : List Place).dedup.length = ts.length + 1 := by
  rw [List.dedup_eq_self.mpr (lb_reads_nodup op Φ ts l e)]
  simp [elementPlaces]

end Lemma.Link.Lists
