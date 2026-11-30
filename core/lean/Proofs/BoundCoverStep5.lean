module
public import Proofs.BoundCoverStep4

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {Mi : Memo}

theorem cv_places {Φ : Frame} {xs : List Expr} (h : ∀ x ∈ xs, CV c A L es ⟨Φ, x⟩) :
    ∀ p ∈ xs.map (fun e => (⟨Φ, e⟩ : Place)), CV c A L es p := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  exact h x hx

theorem argument_mem {i : Instance} {l : Nat} {t : Thunk} (h : i.argument l = some t) :
    ∃ a ∈ i.arguments, a.2 = t := by
  unfold Instance.argument at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, List.mem_of_find?_eq_some ha, rfl⟩

theorem body_pos (E : Env c A L es Mi)
    {Φ : Frame} {e l bd : Expr} {v : Value} {ts : List Thunk} (hπ : CV c A L es ⟨Φ, e⟩)
    (hb : e.bodyOp? = some (l, bd)) (hl : Mi ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
    (hlv : VC (Cov c A L es) (Made c es) v) :
    (∀ t ∈ ts, TC (Cov c A L es) (Made c es) t) ∧
      ∀ i t, ts[i]? = some t → CV c A L es ⟨Φ.extend e t (i + 1), bd⟩ := by
  have hts := hlv.asList hv
  exact ⟨hts, fun i t ht => cv_body E hπ hb hl hv ht (hts t (List.mem_of_getElem? ht))⟩

end BoundProof

end Lemma.Ir
