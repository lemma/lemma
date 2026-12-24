module
public import Specification.Link.Admission
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link.Admission

theorem reserve_keeps {M T : Type} {host : eval.storage.Storage M}
    (law : KeepsCells host) {state next : M} {v w : alloc.vec.Vec T} {count : Usize}
    (success : eval.storage.reserve host state v count = ok (.Ok (), next, w)) : w = v := by
  unfold eval.storage.reserve eval.storage.reserve_for at success
  obtain ⟨⟨⟨cap, stride⟩, cells⟩, layout, rest⟩ := (HeapSpec.bind_eq_ok ..).mp success
  obtain rfl := law.layout _ _ _ _ layout
  simp only [uncurry] at rest
  split at rest
  · cases ok_injective rest; rfl
  · obtain ⟨opt, _, rest⟩ := (HeapSpec.bind_eq_ok ..).mp rest
    cases opt with
    | none => cases ok_injective rest
    | some n =>
      obtain ⟨limit, _, rest⟩ := (HeapSpec.bind_eq_ok ..).mp rest
      split at rest
      · cases ok_injective rest
      · obtain ⟨⟨b, s, out⟩, grow, rest⟩ := (HeapSpec.bind_eq_ok ..).mp rest
        cases b with
        | false => cases ok_injective rest
        | true =>
          cases ok_injective rest
          exact law.grow _ _ _ _ _ grow

end Lemma.Link.Admission
