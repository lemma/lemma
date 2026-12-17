module
public import Proofs.TypeSound.Main3
public import Proofs.TypeSound.FR_Read

/-! Type soundness, the global part, last half: the swept places are framed, and so is every entry
of an answer (theorem 1). -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

/-- The place of an entry has the outcome of the entry in the memo of the entries, since the places
of an answer are distinct. -/
theorem Memo.ofEntries_of_mem {es : List Entry} (hn : (es.map (·.place)).Nodup) {e : Entry}
    (he : e ∈ es) : Memo.ofEntries es e.place = some e.outcome := by
  unfold Memo.ofEntries
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    by_cases hp : x.place = e.place
    · have hxe : x = e := by
        rcases List.mem_cons.mp he with h | h
        · exact h.symm
        · exact absurd (hp ▸ List.mem_map_of_mem h) hn.1
      subst hxe
      simp
    · have : decide (x.place = e.place) = false := by simpa using hp
      rw [this]
      have he' : e ∈ xs := by
        rcases List.mem_cons.mp he with h | h
        · exact absurd (congrArg Entry.place h).symm hp
        · exact h
      exact ih hn.2 he'

mutual

/-- The swept places are framed. -/
theorem swept_framed {c : Ctx} {A : Annotations} {M : Memo} (I : InfraFor mode)
    (hS : WellTyped c.prog A) (hsnd : SoundInFor mode c A M) {π : Place} (h : Swept c M π) : FramedFor mode c A π :=
  match π, h with
  | _, .root hr => framed_root I hS hr
  | _, .list hπ hv ht he =>
    have hF := swept_framed I hS hsnd hπ
    match hF with
    | ⟨d, Γ, a, ns, hF, hocc, T0, ht0⟩ =>
      match hsnd _ _ hv d Γ a ns T0 hF hocc ht0 with
      | .list _ hth =>
        match he ▸ hth _ ht with
        | .pending hf ho ht' _ _ => ⟨_, _, _, _, hf, ho, _, ht'⟩
  | _, .inst _ hv hj hD hm =>
    match sweptValue_typed I hS hsnd hv with
    | ⟨_, _, _, hV⟩ =>
      match hj ▸ hV with
      | .inst hi _ => framed_member_place I hS hi hD hm
      | .row hi _ _ => framed_member_place I hS hi hD hm

/-- The values inside the swept places are typed. -/
theorem sweptValue_typed {c : Ctx} {A : Annotations} {M : Memo} (I : InfraFor mode)
    (hS : WellTyped c.prog A) (hsnd : SoundInFor mode c A M) {v : Value} (h : SweptValue c M v) :
    ∃ (Φ : Frame) (T : Ty) (n : Nat), ValTyFor mode c.prog A Φ v T n :=
  match v, h with
  | _, .place hπ hv =>
    match swept_framed I hS hsnd hπ with
    | ⟨d, Γ, a, ns, hF, hocc, T0, ht0⟩ => ⟨_, T0, a.length, hsnd _ _ hv d Γ a ns T0 hF hocc ht0⟩
  | _, .ready hl ht hr =>
    match sweptValue_typed I hS hsnd hl with
    | ⟨Φ, T, n, hV⟩ =>
      match hV with
      | .scalar h' => absurd h' (by simp [Value.OfElem])
      | .list _ hth =>
        match hr ▸ hth _ ht with
        | .ready h' => ⟨_, _, _, h'⟩
  | _, .row hk hr =>
    match sweptValue_typed I hS hsnd hk with
    | ⟨Φ, T, n, hV⟩ =>
      match hV with
      | .scalar h' => absurd h' (by simp [Value.OfElem])
      | .keyed _ _ _ hi hs _ => ⟨Φ, _, n, ValTy.inst (hi _ hr) (hs _ hr)⟩
      | .keyedList _ hi hs => ⟨Φ, _, n, ValTy.inst (hi _ hr) (hs _ hr)⟩

end

end Lemma.Ir
