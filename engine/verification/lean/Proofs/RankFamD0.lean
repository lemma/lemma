module
public import Proofs.RankInvSpec

/-! Tools of the rank preservation lemmas of the logic and list operator families: the rank
invariants are monotone in the set of good frames and in the place that holds a value, the typed
frame of a place is that of any other place of the frame. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamD

/-! ## Monotonicity of the invariants -/

theorem PlaceRk.mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {π : Place} (h : PlaceRk c A S π) : PlaceRk c A S' π :=
  ⟨h.1, h.2.1, hS _ h.2.2⟩

mutual

theorem valRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ κ' : Place} (hκ : ∀ π, c.Lower A π κ → c.Lower A π κ') {v : Value}
    (h : ValRk c A S κ v) : ValRk c A S' κ' v :=
  match h with
  | .bool => .bool
  | .num => .num
  | .amt => .amt
  | .radical => .radical
  | .text => .text
  | .range h1 h2 => .range (valRk_mono hS hκ h1) (valRk_mono hS hκ h2)
  | .list h => .list fun t ht => thunkRk_mono hS hκ (h t ht)
  | .inst h hr => .inst (hS _ h) hr
  | .keyed h1 h2 h3 =>
    .keyed (fun r hr => hS _ (h1 r hr)) h2 (fun r hr v hv => valRk_mono hS hκ (h3 r hr v hv))

theorem thunkRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ κ' : Place} (hκ : ∀ π, c.Lower A π κ → c.Lower A π κ') {t : Thunk}
    (h : ThunkRk c A S κ t) : ThunkRk c A S' κ' t :=
  match h with
  | .ready h => .ready (valRk_mono hS hκ h)
  | .pending h hl => .pending (PlaceRk.mono hS h) (hκ _ hl)

end

theorem FrameClosed.mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop}
    (hS : ∀ Ψ, S Ψ → S' Ψ) {Ψ : Frame} (h : FrameClosed c A S Ψ) : FrameClosed c A S' Ψ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5⟩
  · intro k e' Φ' hk
    obtain ⟨hp, hl⟩ := h1 k e' Φ' hk
    exact ⟨PlaceRk.mono hS hp, hl⟩
  · intro l e' Φ' hk
    obtain ⟨hp, hl⟩ := h2 l e' Φ' hk
    exact ⟨PlaceRk.mono hS hp, hl⟩
  · intro k v hk op l b ho hb
    exact valRk_mono hS (fun _ h => h) (h3 k v hk op l b ho hb)
  · intro l fb v hk
    exact valRk_mono hS (fun _ h => h) (h4 l fb v hk)

/-- A value that is below a place is below a place above it. -/
theorem lower_up {c : Ctx} {A : Annotations} {κ κ' : Place} (h : c.Lower A κ κ') :
    ∀ π, c.Lower A π κ → c.Lower A π κ' := fun _ h' => c.lower_trans A h' h

/-- The elements of a list value are thunks of the place that holds it. -/
theorem valRk_asList {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ : Place} {v : Value}
    {ts : List Thunk} (h : ValRk c A S κ v) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, ThunkRk c A S κ t := by
  cases h with
  | list h =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    exact h
  | keyed h1 h2 h3 =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.inst (h1 r hr) (h2 r hr))
  | bool => simp [Value.asList?] at hv
  | num => simp [Value.asList?] at hv
  | amt | radical => simp [Value.asList?] at hv
  | text => simp [Value.asList?] at hv
  | range => simp [Value.asList?] at hv
  | inst => simp [Value.asList?] at hv

/-- A list of thunks is a list value of the place that holds them. -/
theorem valRk_list {c : Ctx} {A : Annotations} {S : Frame → Prop} {κ : Place} {ts : List Thunk}
    (h : ∀ t ∈ ts, ThunkRk c A S κ t) : ValRk c A S κ (.list ts) := .list h

/-- The typed frame of a place is that of every place of the frame. -/
theorem tiedTy_frame {c : Ctx} {A : Annotations} {Φ : Frame} {e : Expr}
    (hTy : TiedTy c A ⟨Φ, e⟩) (x : Expr) : TiedTy c A ⟨Φ, x⟩ := hTy

end RankFamD

end Lemma.Ir
