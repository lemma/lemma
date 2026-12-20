module
public import Proofs.RankInvSpec
public import Proofs.RankFamF1

/-! Tools of the rank preservation lemmas of the logic and list operator families: the rank
invariants are monotone in the set of good frames and in the place that holds a value, the typed
frame of a place is that of any other place of the frame. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamD

/-! ## Monotonicity of the invariants -/

mutual

theorem valRk_mono {c : Ctx} {A : Annotations} {S S' : Frame → Prop} (hS : ∀ Ψ, S Ψ → S' Ψ)
    {κ κ' : Place} (hκ : ∀ π, c.Lower A π κ → c.Lower A π κ') {v : Value}
    (h : ValRk c A S κ v) : ValRk c A S' κ' v :=
  match h with
  | .bool => .bool
  | .num => .num
  | .amt => .amt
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
  | .pending h hl => .pending (Lemma.Ir.PlaceRk.mono hS h) (hκ _ hl)

end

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
  | amt => simp [Value.asList?] at hv
  | text => simp [Value.asList?] at hv
  | range => simp [Value.asList?] at hv
  | inst => simp [Value.asList?] at hv

/-- The typed frame of a place is that of every place of the frame. -/
theorem tiedTy_frame {c : Ctx} {A : Annotations} {Φ : Frame} {e : Expr}
    (hTy : TiedTy c A ⟨Φ, e⟩) (x : Expr) : TiedTy c A ⟨Φ, x⟩ := hTy

end RankFamD

end Lemma.Ir
