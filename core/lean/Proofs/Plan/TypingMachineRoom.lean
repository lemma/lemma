module
public import Proofs.Plan.TypingMachineIdx
public import Proofs.Plan.TypingMachineDefs

/-! The tables of the typer are small: the scopes that the typer makes are distinct, and each is a
suffix of the binders of the request or the scope at a position of the expression of the request;
there are fewer of them than the binders and the positions together. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs Lemma.Ir.Typing

namespace Lemma.Link

open Classical

/-- The binders are a suffix of those of the request, or those of a scope at a position. -/
def TMSc (P : Program) (D : Nat) (e0 : Expr) (bs0 : List Ty) (bs : List Ty) : Prop :=
  (∃ k, k ≤ bs0.length ∧ bs = bs0.drop k) ∨ ∃ p e', walk P D e0 bs0 p = some (e', bs)

/-- The table of scopes holds each scope once, and every scope is one of those of the request. -/
structure TMScCnt (P : Program) (D : Nat) (e0 : Expr) (bs0 : List Ty)
    (nodes : List plan.typing.ScopeNode) : Prop where
  dist : ∀ (i j : Nat) (n m : plan.typing.ScopeNode), nodes[i]? = some n → nodes[j]? = some m →
    n.parent = m.parent → (∃ T, TyRep n.ty T ∧ TyRep m.ty T) → i = j
  mem : ∀ (i : Nat) (n : plan.typing.ScopeNode), nodes[i]? = some n →
    ∃ bs, ScopeIdRep nodes (i + 1) bs ∧ TMSc P D e0 bs0 bs

theorem scopeId_inj {nodes : List plan.typing.ScopeNode}
    (hd : ∀ (i j : Nat) (n m : plan.typing.ScopeNode), nodes[i]? = some n → nodes[j]? = some m →
      n.parent = m.parent → (∃ T, TyRep n.ty T ∧ TyRep m.ty T) → i = j)
    {id id' : Nat} {bs : List Ty} (h : ScopeIdRep nodes id bs) (h' : ScopeIdRep nodes id' bs) :
    id = id' := by
  induction h generalizing id' with
  | nil => cases h'; rfl
  | @cons id n T bs hid hn ht hr ih =>
    cases h' with
    | cons hid' hn' ht' hr' =>
      rename_i n' 
      have hp : n.parent.val = n'.parent.val := ih hr'
      have := hd (id - 1) (id' - 1) n n' hn hn' (UScalar.eq_of_val_eq hp) ⟨T, ht, ht'⟩
      omega

noncomputable def scNum (P : Program) (D : Nat) (e0 : Expr) (bs0 : List Ty) (a : Ann)
    (bs : List Ty) : Nat :=
  if h : ∃ k, k ≤ bs0.length ∧ bs = bs0.drop k then h.choose
  else if h2 : ∃ p e', walk P D e0 bs0 p = some (e', bs) then bs0.length + 1 + idx a h2.choose
  else 0

theorem scNum_suffix {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {a : Ann}
    {bs : List Ty} (h : ∃ k, k ≤ bs0.length ∧ bs = bs0.drop k) :
    scNum P D e0 bs0 a bs = h.choose := by
  unfold scNum
  simp only [h, ↓reduceDIte]

theorem scNum_walk {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {a : Ann}
    {bs : List Ty} (h : ¬ ∃ k, k ≤ bs0.length ∧ bs = bs0.drop k)
    (h2 : ∃ p e', walk P D e0 bs0 p = some (e', bs)) :
    scNum P D e0 bs0 a bs = bs0.length + 1 + idx a h2.choose := by
  unfold scNum
  simp only [h, h2, ↓reduceDIte]

theorem scNum_lt {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {a : Ann} {bs : List Ty}
    (hfit : Ann.Fits a e0) (hsc : TMSc P D e0 bs0 bs) :
    scNum P D e0 bs0 a bs < bs0.length + 1 + a.size := by
  by_cases h : ∃ k, k ≤ bs0.length ∧ bs = bs0.drop k
  · rw [scNum_suffix h]
    have := h.choose_spec.1
    have := Ann.size_pos a
    omega
  · have h2 : ∃ p e', walk P D e0 bs0 p = some (e', bs) := by
      rcases hsc with hs | hw
      · exact absurd hs h
      · exact hw
    rw [scNum_walk h h2]
    obtain ⟨e', he'⟩ := h2.choose_spec
    obtain ⟨a', ha', _⟩ := walk_ann P D _ a e0 bs0 e' bs hfit he'
    have := idx_bound _ a a' ha'
    have := Ann.size_pos a'
    omega

theorem scNum_inj {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {a : Ann}
    {bs1 bs2 : List Ty} (hfit : Ann.Fits a e0) (h1 : TMSc P D e0 bs0 bs1)
    (h2 : TMSc P D e0 bs0 bs2) (he : scNum P D e0 bs0 a bs1 = scNum P D e0 bs0 a bs2) :
    bs1 = bs2 := by
  have hw : ∀ {bs : List Ty}, TMSc P D e0 bs0 bs → ¬ (∃ k, k ≤ bs0.length ∧ bs = bs0.drop k) →
      ∃ p e', walk P D e0 bs0 p = some (e', bs) := by
    intro bs hsc hn
    rcases hsc with hs | hw
    · exact absurd hs hn
    · exact hw
  by_cases hs1 : ∃ k, k ≤ bs0.length ∧ bs1 = bs0.drop k
  · by_cases hs2 : ∃ k, k ≤ bs0.length ∧ bs2 = bs0.drop k
    · rw [scNum_suffix hs1, scNum_suffix hs2] at he
      rw [hs1.choose_spec.2, hs2.choose_spec.2, he]
    · rw [scNum_suffix hs1, scNum_walk hs2 (hw h2 hs2)] at he
      have := hs1.choose_spec.1
      omega
  · by_cases hs2 : ∃ k, k ≤ bs0.length ∧ bs2 = bs0.drop k
    · rw [scNum_walk hs1 (hw h1 hs1), scNum_suffix hs2] at he
      have := hs2.choose_spec.1
      omega
    · have hw1 := hw h1 hs1
      have hw2 := hw h2 hs2
      rw [scNum_walk hs1 hw1, scNum_walk hs2 hw2] at he
      have hi : idx a hw1.choose = idx a hw2.choose := by omega
      obtain ⟨e1, he1⟩ := hw1.choose_spec
      obtain ⟨e2, he2⟩ := hw2.choose_spec
      obtain ⟨a1, ha1, _⟩ := walk_ann P D _ a e0 bs0 e1 bs1 hfit he1
      obtain ⟨a2, ha2, _⟩ := walk_ann P D _ a e0 bs0 e2 bs2 hfit he2
      have hp := idx_inj _ a _ a1 a2 ha1 ha2 hi
      rw [← hp, he1] at he2
      simp only [Option.some.injEq, Prod.mk.injEq] at he2
      exact he2.2

/-- The table of scopes of the typer has fewer scopes than the binders and the positions. -/
theorem scopes_len_le {P : Program} {D : Nat} {e0 : Expr} {bs0 : List Ty} {a : Ann}
    {nodes : List plan.typing.ScopeNode} (hc : TMScCnt P D e0 bs0 nodes) (hfit : Ann.Fits a e0) :
    nodes.length ≤ bs0.length + 1 + a.size := by
  classical
  let bsOf : Nat → List Ty := fun i =>
    if h : ∃ bs, ScopeIdRep nodes (i + 1) bs ∧ ∃ n, nodes[i]? = some n ∧ TMSc P D e0 bs0 bs then
      h.choose else []
  have hbs : ∀ i, i < nodes.length → ScopeIdRep nodes (i + 1) (bsOf i) ∧ TMSc P D e0 bs0 (bsOf i) := by
    intro i hi
    obtain ⟨n, hn⟩ : ∃ n, nodes[i]? = some n := ⟨nodes[i], List.getElem?_eq_getElem hi⟩
    obtain ⟨bs, hr, hs⟩ := hc.mem i n hn
    have h : ∃ bs, ScopeIdRep nodes (i + 1) bs ∧ ∃ n, nodes[i]? = some n ∧ TMSc P D e0 bs0 bs :=
      ⟨bs, hr, n, hn, hs⟩
    simp only [bsOf, h, ↓reduceDIte]
    obtain ⟨h1, n', _, h3⟩ := h.choose_spec
    exact ⟨h1, h3⟩
  have hinj : Set.InjOn (fun i => scNum P D e0 bs0 a (bsOf i)) (↑(Finset.range nodes.length)) := by
    intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := scNum_inj hfit (hbs i hi).2 (hbs j hj).2 he
    have hid := scopeId_inj hc.dist (hbs i hi).1 (this ▸ (hbs j hj).1)
    omega
  have hmap : ∀ i ∈ Finset.range nodes.length,
      (fun i => scNum P D e0 bs0 a (bsOf i)) i ∈ Finset.range (bs0.length + 1 + a.size) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    exact scNum_lt hfit (hbs i hi).2
  have := Finset.card_le_card_of_injOn _ hmap hinj
  simpa using this

end Lemma.Link
