import LemmaVerified.CheckerRank

/-!
# Proof 2: what `check` establishes

`check_spec`: `check.check` returns `ok` on every program, and when it accepts one, the
term pass (`TermsOK`), the member pass (`MembersOK`) and ranking (`RankedOK`) hold.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {S : Type}

/-- Everything the checker establishes about an accepted program. -/
def Accepted (inst : program.Scalar S) (P : program.Program S) (c : check.Checked) : Prop :=
  ∃ (lists : List (Option Usize)) (scopes : List check.Scope), lists.length = P.binders.val.length ∧
    TermsOK inst P lists scopes c.syns.val ∧ MembersOK P scopes c.syns.val ∧
    RankedOK P c.syns.val lists c.needs.val c.ranks

theorem raise_pre (inst : program.Scalar S) (P : program.Program S) (lists : List (Option Usize))
    (scopes : List check.Scope) (syns : List check.Syn) (hT : TermsOK inst P lists scopes syns)
    (hM : MembersOK P scopes syns) : RaisePre P P.terms.val.length := by
  obtain ⟨hsl, -, hts⟩ := hT
  have hdef : ∀ d (hd : d < P.defs.val.length), P.defs.val[(⟨d, by scalar_tac⟩ : Usize).val]? =
      some P.defs.val[d] := fun d hd => by show P.defs.val[d]? = _; simp [hd]
  refine ⟨fun d hd pd hpd => ?_, fun d hd rd hrd => ?_, fun d hd pv hpv => ?_, fun g hg a ha => ?_,
    fun t ht d nm args provides he => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := hM.params ⟨d, by scalar_tac⟩ _ (hdef d hd) pd hpd
    exact ⟨fun a ha => by have := (h1 a ha).1; omega, fun pr hpr a ha => by have := (h2 pr hpr a ha).1; omega⟩
  · have := (hM.results ⟨d, by scalar_tac⟩ _ (hdef d hd) rd hrd).2.1; omega
  · obtain ⟨ig, hig, hm⟩ := hM.providers ⟨d, by scalar_tac⟩ _ (hdef d hd) pv hpv
    exact ⟨(List.getElem?_eq_some_iff.1 hig).1, by have := hm.1; omega⟩
  · have := hM.implicits P.implicits.val[g] (List.getElem_mem hg)
    rw [ha] at this
    have := this.1; omega
  · obtain ⟨hso, htl⟩ := hts t ht
    rw [he] at hso htl
    obtain ⟨dd, hdd, ha, hp, -⟩ := htl
    have hd : d.val < P.defs.val.length := (List.getElem?_eq_some_iff.1 hdd).1
    have hdd' : P.defs.val[d.val] = dd := (List.getElem?_eq_some_iff.1 hdd).2
    refine ⟨hd, fun b hb hd' => ?_, fun b hb => ?_⟩
    · obtain ⟨pd, hpd, -⟩ := ha b hb
      refine ⟨by rw [hdd']; exact (List.getElem?_eq_some_iff.1 hpd).1, ?_⟩
      have := hso.lt (b.2, none) (by simp [kidsOf]; exact Or.inl ⟨b.1, by simpa using hb⟩)
      simp only at this
      omega
    · obtain ⟨ig, hig, -⟩ := hp b hb
      refine ⟨(List.getElem?_eq_some_iff.1 hig).1, ?_⟩
      have := hso.lt (b.2, none) (by simp [kidsOf]; exact Or.inr ⟨b.1, by simpa using hb⟩)
      simp only at this
      omega

/-- `check` returns `ok` on every program, and an accepted program satisfies `Accepted`. -/
theorem check_spec (inst : program.Scalar S) (hl : LawfulScalar inst) (P : program.Program S) :
    ∃ r, check.check inst P = ok r ∧ ∀ c, r = .Ok c → Accepted inst P c := by
  unfold check.check
  obtain ⟨lists, hlists, hll⟩ := binder_lists_spec P
  obtain ⟨r, hr, hri⟩ := check_loop_spec inst hl P lists
  cases r with
  | Err e => exact ⟨_, by simp [hlists, hr]; rfl, fun c h => by cases h⟩
  | Ok pr =>
    rcases pr with ⟨scopes, syns⟩
    have hT := hri scopes syns rfl
    have hlen : (alloc.vec.Vec.deref syns).val.length = (alloc.vec.Vec.deref scopes).val.length := by
      simp [hT.1, hT.2.1]
    obtain ⟨m, hm, hmi⟩ := check_members_spec P (alloc.vec.Vec.deref scopes) (alloc.vec.Vec.deref syns) hlen
    cases m with
    | Err e => exact ⟨_, by simp [hlists, hr, hm]; rfl, fun c h => by cases h⟩
    | Ok u =>
      have hM : MembersOK P scopes.val syns.val := by simpa using hmi rfl
      have hk : ∀ j (h : j < P.terms.val.length), ∀ k ∈ kidsOf P.terms.val[j], k.1.val < j :=
        fun j h => (hT.2.2 j h).1.lt
      have hv : ∀ j (h : j < P.terms.val.length),
          TermValid P (alloc.vec.Vec.deref syns).val (alloc.vec.Vec.deref lists).val j P.terms.val[j] := by
        intro j h
        have := valid_of_tlocal inst P syns.val lists.val j _ P.terms.val[j] (hk j h) (hT.2.2 j h).2
        simpa using this
      obtain ⟨x, hx, hxi⟩ := rank_spec P (alloc.vec.Vec.deref syns) (alloc.vec.Vec.deref lists)
        (by simp [hT.2.1]) hk hv (raise_pre inst P lists.val scopes.val syns.val hT hM)
      cases x with
      | Err e => exact ⟨_, by simp [hlists, hr, hm, hx]; rfl, fun c h => by cases h⟩
      | Ok nr =>
        rcases nr with ⟨needs, R⟩
        refine ⟨_, by simp [hlists, hr, hm, hx]; rfl, fun c h => ?_⟩
        cases h
        exact ⟨lists.val, scopes.val, hll, hT, hM, by simpa using hxi needs R rfl⟩

end LemmaVerified
