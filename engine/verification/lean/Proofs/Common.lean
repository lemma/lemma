module
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Pi
public import Specification.Ir.Evidence
public import Specification.Ir.Hnf
public import Specification.Ir.Query
public import Specification.Ir.Reports
public import Specification.Ir.Representable
public import Specification.Ir.Static

/-! # Facts that several parts of the proofs need, and that need no other proof, about the specification alone -/

@[expose] public section

namespace Lemma.Ir
open Classical

theorem hasExpr_part {P : Program} {e p : Expr} (h : P.HasExpr e) (hp : p ∈ e.parts) :
    P.HasExpr p := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, ?_⟩
  rcases h with ⟨m, hm, hs⟩ | ⟨t, ht, r, hr, hs | rfl⟩
  · exact Or.inl ⟨m, hm, Relation.ReflTransGen.head hp hs⟩
  · exact Or.inr ⟨t, ht, r, hr, Or.inl (Relation.ReflTransGen.head hp hs)⟩
  · simp [Expr.parts] at hp

end Lemma.Ir

namespace Lemma.Ir

theorem parts_sizeOf_lt (e p : Expr) (h : p ∈ e.parts) : sizeOf p < sizeOf e := by
  cases e <;> simp [Expr.parts] at h
  all_goals first
    | (subst h; (first | (simp; done) | (simp; omega)))
    | (rcases h with (h | h) <;> (subst h; (first | (simp; done) | (simp; omega))))
    | (have := List.sizeOf_lt_of_mem h; (first | (simp; done) | (simp; omega)))
    | (obtain ⟨a, ha⟩ := h; have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega)
    | (obtain ⟨a, b, c, ha⟩ := h; have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega)
    | (rcases h with (h | h)
       · subst h; (first | (simp; done) | (simp; omega))
       · have := List.sizeOf_lt_of_mem h; (first | (simp; done) | (simp; omega)))
    | (rcases h with (h | ⟨a, b, hab, (h | h)⟩)
       · subst h; (first | (simp; done) | (simp; omega))
       · subst h; have := List.sizeOf_lt_of_mem hab; simp at this ⊢; omega
       · subst h; have := List.sizeOf_lt_of_mem hab; simp at this ⊢; omega)

theorem fits_parts {a : Ann} {e : Expr} (h : Ann.Fits a e) :
    a.parts.length = e.parts.length ∧ ∀ p ∈ a.parts.zip e.parts, Ann.Fits p.1 p.2 := by
  cases h with
  | node hl h => exact ⟨hl, h⟩

theorem mapM_value_eq {os : List Outcome} {vs : List Value} (h : os.mapM Outcome.value? = some vs) :
    os = vs.map Outcome.val := by
  induction os generalizing vs with
  | nil => simp at h; subst h; rfl
  | cons o os ih =>
    cases o with
    | violation S hS => simp [Outcome.value?] at h
    | val v =>
      simp only [List.mapM_cons, Outcome.value?, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨vs', hvs, hh⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def, Option.some.injEq] at hh
      subst hh
      simp [ih hvs]

end Lemma.Ir

namespace Lemma.Ir.Hnf

theorem fits_one : Fits 1 := by
  have h : 1 < 2 ^ bits := Nat.one_lt_two_pow (by simp [bits])
  exact ⟨by simpa using h, by simpa using h⟩

end Lemma.Ir.Hnf

namespace Lemma.Ir.ListKeysProof
open Classical
variable {P : Program}

theorem keep_sub {ts : List Thunk} {vs : List Value} : ∀ t ∈ keep ts vs, t ∈ ts := by
  intro t ht
  unfold keep at ht
  obtain ⟨p, hp, hpt⟩ := List.mem_filterMap.mp ht
  split at hpt
  · cases hpt
    exact (List.of_mem_zip hp).1
  · simp at hpt

end Lemma.Ir.ListKeysProof

namespace Lemma.Ir.Typing
open Lemma.Ir
open Classical
variable {P : Program} {Γ : Scope}

theorem elem_noInstance_of_ordered {K : Elem} (h : K.Ordered) : K.NoInstance := by
  cases K <;> first | exact h.elim | trivial

theorem keyParts_unique {s : Finset Nat} {ps ps' : List KeyPart} (h : KeyParts P s ps)
    (h' : KeyParts P s ps') : ps = ps' := by
  obtain ⟨d, hd⟩ := h.1
  obtain ⟨D, hD, _, hk⟩ := h.2 d hd
  obtain ⟨D', hD', _, hk'⟩ := h'.2 d hd
  rw [hD] at hD'; cases hD'
  rw [hk] at hk'; exact Option.some.inj hk'

theorem addType_ni {a b E : Elem} (h : addType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [addType, Elem.kind?, Elem.NoInstance]

theorem mulType_ni {a b E : Elem} (h : mulType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [mulType, Elem.kind?, Elem.NoInstance]

theorem divType_ni {a b E : Elem} (h : divType a b = some E) : a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [divType, Elem.kind?, Elem.NoInstance]

theorem powType_ni {a b : Elem} {l : Option ℚ} {E : Elem} (h : powType a b l = some E) :
    a.NoInstance ∧ b.NoInstance := by
  rcases a with _|_|_|(_|_)|_|_|_ <;> rcases b with _|_|_|(_|_)|_|_|_ <;>
    simp_all [powType, Elem.kind?, Elem.NoInstance]

theorem roundType_ni {ts : List Elem} {E : Elem} (h : roundType ts = some E) :
    ∀ t ∈ ts, t.NoInstance := by
  intro t ht
  rcases ts with _ | ⟨a, _ | ⟨s, _ | ⟨x, xs⟩⟩⟩
  · simp at ht
  · simp at ht; subst ht
    rcases t with _|_|_|(_|_)|_|_|_ <;> simp_all [roundType, Elem.kind?, Elem.NoInstance]
  · simp at ht
    rcases ht with rfl | rfl
    · rcases t with _|_|_|(_|_)|_|_|_ <;> rcases s with _|_|_|(_|_)|_|_|_ <;>
        simp_all [roundType, Elem.kind?, Elem.NoInstance]
    · rcases a with _|_|_|(_|_)|_|_|_ <;> rcases t with _|_|_|(_|_)|_|_|_ <;>
        simp_all [roundType, Elem.kind?, Elem.NoInstance]
  · simp [roundType] at h

end Lemma.Ir.Typing

namespace Lemma.Ir.Typing
open Lemma.Ir
open Classical

theorem elemSub_antisymm {a b : Elem} (h : Elem.Sub a b) (h' : Elem.Sub b a) : a = b := by
  cases h with
  | refl => rfl
  | inst h1 =>
    cases h' with
    | refl => rfl
    | inst h2 => rw [Finset.Subset.antisymm h1 h2]
  | row h1 => cases h'

end Lemma.Ir.Typing

namespace Lemma.Ir.Typing
open Lemma.Ir

theorem Ann.size_node (r l : Nat) (ps : List Ann) :
    Ann.size (.node r l ps) = 1 + (ps.map Ann.size).sum := by
  rw [Ann.size]
  simp

end Lemma.Ir.Typing

namespace Lemma.Ir
open Classical

theorem Sc.cmp_self (x : Sc) : x.cmp x = some .eq := by
  cases x with
  | num q => simp [Sc.cmp]
  | ratio q => simp [Sc.cmp]
  | bool b => cases b <;> simp [Sc.cmp, compare]
  | text s => simp [Sc.cmp]

theorem view_make_num (a : ℚ) (d : Dimension) : view (make (.num a) d) = some (.num a, d) := by
  by_cases hd : d = 0
  · subst hd; simp [make, view]
  · simp [make, hd, view]

theorem view_ratio (a : ℚ) : view (.amt a .ratio) = some (.ratio a, 0) := rfl

end Lemma.Ir

namespace Lemma.Ir
open Classical
variable {c : Ctx} {M : Memo}

theorem forces_defd {t : Thunk} {rs : List Place} {o : Outcome} (h : Forces M t rs o) :
    ∀ r ∈ rs, ∃ o', M r = some o' := by
  cases h with
  | ready => intro r hr; simp at hr
  | pending hm => intro r hr; simp at hr; subst hr; exact ⟨_, hm⟩

theorem gets_defd {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ r ∈ ps, ∃ o', M r = some o' := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hm _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, hm⟩
    · exact ih r hr

end Lemma.Ir

namespace Lemma.Ir
open Classical
variable {c : Ctx} {A : Annotations} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

theorem mem_places {Φ : Frame} {es : List Expr} {r : Place}
    (h : r ∈ es.map fun e => (⟨Φ, e⟩ : Place)) : ∃ p ∈ es, r = ⟨Φ, p⟩ := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

end Lemma.Ir

namespace Lemma.Ir
open Classical

/-- An accepted request widens itself. -/
theorem Widens.refl {c : Ctx} {A : Annotations} (hS : Setup c A) : Widens c c :=
  ⟨⟨rfl, rfl, rfl, fun _ _ h => h, fun _ h h' => absurd h h'⟩, hS.intake.legal⟩

end Lemma.Ir

namespace Lemma.Ir.QueryFinitePattern
open Classical

/-- A key without the position `0` matches itself. -/
theorem finP_matches_self {k : Key} (h : Segment.position 0 ∉ k) : Key.Matches k k := by
  induction k with
  | nil => exact List.Forall₂.nil
  | cons s k ih =>
    refine List.Forall₂.cons ?_ (ih fun h' => h (List.mem_cons_of_mem _ h'))
    have hs : s ≠ .position 0 := fun he => h (he ▸ List.mem_cons_self)
    cases s with
    | position j =>
      cases j with
      | zero => exact absurd rfl hs
      | succ j => simp [Segment.Matches]
    | label l => simp [Segment.Matches]
    | application n => simp [Segment.Matches]

theorem finP_rows_row (k : Key) (l j : Nat) :
    Key.rows (k ++ [.label l, .position j]) = Key.rows k + 1 := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

theorem finP_rows_app (k : Key) (n : Nat) : Key.rows (k ++ [.application n]) = Key.rows k := by
  simp [Key.rows, Key.rowsRev, Segment.kind]

theorem finP_dnum_le (P : Program) (A : Annotations) (d : Nat) :
    P.dnum A d ≤ P.definitions.length := by
  unfold Program.dnum reachCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

end Lemma.Ir.QueryFinitePattern

namespace Lemma.Ir.QueryDepthW.Rank
open Classical
variable {w : World} {A : Annotations}

theorem RKB.asList_good {κ : Place} {v : Value} {ts : List Thunk} (hv : GoodV w A κ v)
    (h : v.asList? = some ts) : ∀ t ∈ ts, GoodT w A κ t := by
  cases hv with
  | list ht =>
    simp only [Value.asList?, Option.some.injEq] at h
    subst h
    exact ht
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at h
    subst h
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.inst (hi r hr))
  | _ => simp [Value.asList?] at h

theorem RKR.goodI_rows {i : Instance} (h : GoodI w A i) : Key.rows i.path ≤ w.rowDepth := by
  cases h with
  | mk hr _ _ _ => exact hr

theorem RKR.goodI_zero {i : Instance} (h : GoodI w A i) :
    i.path.head? = some (.position 0) → w.Rows := by
  cases h with
  | mk _ hz _ _ => exact hz

theorem RKR.goodF_inst {Φ : Frame} (h : GoodF w A Φ) : GoodI w A Φ.instance := by
  cases h with
  | mk hi _ => exact hi

end Lemma.Ir.QueryDepthW.Rank

namespace Lemma.Ir.QueryDepthW.QueryTwo
open Classical

theorem combined_noValue {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    o.NoValue := by
  unfold Outcome.combined violationOf at h
  split at h
  · cases h
  · intro v hv
    simp only [Option.some.injEq] at h
    rw [← h] at hv
    cases hv

end Lemma.Ir.QueryDepthW.QueryTwo

namespace Lemma.Ir.QueryDepthW.TS
open Classical
variable {w : World} {A : Annotations}

theorem seekGetJunction_sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => simp
  | hit => intro r hr; simp at hr; subst hr; simp
  | next _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (ih r hr)

end Lemma.Ir.QueryDepthW.TS

namespace Lemma.Ir.RankFamD
open Classical

theorem extend_owner (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    (Φ.extend op t j).owner = Φ.owner := by cases Φ; rfl

end Lemma.Ir.RankFamD

namespace Lemma.Ir.RankFamE
open Classical

theorem violationOf_noValue {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    o.NoValue := by
  unfold violationOf at h
  split at h
  · cases h
  · cases h
    intro v hv
    cases hv

theorem parseRows_mem (P : Program) :
    ∀ (fuel : Nat) (vs : List Value) (rows : List (Instance × List Value)),
      P.parseRows fuel vs = some rows →
      ∀ r ∈ rows, Value.inst r.1 ∈ vs ∧ ∀ x ∈ r.2, x ∈ vs
  | 0, vs, rows, h => by
    cases vs with
    | nil =>
      simp only [Program.parseRows, Option.some.injEq] at h
      subst h
      simp
    | cons x xs => simp [Program.parseRows] at h
  | fuel + 1, vs, rows, h => by
    cases vs with
    | nil =>
      simp only [Program.parseRows, Option.some.injEq] at h
      subst h
      simp
    | cons x xs =>
      cases x with
      | inst j =>
        simp only [Program.parseRows] at h
        obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
        by_cases hlt : xs.length < n
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨rest, hrest, rfl⟩ := h
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _
              (List.mem_of_mem_take hx)⟩
          · obtain ⟨h1, h2⟩ := parseRows_mem P fuel _ rest hrest r hr
            exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_drop h1),
              fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_drop (h2 x hx))⟩
      | bool _ => simp [Program.parseRows] at h
      | num _ => simp [Program.parseRows] at h
      | amt _ _ => simp [Program.parseRows] at h
      | text _ => simp [Program.parseRows] at h
      | range _ _ => simp [Program.parseRows] at h
      | list _ => simp [Program.parseRows] at h
      | keyed _ => simp [Program.parseRows] at h

end Lemma.Ir.RankFamE

namespace Lemma.Ir
open Classical

theorem InstanceAt.path_eq {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : i.path = q := by
  induction h with
  | root hq => simp [Instance.path, hq]
  | app _ _ _ hp _ _ => exact hp
  | row _ _ _ _ _ _ hp _ _ => exact hp

theorem Expr.parts_of_bodyOp {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.parts]

theorem Gets.length_eq {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Gets.mem_out {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ o ∈ os, ∃ p ∈ ps, M p = some o := by
  induction h with
  | nil => intro o ho; simp at ho
  | cons hm _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨_, by simp, hm⟩
    · obtain ⟨p, hp, hpm⟩ := ih o ho
      exact ⟨p, List.mem_cons_of_mem _ hp, hpm⟩

/-- A relation that fails at a node fails innermost at the end of a walk, when every step shrinks a
measure of the node. -/
theorem Walk.failsAt_exists {C N : Type} (step : C → N → Nat → C → N → Prop) (R : C → N → Prop)
    (μ : N → Nat) (hμ : ∀ c n i c' n', step c n i c' n' → μ n' < μ n) (c : C) (n : N)
    (h : ¬ R c n) : ∃ path, Walk.FailsAt step R c n path := by
  suffices key : ∀ k (c : C) (n : N), μ n = k → ¬ R c n → ∃ path, Walk.FailsAt step R c n path from
    key _ c n rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c n hk h
  by_cases hall : ∀ i c' n', step c n i c' n' → R c' n'
  · exact ⟨[], h, c, n, ⟨rfl, rfl⟩, h, hall⟩
  · push Not at hall
    obtain ⟨i, c', n', hs, hn⟩ := hall
    obtain ⟨p, _, c'', n'', hw, hi⟩ := ih (μ n') (hk ▸ hμ _ _ _ _ _ hs) c' n' rfl hn
    exact ⟨i :: p, h, c'', n'', ⟨c', n', hs, hw⟩, hi⟩

theorem Elem.Sub.trans {a b c : Elem} (h : Elem.Sub a b) (h' : Elem.Sub b c) : Elem.Sub a c := by
  cases h with
  | refl => exact h'
  | inst h1 =>
    cases h' with
    | refl => exact Elem.Sub.inst h1
    | inst h2 => exact Elem.Sub.inst (h1.trans h2)
  | row h1 =>
    cases h' with
    | refl => exact Elem.Sub.row h1
    | inst h2 => exact Elem.Sub.row (h2 h1)

theorem exists_mem_zip {α β : Type} {xs : List α} {ys : List β} (h : ys.length = xs.length)
    {x : α} (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨ys[i], List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩⟩

end Lemma.Ir

namespace Lemma.Ir.FFold
open Classical

theorem forall₂_right_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

end Lemma.Ir.FFold

namespace Lemma.Ir.FKeyed
open Classical

theorem mapM_length {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b =>
      rw [hfa] at h
      cases hr : l.mapM f with
      | none => rw [hr] at h; simp at h
      | some r' =>
        rw [hr] at h
        simp at h
        subst h
        simp [ih hr]

end Lemma.Ir.FKeyed

namespace Lemma.Ir.FPrim
open Classical

/-- When the outcomes read are all values, every place read has its value. -/
theorem Gets.values {M : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) {vs : List Value} (hm : os.mapM Outcome.value? = some vs) :
    List.Forall₂ (fun π v => M π = some (.val v)) ps vs := by
  induction h generalizing vs with
  | nil =>
    simp at hm
    subst hm
    exact List.Forall₂.nil
  | @cons π ps o os hmem _ ih =>
    cases o with
    | violation _ _ => simp [Outcome.value?] at hm
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at hm
      cases hm' : os.mapM Outcome.value? with
      | none => simp [hm'] at hm
      | some vs' =>
        simp [hm'] at hm
        subst hm
        exact List.Forall₂.cons hmem (ih hm')

end Lemma.Ir.FPrim

namespace Lemma.Ir
open Classical

theorem member_mem_label {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

end Lemma.Ir

namespace Lemma.Ir.FSeek
open Classical

/-- An outcome that is no value has every type. -/
theorem noValue_ty {P : Program} {A : Annotations} {Φ : Frame} {T : Ty}
    {o : Outcome} (hn : o.NoValue) : OutcomeTy P A Φ T o := by
  cases o with
  | val v => exact (hn v rfl).elim
  | violation => trivial

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ S hS, o = .violation S hS) ∨ ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o := by
  unfold strict at h
  split_ifs at h
  · cases hm : os.mapM Outcome.value? with
    | none => simp [hm] at h
    | some vs =>
      rw [hm] at h
      exact Or.inr ⟨vs, rfl, by simpa using h⟩
  · unfold Outcome.combined violationOf at h
    split at h
    · cases h
    · cases h
      exact Or.inl ⟨_, _, rfl⟩

end Lemma.Ir.FSeek

namespace Lemma.Ir
open Classical

theorem violationOf_violation {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' h', o = .violation S' h' := by
  unfold violationOf at h
  split_ifs at h
  cases h
  exact ⟨_, _, rfl⟩

theorem sizePlaces_length_le (names : List (Nat × Nat)) (os : List Outcome) :
    (sizePlaces names os).length ≤ names.length := by
  unfold sizePlaces
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem Forces.lift {M M' : Memo} (hs : ∀ π o, M π = some o → M' π = some o) {t : Thunk}
    {rs : List Place} {o : Outcome} (h : Forces M t rs o) : Forces M' t rs o := by
  cases h with
  | ready => exact Forces.ready
  | pending h => exact Forces.pending (hs _ _ h)

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {lefts : List α} {bs : List β}
    (h : List.Forall₂ R lefts bs) {i : Nat} {a : α} (ha : lefts[i]? = some a) :
    ∃ b, bs[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, hr⟩
    | succ i => exact ih ha

end Lemma.Ir
