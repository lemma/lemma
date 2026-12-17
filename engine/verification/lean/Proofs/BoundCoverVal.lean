module
public import Proofs.BoundCoverNodes
public import Proofs.BoundInstances

/-! The cover of the answer (`Program.bound`): the values that cover holds of. A value is covered
when every thunk in it is a covered place with a covered frame, and every instance in it is made by
the answer, with covered arguments. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

mutual

/-- A value whose thunks are places of `cov` in frames of `cov`, and whose instances are `mad`,
through ranges, lists, instances and the rows and key values of keyed tables. -/
inductive VC (cov : Place → Prop) (mad : Instance → Prop) : Value → Prop where
  | bool (b : Bool) : VC cov mad (.bool b)
  | num (q : ℚ) : VC cov mad (.num q)
  | radical (x : Radical) (d : Dimension) : VC cov mad (.radical x d)
  | amt (q : ℚ) (m : Meas) : VC cov mad (.amt q m)
  | text (s : List Nat) : VC cov mad (.text s)
  | range {lo hi : Value} (h1 : VC cov mad lo) (h2 : VC cov mad hi) : VC cov mad (.range lo hi)
  | list {ts : List Thunk} (h : ∀ t ∈ ts, TC cov mad t) : VC cov mad (.list ts)
  | inst {j : Instance} (h : IC cov mad j) : VC cov mad (.inst j)
  | keyed {rows : List (Instance × List Value)} (h : ∀ r ∈ rows, IC cov mad r.1)
      (hk : ∀ r ∈ rows, ∀ x ∈ r.2, VC cov mad x) : VC cov mad (.keyed rows)

inductive TC (cov : Place → Prop) (mad : Instance → Prop) : Thunk → Prop where
  | ready {v : Value} (h : VC cov mad v) : TC cov mad (.ready v)
  | pending {e : Expr} {Φ : Frame} (hc : cov ⟨Φ, e⟩) (hi : IC cov mad Φ.instance)
      (hb : ∀ b ∈ Φ.bound, TC cov mad b.1.1) : TC cov mad (.pending e Φ)

inductive IC (cov : Place → Prop) (mad : Instance → Prop) : Instance → Prop where
  | mk {d : Nat} {p : Key} {args : List (Nat × Thunk)} (hm : mad (.mk d p args))
      (h : ∀ a ∈ args, TC cov mad a.2) : IC cov mad (.mk d p args)

end

variable {cov : Place → Prop} {mad : Instance → Prop}

/-- The frame of a covered place: its instance and its binders are covered. -/
def FC (cov : Place → Prop) (mad : Instance → Prop) (Φ : Frame) : Prop :=
  IC cov mad Φ.instance ∧ ∀ b ∈ Φ.bound, TC cov mad b.1.1

/-- A covered place in a covered frame. -/
def Cv (cov : Place → Prop) (mad : Instance → Prop) (π : Place) : Prop :=
  cov π ∧ FC cov mad π.frame

/-- An outcome is covered when it is a covered value or a violation. -/
def OC (cov : Place → Prop) (mad : Instance → Prop) : Outcome → Prop
  | .val v => VC cov mad v
  | .violation .. => True

theorem IC.made {j : Instance} (h : IC cov mad j) : mad j := by
  cases h with
  | mk hm _ => exact hm

theorem IC.arg {j : Instance} (h : IC cov mad j) : ∀ a ∈ j.arguments, TC cov mad a.2 := by
  cases h with
  | mk _ h => exact h

theorem TC.pending_cv {e : Expr} {Φ : Frame} (h : TC cov mad (.pending e Φ)) :
    Cv cov mad ⟨Φ, e⟩ := by
  cases h with
  | pending hc hi hb => exact ⟨hc, hi, hb⟩

theorem TC.of_cv {e : Expr} {Φ : Frame} (h : Cv cov mad ⟨Φ, e⟩) : TC cov mad (.pending e Φ) :=
  TC.pending h.1 h.2.1 h.2.2

theorem VC.asList {v : Value} {ts : List Thunk} (h : VC cov mad v) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, TC cov mad t := by
  cases h with
  | list h => simp only [Value.asList?, Option.some.injEq] at hv; subst hv; exact h
  | keyed h _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact TC.ready (VC.inst (h r hr))
  | _ => simp [Value.asList?] at hv

theorem OC.violation {S : List Source} {h : S ≠ []} : OC cov mad (.violation S h) := trivial

theorem OC.raise (c : Ctx) (Φ : Frame) (r : Requirement) : OC cov mad (c.raise Φ r) := trivial

theorem OC.violationOf {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    OC cov mad o := by
  unfold _root_.Lemma.Ir.violationOf at h
  split at h
  · simp at h
  · cases h; trivial

theorem OC.val_iff {v : Value} : OC cov mad (.val v) ↔ VC cov mad v := Iff.rfl

/-- A value that holds no thunk and no instance. -/
def IsPlain : Value → Prop
  | .bool _ => True
  | .num _ => True
  | .radical .. => True
  | .amt .. => True
  | .text _ => True
  | _ => False

theorem VC.of_plain {v : Value} (h : IsPlain v) : VC cov mad v := by
  cases v <;> first | exact False.elim h | constructor

theorem make_plain (s : Sc) (d : Dimension) : IsPlain (make s d) := by
  cases s <;> simp only [make] <;> (try split) <;> simp [IsPlain]

theorem exact_plain {k : ℚ → Sc} {d : Dimension} {q : ℚ} {v : Value}
    (h : exact k d q = .ok v) : IsPlain v := by
  unfold exact at h
  split at h
  · cases h; exact make_plain _ _
  · cases h

theorem holds_plain {b : Prop} [Decidable b] {v : Value} (h : holds b = .ok v) : IsPlain v := by
  unfold holds at h
  cases h
  trivial

theorem divided_plain {k : ℚ → Sc} {d : Dimension} {q x : ℚ} {v : Value}
    (h : divided k d q x = .ok v) : IsPlain v := by
  unfold divided at h
  split at h
  · cases h
  · exact exact_plain h

theorem stepped_plain {k : ℚ → Sc} {d : Dimension} {r : ℚ → Int} {q s : ℚ} {v : Value}
    (h : stepped k d r q s = .ok v) : IsPlain v := by
  unfold stepped at h
  split at h
  · exact exact_plain h
  · cases h

theorem approximate_plain {δ : Precision} {k : ℚ → Sc} {op : Op} {x y : ℚ} {v : Value}
    (h : approximate δ k op x y = .ok v) : IsPlain v := by
  unfold approximate at h
  split at h
  · cases h
  · split at h
    · split at h
      · exact exact_plain h
      · split at h
        · exact exact_plain h
        · cases h
    · cases h

theorem powered_plain {δ : Precision} {a : ℚ} {d : Dimension} {n : ℚ} {v : Value}
    (h : powered δ a d n = some (.ok v)) : IsPlain v := by
  unfold powered at h
  split at h
  · simp only [Option.some.injEq] at h
    exact approximate_plain h
  · split at h
    · split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        exact exact_plain h
    · simp at h

end BoundProof

end Lemma.Ir
