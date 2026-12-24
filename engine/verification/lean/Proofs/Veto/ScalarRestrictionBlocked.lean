module
public import Proofs.Veto.ScalarRestrictionFixed

@[expose] public section

namespace Lemma.Ir.ScalarRestriction

/-- A proof that a place cannot yield a value. A child suffices only
when every value of the parent requires that child's value. In particular
this never propagates failure through an inspection or a short circuit. -/
inductive Blocked (c : Ctx) : Place → Prop where
  | failure {π o} (fixed : Fixed c π o) (failed : o.NoValue) : Blocked c π
  | stated {Φ goal args ty} : Blocked c ⟨Φ,.violate goal args ty⟩
  | operand {Φ p x} (part : p ∈ Expr.strictParts x)
      (child : Blocked c ⟨Φ,p⟩) : Blocked c ⟨Φ,x⟩
  | reference {Φ : Frame} {l D m}
      (definition : c.prog.definitions[Φ.instance.definition]? = some D)
      (member : D.member l = some m)
      (child : Blocked c ⟨Φ.instance.frame l,m.expr⟩) : Blocked c ⟨Φ,.name l⟩
  | test {Φ d g y bs ty} (child : Blocked c ⟨Φ,g⟩) :
      Blocked c ⟨Φ,.choose d (bs ++ [(g,y)]) ty⟩
  | selected {Φ d g y b ty} (test : Fixed c ⟨Φ,g⟩ (.val (.bool b)))
      (child : Blocked c ⟨Φ,if b then y else d⟩) :
      Blocked c ⟨Φ,.choose d [(g,y)] ty⟩
  | alternatives {Φ d bs ty} (fallback : Blocked c ⟨Φ,d⟩)
      (arms : ∀ a ∈ bs, Blocked c ⟨Φ,a.2⟩) : Blocked c ⟨Φ,.choose d bs ty⟩

variable {c t : Ctx} {A : Annotations} {π : Place} {o : Outcome} {es : List Entry}

theorem Blocked.later (blocked : Blocked c π) (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) : Blocked t π := by
  induction blocked with
  | failure fixed failed => exact .failure (fixed.later setup valid ext) failed
  | stated => exact .stated
  | operand part _ ih => exact .operand part ih
  | reference defn member _ ih => exact .reference (by rw [ext.1]; exact defn) member ih
  | test _ ih => exact .test ih
  | selected test _ ih => exact .selected (test.later setup valid ext) ih
  | alternatives _ _ fallback arms => exact .alternatives fallback arms

private theorem all_arms {Φ : Frame} {d bs rs} {M : Memo}
    (choice : Chooses M Φ bs d rs o)
    (fallback : ∀ v, M ⟨Φ,d⟩ = some v → v.NoValue)
    (arms : ∀ a ∈ bs, ∀ v, M ⟨Φ,a.2⟩ = some v → v.NoValue) : o.NoValue := by
  induction choice with
  | default h => exact fallback _ h
  | isTrue _ h => exact arms _ List.mem_cons_self _ h
  | isFalse _ _ ih => exact ih fallback (fun a h => arms a (List.mem_cons_of_mem _ h))
  | other _ no => exact no

theorem Blocked.read (blocked : Blocked c π) (setup : Setup c A)
    (law : TotalLaw c es) (lookup : Memo.ofEntries es π = some o) : o.NoValue := by
  induction blocked generalizing o with
  | failure fixed failed => exact (fixed.read setup law lookup).symm ▸ failed
  | stated =>
    obtain ⟨_,step⟩ := memo_step law lookup
    cases step with
    | violate _ rule =>
      refine strict_raise_noValue ?_ rule
      intro vs result eq
      cases eq
      exact QueryDepthW.Rank.RKR.raise_noValue _ _ _
  | operand part _ ih =>
    obtain ⟨_,step⟩ := memo_step law lookup
    exact step.strictPart part (fun _ => ih)
  | reference defn member _ ih =>
    obtain ⟨_,step⟩ := memo_step law lookup
    cases step with
    | «name» d hm read =>
      rw [defn] at d
      cases d
      rw [member] at hm
      cases hm
      exact ih read
  | test _ ih =>
    obtain ⟨_,step⟩ := memo_step law lookup
    cases step with
    | choose h =>
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at h
      cases h with
      | isTrue check _ | isFalse check _ => exact (ih check _ rfl).elim
      | other _ no => exact no
  | selected test _ ih =>
    obtain ⟨_,step⟩ := memo_step law lookup
    cases step with
    | choose h =>
      rw [List.reverse_singleton] at h
      cases h with
      | isTrue check read =>
        cases test.read setup law check
        exact ih read
      | isFalse check rest =>
        cases test.read setup law check
        cases rest with
        | default read => exact ih read
      | other _ no => exact no
  | alternatives _ _ fallback arms =>
    obtain ⟨_,step⟩ := memo_step law lookup
    cases step with
    | choose h =>
      exact all_arms h (fun _ => fallback)
        (fun a mem _ => arms a (List.mem_reverse.mp mem))

theorem Blocked.no_completion (blocked : Blocked c π) (setup : Setup c A) :
    NoCompletion c A π := by
  rintro t ext ⟨valid,_,_,_,ts,total,e,he,loc,v,value⟩
  have lookup := Memo.ofEntries_of_mem total.1.1 he
  rw [loc] at lookup
  exact (blocked.later setup valid ext).read valid total lookup v value

end Lemma.Ir.ScalarRestriction
