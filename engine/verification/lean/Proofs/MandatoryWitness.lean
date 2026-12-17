module
public import Proofs.RequiredInputs
public import Proofs.Mandatory
public import Specification.Ir.Answering
public import Proofs.StructuralAnswers
public import Proofs.Bound

/-! A successful request can remove requirements only for keys it omits.
The finite intersection below is a certificate about an analysis result.
It does not decide which requests can succeed. -/

@[expose] public section

namespace Lemma.Ir

namespace MustKeys

def requires : MustKeys → Key → Prop
  | .all, _ => True
  | .keys ks, k => k ∈ ks

def intersect : MustKeys → List Key → MustKeys
  | .all, supplied => .keys supplied
  | .keys ks, supplied => .keys (ks.filter fun k => k ∈ supplied)

theorem intersect_iff (r : MustKeys) (ks : List Key) (k : Key) :
    (r.intersect ks).requires k ↔ r.requires k ∧ k ∈ ks := by
  cases r <;> simp [intersect,requires]

theorem fold_iff (r : MustKeys) (samples : List (List Key)) (k : Key) :
    (samples.foldl intersect r).requires k ↔ r.requires k ∧ ∀ ks ∈ samples, k ∈ ks := by
  induction samples generalizing r with
  | nil => simp
  | cons xs rest ih => simp [ih,intersect_iff,and_assoc]

theorem ordered (ks : List Key) (samples : List (List Key)) :
    ∃ ys, samples.foldl intersect (.keys ks) = .keys ys ∧ List.Sublist ys ks := by
  induction samples generalizing ks with
  | nil => exact ⟨ks,rfl,List.Sublist.refl _⟩
  | cons xs rest ih =>
    obtain ⟨ys,eq,sub⟩ := ih (ks.filter fun k => k ∈ xs)
    exact ⟨ys,eq,sub.trans (List.filter_sublist ..)⟩

/-- One successful request already reduces an all-keys result to a finite list.
A family with no successes cannot remove a key. -/
theorem witnesses (r : MustKeys) (success : Ctx → Prop)
    (legal : ∀ w, success w → w.FiniteIntake) :
    ∃ samples : List (List Key),
      (∀ ks ∈ samples, ∃ w, success w ∧ ∀ k, k ∈ ks ↔ w.req k ≠ none) ∧
      ∀ k, (samples.foldl intersect r).requires k ↔ r.requires k ∧ RequiredInput success k := by
  classical
  obtain ⟨ws,ok,complete⟩ := RequiredInput.witnesses legal
  let keys := fun w : ↥ws => (legal w (ok w w.property)).finite.toFinset.toList
  refine ⟨ws.attach.toList.map keys,?_,?_⟩
  · intro ks hk
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hk
    exact ⟨w,ok w w.property,by simp [keys]⟩
  intro k
  rw [fold_iff,complete]
  apply and_congr_right
  intro _
  constructor
  · intro h w hw
    simpa [keys] using h (keys ⟨w,hw⟩) (List.mem_map.mpr ⟨⟨w,hw⟩,by simp,rfl⟩)
  · intro h ks hk
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hk
    simpa [keys] using h w w.property

end MustKeys

namespace Execution

/-- A success with no request weight, depth or entry ceiling. -/
def Success (c : Ctx) (π : Place) (w : Ctx) : Prop :=
  w.FiniteIntake ∧ w.prog = c.prog ∧ w.δ = c.δ ∧ w.ann = c.ann ∧
  ∃ es, Total w es ∧ ∃ e ∈ es, e.place = π ∧ ∃ v, e.outcome = .val v

variable {c w : Ctx} {π : Place} {A : Annotations} {L : Limits} {k : Key}

/-- A value in an ordinary run witnesses success without executing any
additional places. A violation at that place rules out success on this input. -/
theorem Evaluation.success_at {es : List Entry} {e : Entry} (run : Evaluation w es)
    (setup : StructuralSetup w A) (program : w.prog = c.prog) (prec : w.δ = c.δ)
    (ann : w.ann = c.ann) (found : e ∈ es) :
    Success c e.place w ↔ ∃ v, e.outcome = .val v := by
  constructor
  · rintro ⟨_,_,_,_,total,law,other,mem,place,value⟩
    rw [(determinism w es total run.1 law.1 e found other mem place.symm).1]
    exact value
  · intro value
    obtain ⟨sweep,more⟩ := setup.sweep
    obtain ⟨total,all⟩ := setup.total
    exact ⟨setup.intake,program,prec,ann,total,all,e,
      more.in_total all (run.in_sweep more found),rfl,value⟩

/-- At a root, ordinary evaluations suffice to test the semantic requirement
over all finite requests, including requests outside any fixed row allowance. -/
theorem required_root_iff (setup : StructuralSetup c A) (root : c.RootPlace π) :
    RequiredInput (Success c π) k ↔
      ∀ w es (e : Entry), StructuralSetup w A → w.prog = c.prog → w.δ = c.δ →
        w.ann = c.ann → Evaluation w es → e ∈ es → e.place = π →
        (∃ v, e.outcome = .val v) → w.req k ≠ none := by
  constructor
  · rintro needs w es e valid program prec ann run found rfl value
    exact needs w ((run.success_at valid program prec ann found).mpr value)
  · intro needs w success
    have ⟨input,program,prec,ann,_⟩ := success
    have valid : StructuralSetup w A :=
      ⟨program.symm ▸ setup.shaped,program.symm ▸ setup.scope,program.symm ▸ setup.ranked,
        program.symm ▸ setup.typed,ann.trans setup.ann,input⟩
    have present : w.RootPlace π := by
      simpa only [Ctx.RootPlace,Ctx.rootInstance,program] using root
    obtain ⟨es,run⟩ := valid.evaluate
    obtain ⟨e,found,place⟩ := run.2.1 π present
    apply needs w es e valid program prec ann run found place
    apply (run.success_at valid program prec ann found).mp
    rwa [place]

theorem success_iff (hs : Setup c A L) :
    SuccessfulInput c A L π w ↔ Success c π w ∧ w.Intake L.rows := by
  constructor
  · intro h
    have intake := h.intake
    obtain ⟨hw,hp,hd,ha,es,ht,rest⟩ := h
    exact ⟨⟨intake,hp,hd,ha,es,(totalLaw_iff.mp ht).1,rest⟩,hw.intake⟩
  · rintro ⟨⟨finite,hp,hd,ha,es,ht,rest⟩,intake⟩
    have hw : Setup w A L := ⟨hp.symm ▸ hs.planned,ha.trans hs.ann,intake⟩
    have law : TotalLaw w es.length es := totalLaw_iff.mpr ⟨ht,le_rfl⟩
    exact ⟨hw,hp,hd,ha,es,totalLaw_iff.mpr
      ⟨ht,answerWithinBound w A L hw es ht.1 law.placedIn⟩,rest⟩

/-- For an established requirement, every counterexample must exceed the
request allowance. Changing only the evaluation or graph budget cannot lose it. -/
theorem Success.outside (h : Success c π w) (hs : Setup c A L)
    (mandatory : Must c A L π k) (omits : w.req k = none) : ¬ w.Intake L.rows := by
  intro intake
  exact mandatory.required w ((success_iff hs).mpr ⟨h,intake⟩) omits

theorem Success.absent_row (h : Success c π w) {q : Key} {l j : Nat}
    (absent : ∀ n, w.req (q ++ [.label l]) = some (.rows n) → j > n) (rest : Key) :
    ¬ RequiredInput (Success c π) (q ++ [.label l, .position j] ++ rest) := by
  intro needed
  obtain ⟨n,hn,_,hj⟩ := h.1.made _ (needed w h) q l j rest rfl
  exact Nat.not_lt_of_ge hj (absent n hn)

theorem Success.overweight (h : Success c π w) (hs : Setup c A L)
    (mandatory : Must c A L π k) (omits : w.req k = none) :
    L.rows < h.1.finite.toFinset.sum (fun key => ((w.req key).map ReqVal.weight).getD 0) := by
  apply lt_of_not_ge
  intro fits
  exact h.outside hs mandatory omits ⟨h.1.legal,fun a q l j rest ha => h.1.made a ha q l j rest,
    h.1.finite.toFinset,fun a ha => h.1.finite.mem_toFinset.mpr ha,fits⟩

end Execution

end Lemma.Ir
