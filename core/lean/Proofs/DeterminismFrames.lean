import Proofs.StabilityFrames

/-! The frames of two answers for one request (`CORE.md` 12, theorem 3): frames that are the same
hold the same. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Determinism

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Proofs

/-- What two frames that are the same have the same, for one request. -/
structure Held (p : Program) (F F' : List Frame) (f f' : Frame) : Prop where
  implicits : List.Forall₂ (SameBinding F F') f.implicits.val f'.implicits.val
  part : f.part = f'.part
  /-- But the frame of the root binding terms has no instance. -/
  instance' : ∀ scope d, scopeAt p f = some scope → definitionOf scope = some d →
    Same F F' f.instance.val f'.instance.val

section

variable {p : Program} {request : Request} {A A' : Answer}

/-- What the instances of frames that are the same receive. -/
theorem originates_agree {F F' : List Frame} {d d' : Usize} {origin origin' : Origin}
    {outer outer' : List Binding} {part part' : Option Usize}
    (h : Originates p request F d origin outer part)
    (h' : Originates p request F' d' origin' outer' part') (ho : SameOrigin F F' origin origin')
    (callers : ∀ pl pl' c c', originPlace origin = some pl → originPlace origin' = some pl' →
      F[pl.frame.val]? = some c → F'[pl'.frame.val]? = some c' → Held p F F' c c') :
    List.Forall₂ (SameBinding F F') outer outer' ∧ part = part' := by
  cases h with
  | root =>
    cases ho
    cases h'
    exact ⟨same_root_bindings p, rfl⟩
  | application hn ha hc =>
    cases ho with
    | application ht hs =>
      cases h' with
      | application hn' ha' hc' =>
        rw [ht, hn'] at hn
        obtain rfl := Option.some.inj hn
        rw [ha] at ha'
        obtain rfl := Term.Apply.inj ha'
        have hcc := callers _ _ _ _ rfl rfl hc hc'
        exact ⟨same_bind hs hcc.implicits, by rw [hcc.part]⟩
  | row hn ha hc hcn hr =>
    cases ho with
    | row ht hs =>
      cases h' with
      | row hn' ha' hc' hcn' hr' =>
        rw [ht, hn'] at hn
        obtain rfl := Option.some.inj hn
        rw [ha] at ha'
        obtain rfl := Term.Given.inj ha'
        have hcc := callers _ _ _ _ rfl rfl hc hc'
        have hpart := hcc.part
        rw [hcn, hcn'] at hpart
        obtain rfl := Option.some.inj hpart
        rw [hr'] at hr
        exact ⟨hcc.implicits, hr.symm⟩

/-- Frames that are the same hold the same: their instance, their implicit parameters, and their
part. -/
theorem same_held (hp : Premises p) (h : Good p request A)
    (h' : Good p request A')
    {i i' : Nat} (hi : Same A.frames.val A'.frames.val i i') {f f' : Frame}
    (hf : A.frames.val[i]? = some f) (hf' : A'.frames.val[i']? = some f') :
    Held p A.frames.val A'.frames.val f f' := by
  induction i using Nat.strong_induction_on generalizing i' f f' with
  | _ i ih =>
    obtain ⟨hs, ho, -⟩ := hi.elim hf hf'
    obtain ⟨scope, hat⟩ := h.tree.hasScope hf
    have hat' : scopeAt p f' = some scope := by rw [scopeAt, ← hs]; exact hat
    have callers : ∀ pl pl' c c', originPlace f.origin = some pl → originPlace f'.origin = some pl' →
        A.frames.val[pl.frame.val]? = some c → A'.frames.val[pl'.frame.val]? = some c' →
        Held p A.frames.val A'.frames.val c c' := by
      intro pl pl' c c' hm hm' hc hc'
      refine ih _ (origin_before h.tree hf hm) (i' := pl'.frame.val) ?_ hc hc'
      generalize f.origin = o at ho hm
      generalize f'.origin = o' at ho hm'
      cases ho <;> simp only [originPlace, Option.some.injEq, reduceCtorEq] at hm hm' <;>
        (subst hm hm'; assumption)
    have instance' : ∀ d, (scopeAt p f = some (.Definition d) ∨
        scopeAt p f = some (.Provider d)) →
        Held p A.frames.val A'.frames.val f f' := by
      intro d hd
      have hd' : scopeAt p f' = some (.Definition d) ∨ scopeAt p f' = some (.Provider d) := by
        rw [hat'] at *
        rw [hat] at hd
        exact hd
      obtain ⟨w, outer, hw, hor, hwi⟩ := h.instance_held hp hf hd
      obtain ⟨w', outer', hw', hor', hwi'⟩ := h'.instance_held hp hf' hd'
      obtain ⟨hout, hpart⟩ := originates_agree hor hor' ho callers
      obtain ⟨hsw, hsk⟩ := same_instance hw hw' ho
      obtain ⟨D, k, a, b, hD, hk, ha, hb, sa, sb, ia, ib, -, -, -, -, ma, mb, -⟩ := hw
      obtain ⟨D', k', a', b', hD', hk', ha', hb', sa', sb', ia', ib', -, -, -, -, ma', mb', -⟩ :=
        hw'
      obtain rfl := Option.some.inj (hD'.symm.trans hD)
      obtain ⟨hE1, hE2⟩ := scopes_of hp hD
      have hsk := hsk k k' hk hk'
      have hne : D'.scope ≠ D'.provider_scope := by
        intro he
        rw [he, hE2] at hE1
        simp at hE1
      rcases hwi with hwi | hwi
      · rw [hwi] at hb
        obtain rfl := Option.some.inj (hb.symm.trans hf)
        have hwi' : w'.val = i' := by
          rcases hwi' with hwi' | hwi'
          · exact hwi'
          · have : k'.val = i' := by omega
            rw [this] at ha'
            obtain rfl := Option.some.inj (ha'.symm.trans hf')
            exact (hne (sb.symm.trans (hs.trans sa'))).elim
        rw [hwi'] at hb'
        obtain rfl := Option.some.inj (hb'.symm.trans hf')
        exact ⟨by rw [mb, mb']; exact same_bind hsk hout, hpart,
          fun _ _ _ _ => by rw [ib, ib']; exact hsw⟩
      · have hki : k.val = i := by omega
        rw [hki] at ha
        obtain rfl := Option.some.inj (ha.symm.trans hf)
        have hwi' : k'.val = i' := by
          rcases hwi' with hwi' | hwi'
          · rw [hwi'] at hb'
            obtain rfl := Option.some.inj (hb'.symm.trans hf')
            exact (hne (sb'.symm.trans (hs.symm.trans sa))).elim
          · omega
        rw [hwi'] at ha'
        obtain rfl := Option.some.inj (ha'.symm.trans hf')
        exact ⟨by rw [ma, ma']; exact hout, hpart, fun _ _ _ _ => by rw [ia, ia']; exact hsw⟩
    cases scope with
    | Root =>
      obtain rfl := h.root_held hp hf hat
      obtain rfl := h'.root_held hp hf' hat'
      obtain ⟨g, hg, -, mg, pg, -⟩ := h.isAnswer.root.root
      obtain ⟨g', hg', -, mg', pg', -⟩ := h'.isAnswer.root.root
      obtain rfl := Option.some.inj (hg.symm.trans hf)
      obtain rfl := Option.some.inj (hg'.symm.trans hf')
      refine ⟨by rw [mg, mg']; exact same_root_bindings p, ?_, fun scope d hsc hd => ?_⟩
      · rw [pg, pg']
      · rw [hat] at hsc
        obtain rfl := Option.some.inj hsc
        simp [definitionOf] at hd
    | Definition d => exact instance' d (.inl hat)
    | Provider d => exact instance' d (.inr hat)
    | Predicate d x =>
      obtain ⟨pl, c, -, -, hor, hc, -⟩ := h.tree.atPredicate hf hat
      obtain ⟨pl', c', -, -, hor', hc', -⟩ := h'.tree.atPredicate hf' hat'
      obtain ⟨c₂, hc₂, hin, him, hpa⟩ := h.predicate_held hp hf hor
      obtain ⟨c₂', hc₂', hin', him', hpa'⟩ := h'.predicate_held hp hf' hor'
      have hcc := callers pl pl' c₂ c₂' (by rw [hor]; rfl) (by rw [hor']; rfl) hc₂ hc₂'
      rw [hor, hor'] at ho
      refine ⟨by rw [him, him']; exact hcc.implicits, by rw [hpa, hpa']; exact hcc.part,
        fun _ _ _ _ => ?_⟩
      rw [hin, hin']
      cases ho with
      | predicate _ hs => exact hs
    | Body e d =>
      obtain ⟨pl, j, c, node, each, -, hor, hple, hc, -, hn, hnt, hcs, -⟩ := h.tree.atBody hf hat
      obtain ⟨pl', j', c', -, -, -, hor', -⟩ := h'.tree.atBody hf' hat'
      obtain ⟨c₂, hc₂, hin, him, hpa⟩ := h.element_held hp hf hor
      obtain ⟨c₂', hc₂', hin', him', hpa'⟩ := h'.element_held hp hf' hor'
      obtain rfl := Option.some.inj (hc₂.symm.trans hc)
      have hcc := callers pl pl' c₂ c₂' (by rw [hor]; rfl) (by rw [hor']; rfl) hc₂ hc₂'
      refine ⟨by rw [him, him']; exact hcc.implicits, by rw [hpa, hpa']; exact hcc.part,
        fun _ _ _ _ => ?_⟩
      rw [hin, hin']
      obtain ⟨outer, hos, -, hm⟩ := term_scoped hp hn
      rw [hnt] at hm
      obtain ⟨⟨d', hd', -⟩, -⟩ := hm
      exact hcc.instance' outer d' (by rw [scopeAt, hcs]; exact hos) hd'

end

end Lemma.Determinism
