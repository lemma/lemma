module
public import Proofs.Steps.StepKeyed
public import Proofs.FinalIsFinal
public import Proofs.PassedList

/-! Package K2: the cells that the end of the rule of `unique` and `index` makes are within the bound
of `StepAt` (`KeyedCount`): the subject, one source for each distinct key part that is a range
containing no value (at most the places that the rule reads) and one for each distinct key that
conflicts with the key of another row (at most one more than the places that the rule reads: a key
of no parts, and the first key place of an instance for any other key). -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Proofs Classical

theorem gets_mem_out {M : Memo} {ps : List Place} {oks : List Outcome} (h : Gets M ps oks) :
    ∀ o ∈ oks, ∃ p ∈ ps, M p = some o := by
  induction h with
  | nil => intro o ho; simp at ho
  | @cons p ps o0 os hm hr ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨p, by simp, hm⟩
    · obtain ⟨q, hq, hmq⟩ := ih o ho
      exact ⟨q, by simp [hq], hmq⟩

theorem gets_mem_place {M : Memo} {ps : List Place} {oks : List Outcome} (h : Gets M ps oks) :
    ∀ p ∈ ps, ∃ o ∈ oks, M p = some o := by
  induction h with
  | nil => intro p hp; simp at hp
  | @cons p0 ps o0 os hm hr ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨o0, by simp, hm⟩
    · obtain ⟨o, ho, hmo⟩ := ih p hp
      exact ⟨o, by simp [ho], hmo⟩

theorem keys_vals_mem {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    ∀ o ∈ os, (∃ r ∈ rs, M r = some o) ∨ ∃ j, o = .val (.inst j) := by
  induction h with
  | nil => intro o ho; simp at ho
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro o ho
    simp only [List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | ho | ho
    · exact Or.inr ⟨j, rfl⟩
    · obtain ⟨p, hp', hmp⟩ := gets_mem_out hk o ho
      exact Or.inl ⟨p, by simp [hp'], hmp⟩
    · rcases ih o ho with ⟨r, hr', hmr⟩ | hj
      · exact Or.inl ⟨r, by simp [hr'], hmr⟩
      · exact Or.inr hj
  | @none t rest o0 rt rr os hf hn hr ih =>
    intro o ho
    simp only [List.mem_cons] at ho
    rcases ho with rfl | ho
    · cases hf with
      | ready => exact absurd rfl (hn _)
      | pending hm => exact Or.inl ⟨_, by simp, hm⟩
    · rcases ih o ho with ⟨r, hr', hmr⟩ | hj
      · exact Or.inl ⟨r, by simp [hr'], hmr⟩
      · exact Or.inr hj

theorem keys_reads_val {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) (hv : ∀ o ∈ os, o.IsVal = true) :
    ∀ r ∈ rs, ∃ v, M r = some (.val v) := by
  induction h with
  | nil => intro r hr; simp at hr
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro r hr'
    simp only [List.mem_append] at hr'
    rcases hr' with (hr' | hr') | hr'
    · cases hf with
      | ready => simp at hr'
      | pending hm =>
        simp only [List.mem_singleton] at hr'
        subst hr'
        exact ⟨_, hm⟩
    · obtain ⟨o, ho, hmo⟩ := gets_mem_place hk r hr'
      have := hv o (by simp [ho])
      cases o with
      | val v => exact ⟨v, hmo⟩
      | violation ss hs => simp [Outcome.IsVal] at this
    · exact ih (fun o ho => hv o (by simp [ho])) r hr'
  | @none t rest o0 rt rr os hf hn hr ih =>
    intro r hr'
    simp only [List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · have := hv o0 (by simp)
      cases o0 with
      | val v => exact absurd rfl (hn v)
      | violation ss hs => simp [Outcome.IsVal] at this
    · exact ih (fun o ho => hv o (by simp [ho])) r hr'

theorem kdpr_parts (P : Program) :
    ∀ (n : Nat) (xs : List Value) (rl : List (Instance × List Value)), xs.length ≤ n →
      Lemma.Proofs.KdPR P xs = some rl → ∀ r ∈ rl, ∀ p ∈ r.2, p ∈ xs := by
  intro n
  induction n with
  | zero =>
    intro xs rl hn h
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [kd_pr_nil] at h
    cases h
    intro r hr; simp at hr
  | succ n ih =>
    intro xs rl hn h
    cases xs with
    | nil =>
      rw [kd_pr_nil] at h
      cases h
      intro r hr; simp at hr
    | cons x vs =>
      by_cases hx : ∃ j, x = .inst j
      · obtain ⟨j, rfl⟩ := hx
        rw [kd_pr_inst] at h
        cases hk : P.keyLen j.definition with
        | none => rw [hk] at h; simp at h
        | some k =>
          rw [hk] at h
          simp only [Option.bind_some] at h
          by_cases hlt : vs.length < k
          · simp [hlt] at h
          · simp only [hlt, ↓reduceIte] at h
            cases hrest : Lemma.Proofs.KdPR P (vs.drop k) with
            | none => rw [hrest] at h; simp at h
            | some rest =>
              rw [hrest] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              have := ih (vs.drop k) rest (by
                simp only [List.length_drop, List.length_cons] at hn ⊢; omega) hrest
              intro r hr p hp
              rcases List.mem_cons.mp hr with rfl | hr
              · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hp)
              · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (this r hr p hp))
      · rw [kd_pr_not_inst P x vs (fun j h => hx ⟨j, h⟩)] at h
        cases h

theorem distinct_conflictKeys_nil (rl : List (Instance × List Value)) (h : Distinct rl) :
    conflictKeys rl = [] := (kd_distinct_iff rl).mp h

theorem gets_unique {M : Memo} {ps : List Place} {os os' : List Outcome} (h : Gets M ps os)
    (h' : Gets M ps os') : os = os' := by
  induction h generalizing os' with
  | nil => cases h'; rfl
  | cons hm hr ih =>
    cases h' with
    | cons hm' hr' =>
      obtain rfl := Option.some.inj (hm.symm.trans hm')
      rw [ih hr']

/-- The places of the key of an instance are in frames of that instance. -/
theorem keyPlaces_inst {P : Program} {j : Instance} {ps : List Place}
    (h : keyPlaces P j = some ps) : ∀ p ∈ ps, p.frame.instance = j := by
  unfold keyPlaces at h
  obtain ⟨D, -, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear hm h
  generalize D.key = ks at hf
  intro p hp
  induction hf with
  | nil => simp at hp
  | cons hr _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.mp hr
      rfl
    · exact ih hp

/-- The rows that `keyedOut` makes of what `Keys` reads: the key of each is what the places of the
key of its instance hold, and the rule reads those places. -/
theorem keys_rows_reads {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    ∀ (vs : List Value) (fuel : Nat) (rows : List (Instance × List Value)),
      os.mapM Outcome.value? = some vs → vs.length ≤ fuel → c.prog.parseRows fuel vs = some rows →
      ∀ r ∈ rows, ∃ ps, keyPlaces c.prog r.1 = some ps ∧ (∀ p ∈ ps, p ∈ rs) ∧
        Gets M ps (r.2.map Outcome.val) := by
  induction h with
  | nil =>
    intro vs fuel rows hm hl hp
    simp at hm
    subst hm
    cases fuel <;> simp [Program.parseRows] at hp <;> subst hp <;> simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro vs fuel rows hm hl hpr
    obtain ⟨y, r', hy, hr', rfl⟩ := ListKeysProof.mapM_cons_some hm
    simp only [Outcome.value?, Option.some.injEq] at hy
    subst hy
    obtain ⟨ra, rb, h1, h2, rfl⟩ := ListKeysProof.mapM_append_some hr'
    have hra : oks = ra.map Outcome.val := ListKeysProof.mapM_value_eq h1
    have hlen : c.prog.keyLen j.definition = some ra.length := by
      rw [ListKeysProof.keyPlaces_length hp, ← ListKeysProof.gets_length hk, hra]
      simp
    cases fuel with
    | zero => simp at hl
    | succ f =>
      simp only [Program.parseRows] at hpr
      rw [hlen] at hpr
      simp only [Option.bind_some, List.length_append, Nat.not_lt.mpr (Nat.le_add_right _ _),
        ↓reduceIte, List.take_left', List.drop_left'] at hpr
      obtain ⟨rest', hrest, rfl⟩ := Option.map_eq_some_iff.mp hpr
      have hl' : rb.length ≤ f := by simp at hl; omega
      intro r hr0
      rcases List.mem_cons.mp hr0 with rfl | hr0
      · exact ⟨ps, hp, fun p hp' => by simp [hp'], by rw [hra] at hk; simpa using hk⟩
      · obtain ⟨ps', h1', h2', h3'⟩ := ih rb f rest' h2 hl' hrest r hr0
        exact ⟨ps', h1', fun p hp' => by simp [h2' p hp'], h3'⟩
  | @none t rest o rt rr os hf hn hr ih =>
    intro vs fuel rows hm
    obtain ⟨y, r', hy, -, -⟩ := ListKeysProof.mapM_cons_some hm
    cases o with
    | val v => exact absurd rfl (hn v)
    | violation _ _ => simp [Outcome.value?] at hy

theorem length_filter_split {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    l.length = (l.filter fun a => p a).length + (l.filter fun a => ¬ p a).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a <;> simp [h, decide_not] at ih ⊢ <;> omega

theorem sources_dedup_nil : Sources.dedup [] = [] := rfl

/-- The cells that the end of the rule makes, when the values are rows. -/
theorem keyed_count_rows {c : Ctx} {M : Memo} {Φ : Frame} {le : Expr} {index : Bool}
    {ts : List Thunk} {rs0 : List Place} {os0 : List Outcome} {o : Outcome}
    {xs : List Value} {rl : List (Instance × List Value)} (hk : Keys c M ts rs0 os0)
    (hxs : os0.mapM Outcome.value? = some xs) (hp : c.prog.parseRows xs.length xs = some rl)
    (ho : KdRows c Φ index rl = some o) :
    1 + (⟨Φ, le⟩ :: rs0).dedup.length + Kd2Growth c Φ index rl ≤
      16 + 4 * max (⟨Φ, le⟩ :: rs0).dedup.length o.listLen := by
  by_cases hcond : emptyParts rl ≠ [] ∨ (index = true ∧ ¬ Distinct rl)
  swap
  · -- no requirement is raised
    have hE0 : emptyParts rl = [] := by
      by_contra h; exact hcond (Or.inl h)
    have hreqs : KdReqs index rl = [] := by
      unfold KdReqs
      rw [hE0]
      cases index
      · simp
      · have hD : Distinct rl := by
          by_contra h; exact hcond (Or.inr ⟨rfl, h⟩)
        simp [distinct_conflictKeys_nil rl hD]
    have : Kd2Srcs c Φ index rl = 0 := by
      unfold Kd2Srcs; rw [hreqs]; simp [Sources.dedup]
    have := le_max_left (⟨Φ, le⟩ :: rs0).dedup.length o.listLen
    unfold Kd2Growth; omega
  · rw [kd_rows_raise c Φ index rl hcond] at ho
    unfold Ctx.raiseAll at ho
    obtain ⟨hosrc, -⟩ := violationOf_sources ho
    have hS : Kd2Srcs c Φ index rl = o.sources.length := by
      unfold Kd2Srcs; rw [hosrc]
    set rs : List Place := ⟨Φ, le⟩ :: rs0 with hrs
    -- the requirements of the sources
    have hmemreq : ∀ s ∈ o.sources, ∃ r ∈ KdReqs index rl, s = ⟨c.subject Φ, r⟩ := by
      intro s hs
      rw [hosrc, Sources.mem_dedup] at hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      exact ⟨r, hr, rfl⟩
    have hosnd : o.sources.Nodup := by rw [hosrc]; exact Sources.nodup_dedup _
    -- the sources that are no conflicting keys are key parts that are ranges containing no value
    have hkpart : ∀ s ∈ o.sources,
        ¬ (match s.requirement with | .keysDistinct _ => true | _ => false) = true →
        ∃ v, s = ⟨c.subject Φ, .keyContainsValue v⟩ ∧ ∃ r ∈ rs, M r = some (.val v) := by
      intro s hs hnk
      obtain ⟨r0, hr0, rfl⟩ := hmemreq s hs
      unfold KdReqs at hr0
      rcases List.mem_append.mp hr0 with h1 | h1
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
        refine ⟨v, rfl, ?_⟩
        unfold emptyParts at hv
        obtain ⟨hvf, hvE⟩ := List.mem_filter.mp hv
        obtain ⟨row, hrow, hvr⟩ := List.mem_flatMap.mp hvf
        have hmemxs : v ∈ xs := kdpr_parts c.prog xs.length xs rl le_rfl hp row hrow v hvr
        have hmeo : Outcome.val v ∈ os0 := by
          rw [ListKeysProof.mapM_value_eq hxs]; exact List.mem_map.mpr ⟨v, hmemxs, rfl⟩
        rcases keys_vals_mem hk _ hmeo with ⟨r, hr, hmr⟩ | ⟨j, hj⟩
        · exact ⟨r, List.mem_cons_of_mem _ hr, hmr⟩
        · have hj' : v = .inst j := Outcome.val.inj hj
          subst hj'
          exact absurd (of_decide_eq_true hvE) (by simp [EmptyPart])
      · by_cases hi : index = true
        · simp only [hi, ↓reduceIte, List.mem_map] at h1
          obtain ⟨k, -, rfl⟩ := h1
          exact absurd rfl hnk
        · have hi' : index = false := by simpa using hi
          subst hi'
          simp at h1
    have hkcv : (o.sources.filter fun s =>
        ¬ (match s.requirement with | .keysDistinct _ => true | _ => false) = true).length ≤
        rs.dedup.length := by
      set K := o.sources.filter fun s =>
        ¬ (match s.requirement with | .keysDistinct _ => true | _ => false) = true with hK
      have hnd : K.Nodup := hosnd.filter _
      let φ : Source → Option Value := fun s =>
        match s.requirement with | .keyContainsValue v => some v | _ => none
      let g : Place → Option Value := fun p => (M p).bind Outcome.value?
      have hsub : K.toFinset.image φ ⊆ rs.toFinset.image g := by
        intro w hw
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
        have hsK := List.mem_toFinset.mp hs
        obtain ⟨hso, hnk⟩ := List.mem_filter.mp hsK
        obtain ⟨v, rfl, r, hr, hmr⟩ := hkpart s hso (by simpa using hnk)
        refine Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, ?_⟩
        simp [g, φ, hmr, Outcome.value?]
      have hinj : Set.InjOn φ (K.toFinset : Set Source) := by
        intro s hs s' hs' hss
        have h1 := List.mem_toFinset.mp hs
        have h2 := List.mem_toFinset.mp hs'
        obtain ⟨hso, hnk⟩ := List.mem_filter.mp h1
        obtain ⟨hso', hnk'⟩ := List.mem_filter.mp h2
        obtain ⟨v, rfl, -⟩ := hkpart s hso (by simpa using hnk)
        obtain ⟨v', rfl, -⟩ := hkpart s' hso' (by simpa using hnk')
        simp only [φ, Option.some.injEq] at hss
        rw [hss]
      calc K.length = K.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ = (K.toFinset.image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (rs.toFinset.image g).card := Finset.card_le_card hsub
        _ ≤ rs.toFinset.card := Finset.card_image_le
        _ = rs.dedup.length := List.card_toFinset rs
    -- the sources that are conflicting keys hold the keys of rows
    have hrow : ∀ s ∈ o.sources,
        (match s.requirement with | .keysDistinct _ => true | _ => false) = true →
        ∃ k, s = ⟨c.subject Φ, .keysDistinct k⟩ ∧ ∃ j ps, keyPlaces c.prog j = some ps ∧
          (∀ p ∈ ps, p ∈ rs) ∧ Gets M ps (k.map Outcome.val) := by
      intro s hso hk'
      obtain ⟨r0, hr0, rfl⟩ := hmemreq s hso
      unfold KdReqs at hr0
      rcases List.mem_append.mp hr0 with h1 | h1
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h1
        simp at hk'
      · by_cases hi : index = true
        · simp only [hi, ↓reduceIte, List.mem_map] at h1
          obtain ⟨k, hkc, rfl⟩ := h1
          obtain ⟨i, r1, hri, rfl, -⟩ := mem_conflictKeys hkc
          obtain ⟨ps, hps, hpr, hg⟩ := keys_rows_reads hk xs xs.length rl hxs le_rfl hp r1
            (List.mem_of_getElem? hri)
          exact ⟨r1.2, rfl, r1.1, ps, hps, fun p hp' => List.mem_cons_of_mem _ (hpr p hp'), hg⟩
        · have hi' : index = false := by simpa using hi
          subst hi'
          simp at h1
    -- a key of some part holds the value of the first place of the key of its instance
    let Rel : Source → Place → Prop := fun s p => ∃ k j ps, s.requirement = .keysDistinct k ∧
      keyPlaces c.prog j = some ps ∧ ps.head? = some p ∧ Gets M ps (k.map Outcome.val)
    have hex : ∀ (k : List Value) j ps, keyPlaces c.prog j = some ps → (∀ p ∈ ps, p ∈ rs) →
        Gets M ps (k.map Outcome.val) → k ≠ [] →
        ∃ p, p ∈ rs ∧ Rel ⟨c.subject Φ, .keysDistinct k⟩ p := by
      intro k j ps hps hpr hg hne
      cases ps with
      | nil =>
        have hl := ListKeysProof.gets_length hg
        simp only [List.length_map, List.length_nil] at hl
        exact absurd (List.eq_nil_of_length_eq_zero hl) hne
      | cons p ps => exact ⟨p, hpr p (by simp), k, j, p :: ps, rfl, hps, rfl, hg⟩
    have huniq : ∀ k k' p, Rel ⟨c.subject Φ, .keysDistinct k⟩ p →
        Rel ⟨c.subject Φ, .keysDistinct k'⟩ p → k = k' := by
      rintro k k' p ⟨k1, j1, ps1, he1, hps1, hh1, hg1⟩ ⟨k2, j2, ps2, he2, hps2, hh2, hg2⟩
      simp only [Requirement.keysDistinct.injEq] at he1 he2
      subst he1 he2
      have hj : j1 = j2 := by
        rw [← keyPlaces_inst hps1 p (List.mem_of_mem_head? hh1),
          keyPlaces_inst hps2 p (List.mem_of_mem_head? hh2)]
      subst hj
      rw [hps1] at hps2
      obtain rfl := Option.some.inj hps2
      exact (List.map_injective_iff.mpr (fun a b h => Outcome.val.inj h)) (gets_unique hg1 hg2)
    have hkd : (o.sources.filter fun s =>
        (match s.requirement with | .keysDistinct _ => true | _ => false) = true).length ≤
        rs.dedup.length + 1 := by
      set K := o.sources.filter fun s =>
        (match s.requirement with | .keysDistinct _ => true | _ => false) = true with hK
      have hnd : K.Nodup := hosnd.filter _
      have hrowK : ∀ s ∈ K, ∃ k, s = ⟨c.subject Φ, .keysDistinct k⟩ ∧ ∃ j ps,
          keyPlaces c.prog j = some ps ∧ (∀ p ∈ ps, p ∈ rs) ∧ Gets M ps (k.map Outcome.val) := by
        intro s hs
        obtain ⟨hso, hk'⟩ := List.mem_filter.mp hs
        exact hrow s hso (by simpa using hk')
      let f : Source → Option Place := fun s =>
        if h : ∃ p, p ∈ rs ∧ Rel s p then some (Classical.choose h) else none
      have hmap : K.toFinset.image f ⊆ insert none (rs.toFinset.image some) := by
        intro w hw
        obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hw
        simp only [f]
        split
        · rename_i h
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨_, List.mem_toFinset.mpr (Classical.choose_spec h).1, rfl⟩)
        · exact Finset.mem_insert_self _ _
      have hinj : Set.InjOn f (K.toFinset : Set Source) := by
        intro s hs s' hs' hss
        obtain ⟨k, rfl, j, ps, hps, hpr, hg⟩ := hrowK s (List.mem_toFinset.mp hs)
        obtain ⟨k', rfl, j', ps', hps', hpr', hg'⟩ := hrowK s' (List.mem_toFinset.mp hs')
        simp only [f] at hss
        split at hss <;> split at hss
        · rename_i h1 h2
          have he : Classical.choose h1 = Classical.choose h2 := Option.some.inj hss
          have r1 := (Classical.choose_spec h1).2
          have r2 := (Classical.choose_spec h2).2
          rw [he] at r1
          rw [huniq k k' _ r1 r2]
        · simp at hss
        · simp at hss
        · rename_i h1 h2
          have hk0 : k = [] := by
            by_contra hne
            exact h1 (hex k j ps hps hpr hg hne)
          have hk0' : k' = [] := by
            by_contra hne
            exact h2 (hex k' j' ps' hps' hpr' hg' hne)
          rw [hk0, hk0']
      calc K.length = K.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ = (K.toFinset.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (insert none (rs.toFinset.image some)).card := Finset.card_le_card hmap
        _ ≤ (rs.toFinset.image some).card + 1 := Finset.card_insert_le _ _
        _ ≤ rs.toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = rs.dedup.length + 1 := by rw [List.card_toFinset rs]
    have hsplit := length_filter_split o.sources fun s =>
      (match s.requirement with | .keysDistinct _ => true | _ => false) = true
    unfold Kd2Growth
    rw [hS]
    have := le_max_left rs.dedup.length o.listLen
    omega

theorem keyedCount_proof : KeyedCount := by
  intro c M Φ le index rs os o h
  unfold ruleScan at h
  cases hm : M ⟨Φ, le⟩ with
  | none => rw [hm] at h; cases h
  | some om =>
    rw [hm] at h
    cases om with
    | violation ss hs =>
      simp only [RScan.done.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold DoneGrowth
      have : ([Outcome.violation ss hs]).mapM Outcome.value? = none := by
        simp [List.mapM_cons, Outcome.value?]
      rw [this]
      have h1 : ([(⟨Φ, le⟩ : Place)]).dedup.length = 1 := by simp
      have := le_max_left ([(⟨Φ, le⟩ : Place)]).dedup.length (Outcome.violation ss hs).listLen
      dsimp only
      omega
    | val x =>
      simp only at h
      cases hts : x.asList? with
      | none => rw [hts] at h; cases h
      | some ts =>
        rw [hts] at h
        simp only at h
        cases hl : listScan c M ts with
        | need q => rw [hl] at h; cases h
        | stuck => rw [hl] at h; cases h
        | done rs0 os0 =>
          rw [hl] at h
          simp only [finish] at h
          cases hs : strict ([] ++ os0) (keyedOut c Φ index) with
          | none => rw [hs] at h; cases h
          | some o' =>
            rw [hs] at h
            simp only [RScan.done.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [List.nil_append, List.singleton_append] at hs ⊢
            have hk := (listScan_done_iff c M ts rs0 os0).mp hl
            unfold DoneGrowth
            cases hmv : os0.mapM Outcome.value? with
            | none =>
              have := le_max_left (⟨Φ, le⟩ :: rs0).dedup.length o'.listLen
              dsimp only
              omega
            | some xs =>
              simp only
              have hval : strict os0 (keyedOut c Φ index) = keyedOut c Φ index xs :=
                kk_strict_values hmv _
              rw [hval] at hs
              unfold Kd2OutGrowth
              cases hp : c.prog.parseRows xs.length xs with
              | none =>
                rw [kd_keyedOut_eq, hp] at hs
                simp at hs
              | some rl =>
                simp only
                rw [kd_keyedOut_eq, hp] at hs
                simp only [Option.bind_some] at hs
                exact keyed_count_rows (le := le) hk hmv hp hs

end Lemma.Link.Lists
