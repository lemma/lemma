import Proofs.ValidAnnotate

/-! Facts of spots, of forms that are written, and of rules, for the interface of nodes. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidNodes

open Specification Arranging ir.program Valid

/-! ## Lists -/

theorem forall_at {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {i : Nat} {a : α} {b : β} (ha : xs[i]? = some a)
    (hb : ys[i]? = some b) : R a b := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact hg i hi hi'

theorem forall_of {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hl : xs.length = ys.length)
    (h : ∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → R a b) : List.Forall₂ R xs ys :=
  List.forall₂_iff_get.mpr ⟨hl, fun i hi hi' =>
    h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')⟩

theorem some_at {α β : Type} {xs : List α} {ys : List β} (hl : xs.length = ys.length) {i : Nat} {a : α}
    (ha : xs[i]? = some a) : ∃ b, ys[i]? = some b := by
  obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp ha
  exact ⟨_, List.getElem?_eq_getElem (hl ▸ hi)⟩

theorem last_at {α : Type} {xs : List α} {a : α} (h : xs.getLast? = some a) :
    xs[xs.length - 1]? = some a := by
  rwa [← List.getLast?_eq_getElem?]

theorem usize_of {α : Type} (v : alloc.vec.Vec α) {i : Nat} (h : i < v.val.length) :
    ∃ u : Usize, u.val = i := by
  have := v.property
  exact ⟨⟨i, by scalar_tac⟩, rfl⟩

/-! ## Spots -/

theorem spot_definition {t : ir.tree.Program} {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {f : Nat} (hf : s.definition = some f) :
    ∃ z, t.definitions.val[f]? = some z := by
  cases s <;> simp only [Spot.definition, Option.some.injEq, reduceCtorEq] at hf <;>
    (subst hf; simp only [Spot.terms, Spot.parameterAt, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hs)
  case body => obtain ⟨z, hz, -⟩ := hs; exact ⟨z, hz⟩
  case default => obtain ⟨q, ⟨z, hz, -⟩, -⟩ := hs; exact ⟨z, hz⟩
  case owner => obtain ⟨q, ⟨z, hz, -⟩, -⟩ := hs; exact ⟨z, hz⟩
  case predicate => obtain ⟨q, ⟨z, hz, -⟩, -⟩ := hs; exact ⟨z, hz⟩
  case result => obtain ⟨z, hz, -⟩ := hs; exact ⟨z, hz⟩
  case provider => obtain ⟨z, hz, -⟩ := hs; exact ⟨z, hz⟩
  case scale => obtain ⟨z, hz, -⟩ := hs; exact ⟨z, hz⟩
  case literal => obtain ⟨z, hz, -⟩ := hs; exact ⟨z, hz⟩

theorem site_of {t : ir.tree.Program} {s : Spot} {f : Nat} {z : ir.tree.Definition}
    (hf : s.definition = some f) (hz : t.definitions.val[f]? = some z) :
    s.site t = siteOf t.definitions.val f z := by
  unfold Spot.site
  simp only [hf, hz]

theorem site_root {t : ir.tree.Program} {s : Spot} (hf : s.definition = none) :
    s.site t = ⟨t.definitions.val, t.definitions.val.length, [], 0⟩ := by
  unfold Spot.site
  simp only [hf]

theorem body_terms {t : ir.tree.Program} {f b : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) : (Spot.body f b).terms t =
      z.bodies.val[b]?.map fun x => x.terms.val := by
  simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some]
  cases z.bodies.val[b]? <;> rfl

theorem literal_terms {t : ir.tree.Program} {f k : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) : (Spot.literal f k).terms t =
      z.literals.val[k]?.map fun x => x.terms.val := by
  simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some]
  cases z.literals.val[k]? <;> rfl

/-- How many bodies the terms of a spot may have: a body has only those before it. -/
def bodiesOf (t : ir.tree.Program) : Spot → Nat
  | .body _ b => b
  | s => (s.site t).bodies.length

theorem spot_trees {t : ir.tree.Program} {P : Meaning.Program} (hP : TreeProgram t P) {s : Spot}
    {ts : List ir.tree.Term} (hs : s.terms t = some ts) :
    Trees t.definitions.val (s.site t).before (bodiesOf t s) ts 1 := by
  have hw := meaning_whole t P hP
  cases s <;> simp only [Spot.terms, Spot.parameterAt, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hs
  case body f b =>
    obtain ⟨z, hz, x, hx, rfl⟩ := hs
    rw [site_of rfl hz]
    exact (hw.definitions f z hz).operators b x hx
  case default f x =>
    obtain ⟨q, ⟨z, hz, hq⟩, e, he, rfl⟩ := hs
    simp only [bodiesOf, site_of (s := .default f x) rfl hz]
    exact (hw.definitions f z hz).defaults q (List.mem_of_getElem? hq) e he
  case owner f x =>
    obtain ⟨q, ⟨z, hz, hq⟩, e, he, rfl⟩ := hs
    simp only [bodiesOf, site_of (s := .owner f x) rfl hz]
    exact (hw.definitions f z hz).owners q (List.mem_of_getElem? hq) e he
  case predicate f x c =>
    obtain ⟨q, ⟨z, hz, hq⟩, e, he, rfl⟩ := hs
    simp only [bodiesOf, site_of (s := .predicate f x c) rfl hz]
    exact (hw.definitions f z hz).predicates q (List.mem_of_getElem? hq) e (List.mem_of_getElem? he)
  case result f r =>
    obtain ⟨z, hz, e, he, rfl⟩ := hs
    simp only [bodiesOf, site_of (s := .result f r) rfl hz]
    exact (hw.definitions f z hz).bodies e (List.mem_of_getElem? he)
  case provider f r =>
    obtain ⟨z, hz, e, he, rfl⟩ := hs
    simp only [bodiesOf, site_of (s := .provider f r) rfl hz]
    exact (hw.definitions f z hz).providers e (List.mem_of_getElem? he)
  case scale f r =>
    obtain ⟨z, hz, e, he, rfl⟩ := hs
    simp only [bodiesOf, site_of (s := .scale f r) rfl hz]
    exact (hw.definitions f z hz).scales e (List.mem_of_getElem? he)
  case literal f r =>
    obtain ⟨z, hz, e, he, rfl⟩ := hs
    simp only [bodiesOf, site_of (s := .literal f r) rfl hz]
    exact (hw.definitions f z hz).literals e (List.mem_of_getElem? he)
  case root g =>
    obtain ⟨e, he, rfl⟩ := hs
    simp only [bodiesOf, site_root (s := .root g) rfl]
    exact hw.implicits e (List.mem_of_getElem? he)

/-- Every term of the program is one of a spot. -/
theorem spot_of_definition {t : ir.tree.Program} {f : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) {x : ir.tree.Term} (hx : x ∈ definitionTerms z) :
    ∃ s : Spot, ∃ ts, s.definition = some f ∧ s.terms t = some ts ∧ x ∈ ts := by
  obtain ⟨spots, -, hspots, hd⟩ := spot_terms hz
  rw [hd] at hx
  obtain ⟨s, hs, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨hf, ts, hts⟩ := (hspots s).mp hs
  rw [hts] at hx
  exact ⟨s, ts, hf, hts, hx⟩

theorem spot_of_program {t : ir.tree.Program} {x : ir.tree.Term} (hx : x ∈ programTerms t) :
    ∃ s : Spot, ∃ ts, s.terms t = some ts ∧ x ∈ ts := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨z, hz, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨s, ts, -, hs, hx⟩ := spot_of_definition hf hx
    exact ⟨s, ts, hs, hx⟩
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g, hg⟩ := List.mem_iff_getElem?.mp hi
    exact ⟨.root g, i.root.val, by simp [Spot.terms, hg], hx⟩

/-- The operator that has a body is in a spot, in a body after it or in no body. -/
theorem operator_of {t : ir.tree.Program} {P : Meaning.Program} (hP : TreeProgram t P) {f b : Nat}
    {us : List ir.tree.Term} (hs : (Spot.body f b).terms t = some us) :
    ∃ s : Spot, ∃ (ts : List ir.tree.Term) (i : Nat) (x : ir.tree.Term), s.definition = some f ∧
      s.terms t = some ts ∧ ts[i]? = some x ∧ Specification.bodyOf x.form = some b ∧
      ∀ b', s = .body f b' → b < b' := by
  obtain ⟨z, hz⟩ := spot_definition hs rfl
  rw [body_terms hz] at hs
  obtain ⟨body, hb, -⟩ := Option.map_eq_some_iff.mp hs
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  have hmem : b ∈ (definitionTerms z).filterMap fun x => Specification.bodyOf x.form := by
    rw [hP.used.operators z (List.mem_of_getElem? hz)]
    exact List.mem_range.mpr hlt
  obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.mp hmem
  obtain ⟨s, ts, hf, hts, hx⟩ := spot_of_definition hz hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  refine ⟨s, ts, i, x, hf, hts, hi, hxb, ?_⟩
  rintro b' rfl
  exact TreesAccepted.refers_body (TreesAccepted.trees_refer (spot_trees hP hts) x hx) hxb

/-! ## Parts -/

theorem infos_of {ts : List ir.tree.Term} {infos : List Info} (hl : infos.length = ts.length) :
    ∀ js : List Nat, (∀ j ∈ js, j < ts.length) →
      List.Forall₂ (fun j (c : Info × Ty) => ∃ x, ts[j]? = some x ∧ infos[j]? = some c.1 ∧ c.2 = x.ty)
        js (js.filterMap fun j => do
          let x ← ts[j]?
          let info ← infos[j]?
          some (info, x.ty))
  | [], _ => by simp
  | j :: js, h => by
    have hj := h j (by simp)
    have h1 := List.getElem?_eq_getElem hj
    have h2 := List.getElem?_eq_getElem (l := infos) (i := j) (by omega)
    rw [List.filterMap_cons]
    simp only [h1, h2, Option.bind_eq_bind, Option.bind_some]
    exact .cons ⟨_, h1, h2, rfl⟩ (infos_of hl js fun j hj => h j (by simp [hj]))

theorem part_infos {ts : List ir.tree.Term} {infos : List Info} (hl : infos.length = ts.length)
    {i : Nat} (hi : i < ts.length) :
    List.Forall₂ (fun j (c : Info × Ty) => ∃ x, ts[j]? = some x ∧ infos[j]? = some c.1 ∧ c.2 = x.ty)
      (partsOf ts i) (partInfos ts infos i) :=
  infos_of hl _ fun _ hj => (parts_before hj).trans hi

/-! ## Forms that are written -/

theorem put_arguments {R : Usize → Meaning.Term → Prop} {literal : Nat → Option Usize}
    {xs : List ir.tree.Argument} {ps : List Usize} {ys : List Argument}
    (h : PutArguments literal xs ps ys) : ∀ {args : List (Nat × Bool × Meaning.Term)},
    xs.map (fun x => (x.parameter.val, x.literal.isSome)) = args.map (fun a => (a.1, a.2.1)) →
    ∀ {qs : List Usize} {Us : List Meaning.Term},
    List.Forall₂ R (ps ++ qs) ((args.filter fun a => !a.2.1).map (·.2.2) ++ Us) →
    List.Forall₂ R qs Us ∧ ys.length = args.length ∧
    ∀ (i : Nat) b a, ys[i]? = some b → args[i]? = some a → b.literal = a.2.1 ∧ b.parameter.val = a.1 ∧
      (a.2.1 = false → R b.term a.2.2) ∧
      (a.2.1 = true → ∃ x k, xs[i]? = some x ∧ x.literal = some k ∧ literal k.val = some b.term) := by
  induction h with
  | nil =>
    intro args ha qs Us hf
    obtain rfl : args = [] := by simpa using ha.symm
    exact ⟨by simpa using hf, rfl, by simp⟩
  | @part x xs a ps ys hx _ ih =>
    intro args ha qs Us hf
    cases args with
    | nil => simp at ha
    | cons c args =>
      obtain ⟨c1, c2, c3⟩ := c
      simp only [List.map_cons, hx, Option.isSome_none, List.cons.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨ha1, ha2⟩, ha⟩ := ha
      subst ha2
      simp only [Bool.not_false, List.filter_cons_of_pos, List.map_cons, List.cons_append,
        List.forall₂_cons] at hf
      obtain ⟨h1, h2, h3⟩ := ih ha hf.2
      refine ⟨h1, by simp [h2], fun i b d hb hd => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hd
        subst hb hd
        exact ⟨rfl, ha1, fun _ => hf.1, by simp⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hb hd ⊢
        exact h3 i b d hb hd
  | @literal x xs k a ps ys hx hk _ ih =>
    intro args ha qs Us hf
    cases args with
    | nil => simp at ha
    | cons c args =>
      obtain ⟨c1, c2, c3⟩ := c
      simp only [List.map_cons, hx, Option.isSome_some, List.cons.injEq, Prod.mk.injEq] at ha
      obtain ⟨⟨ha1, ha2⟩, ha⟩ := ha
      subst ha2
      simp only [Bool.not_true, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg] at hf
      obtain ⟨h1, h2, h3⟩ := ih ha hf
      refine ⟨h1, by simp [h2], fun i b d hb hd => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hd
        subst hb hd
        exact ⟨rfl, ha1, by simp, fun _ => ⟨x, k, by simp, hx, hk⟩⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hb hd ⊢
        exact h3 i b d hb hd

theorem put_places {literal : Nat → Option Usize} {xs : List ir.tree.Argument} {ps : List Usize}
    {ys : List Argument} (h : PutArguments literal xs ps ys) :
    (ys.filter fun x => !x.literal).map (·.term) = ps ∧
      ys.map (·.parameter) = xs.map (·.parameter) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | part _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩
  | literal _ _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem put_literal {literal : Nat → Option Usize} {xs : List ir.tree.Argument} {ps : List Usize}
    {ys : List Argument} (h : PutArguments literal xs ps ys) : ∀ b ∈ ys, b.literal = true →
    ∃ x ∈ xs, ∃ k, x.literal = some k ∧ x.parameter = b.parameter ∧ literal k.val = some b.term := by
  induction h with
  | nil => simp
  | part _ _ ih =>
    intro b hb hl
    rcases List.mem_cons.mp hb with rfl | hb
    · simp at hl
    · obtain ⟨x, hx, hk⟩ := ih b hb hl
      exact ⟨x, by simp [hx], hk⟩
  | @literal x _ k _ _ _ hx hk _ ih =>
    intro b hb hl
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, by simp, k, hx, rfl, hk⟩
    · obtain ⟨x, hx, hk⟩ := ih b hb hl
      exact ⟨x, by simp [hx], hk⟩

theorem branches_of {R : Usize → Meaning.Term → Prop} : ∀ {bs : List Branch}
    {Bs : List (Meaning.Term × Meaning.Term)},
    List.Forall₂ R (bs.flatMap fun b => [b.condition, b.body]) (Bs.flatMap fun b => [b.1, b.2]) →
    List.Forall₂ (fun b B => R b.condition B.1 ∧ R b.body B.2) bs Bs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: bs, B :: Bs, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.forall₂_cons] at h
    exact .cons ⟨h.1, h.2.1⟩ (branches_of h.2.2)

theorem written_list {op : ir.tree.ListOperator} {op' : ListOperator} {o : Meaning.ListOperator}
    {found : Usize} (h : PutOperator found op op') (ho : TreeList op o) : WrittenList op' o := by
  cases ho <;> cases h <;> constructor

/-- A form that is written is written for what it composes. -/
theorem put_written {p : Program} {bodies : Nat → Option ir.numbering.Placed}
    {literal : Nat → Nat → Option Usize} {found : Usize} {f : ir.tree.Form} {ps : List Usize}
    {term : Term} (h : Put bodies literal found f ps term) {site : TreeSite} {Ts : List Meaning.Term}
    {T : Meaning.Term} (hc : Composes site f Ts T) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) (ht : node.term = term)
    (hp : List.Forall₂ (WrittenTerm p site.count) ps Ts)
    (hb : ∀ b pl T', Specification.bodyOf f = some b → bodies b = some pl →
      TreesAccepted.bodyOf T = some T' → WrittenTerm p site.count pl.place T')
    (hl : ∀ a n args providers, f = .Apply a → T = .apply a.definition.val n args providers →
      ∀ (i : Nat) x c k z, a.arguments.val[i]? = some x → x.literal = some k → args[i]? = some c →
        x.parameter.val = c.1 → literal a.definition.val k.val = some z → ∀ definition : Definition,
        p.definitions.val[a.definition.val]? = some definition →
        WrittenTerm p definition.parameters.val.length z c.2.2) : WrittenTerm p site.count e T := by
  cases hc with
  | boolean => cases h; exact .boolean hn ht
  | number => cases h; exact .number hn ht
  | ratio => cases h; exact .ratio hn ht
  | text => cases h; exact .text hn ht
  | date => cases h; exact .date hn ht
  | time => cases h; exact .time hn ht
  | instant => cases h; exact .instant hn ht
  | parameter hc => cases h; exact .parameter hn ht hc
  | result hc => cases h; exact .result hn ht hc
  | binder => cases h; exact .binder hn ht
  | primitive =>
    cases h
    exact .primitive hn ht hp.length_eq fun i a b ha hb => forall_at hp ha hb
  | junction =>
    cases h
    exact .junction hn ht hp.length_eq fun i a b ha hb => forall_at hp ha hb
  | choose =>
    cases h
    rw [List.forall₂_cons] at hp
    have hs := branches_of hp.2
    exact .choose hn ht hp.1 hs.length_eq (fun i a b ha hb => (forall_at hs ha hb).1)
      fun i a b ha hb => (forall_at hs ha hb).2
  | veto => cases h; exact .veto hn ht
  | isVeto =>
    cases h
    exact .isVeto hn ht (List.forall₂_cons.mp hp).1
  | self => cases h; exact .self hn ht
  | project =>
    cases h
    exact .project hn ht (List.forall₂_cons.mp hp).1
  | list =>
    cases h
    exact .list hn ht hp.length_eq fun i a b ha hb => forall_at hp ha hb
  | end' =>
    cases h
    exact .end' hn ht (List.forall₂_cons.mp hp).1
  | each _ ho =>
    cases h with
    | each hb1 hop =>
      exact .each hn ht (written_list hop ho) (List.forall₂_cons.mp hp).1 (hb _ _ _ rfl hb1 rfl)
  | quantity ho =>
    cases h with
    | quantity => exact .quantity hn ht rfl
    | owned ho' => rw [ho] at ho'; cases ho'
  | owned ho =>
    cases h with
    | quantity ho' => rw [ho] at ho'; cases ho'
    | owned => exact .owned hn ht rfl (List.forall₂_cons.mp hp).1
  | magnitude =>
    cases h
    exact .magnitude hn ht (List.forall₂_cons.mp hp).1
  | keep =>
    cases h
    exact .keep hn ht hp.length_eq fun i a b ha hb => forall_at hp ha hb
  | fresh hop _ ho =>
    cases h with
    | fresh =>
      exact .fresh hn (by rw [ht, hop]) hp.length_eq fun i a b ha hb => forall_at hp ha hb
    | freshOwned ho' => rw [ho] at ho'; cases ho'
  | freshOwned hop _ ho =>
    cases h with
    | fresh ho' => rw [ho] at ho'; cases ho'
    | freshOwned =>
      rw [List.forall₂_cons] at hp
      exact .freshOwned hn (by rw [ht, hop]) hp.2.length_eq hp.1
        fun i a b ha hb => forall_at hp.2 ha hb
  | total ho =>
    cases h with
    | sum _ hb1 => exact .total hn ht rfl (List.forall₂_cons.mp hp).1 (hb _ _ _ rfl hb1 rfl)
    | sumOwned ho' => rw [ho] at ho'; cases ho'
  | totalOwned ho =>
    cases h with
    | sum ho' => rw [ho] at ho'; cases ho'
    | sumOwned _ hb1 =>
      simp only [List.forall₂_cons, List.forall₂_nil_right_iff, and_true] at hp
      exact .totalOwned hn ht rfl hp.2 hp.1 (hb _ _ _ rfl hb1 rfl)
  | implicit => cases h; exact .implicit hn ht
  | @apply _ f n xs gs args providers hxs hgs =>
    cases h with
    | @apply _ y ps qs h1 h2 h3 h4 h5 =>
      obtain ⟨k1, k2, k3⟩ := put_arguments h3 hxs hp
      have hlen : y.providers.val.length = providers.length := by
        have := congrArg List.length (h4.trans rfl)
        have := congrArg List.length hgs
        simp at *
        omega
      have e1 : f.val = y.definition.val := by rw [h1]
      have e2 : n.val = y.name.val := by rw [h2]
      rw [e1, e2]
      refine .apply hn ht k2 (fun i b a hb ha => ⟨(k3 i b a hb ha).1, (k3 i b a hb ha).2.1⟩)
        (fun i b a hb ha => (k3 i b a hb ha).2.2.1) ?_ hlen ?_ ?_
      · intro i b a hb ha hlit definition hd
        obtain ⟨x, k, hx, hk, hz⟩ := (k3 i b a hb ha).2.2.2 hlit
        rw [h1] at hd
        have hc : x.parameter.val = a.1 := by
          have := congrArg (·[i]?) hxs
          simp only [List.getElem?_map, hx, ha, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at this
          exact this.1
        exact hl _ _ _ _ rfl rfl i x a k _ hx hk ha hc hz definition hd
      · intro i b a hb ha
        have h6 : (y.providers.val.map (·.implicit.val))[i]? = (providers.map (·.1))[i]? := by
          have : y.providers.val.map (·.implicit.val) =
              (y.providers.val.map (·.implicit)).map (·.val) := by simp
          rw [this, h4]
          exact congrArg (·[i]?) hgs
        simpa [hb, ha] using h6
      · intro i b a hb ha
        refine forall_at k1 (i := i) (a := b.term) (b := a.2) ?_ ?_
        · rw [← h5]; simp [hb]
        · simp [ha]

/-! ## Rules -/

variable {P : Meaning.Program} {S : Meaning.Signature}

theorem body_term {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {h : Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty} (hr : Rule P S Γ T parts (some h) literals τ) :
    TreesAccepted.bodyOf T = some h.term := by
  cases hr <;> rfl

/-- What a rule asks of the literal arguments of an application. -/
theorem rule_literals {Γ : Meaning.Scope} {f n : Nat} {arguments : List (Nat × Bool × Meaning.Term)}
    {providers : List (Nat × Meaning.Term)} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty}
    (hr : Rule P S Γ (.apply f n arguments providers) parts body literals τ) : ∃ ls D,
    literals = applyLiterals S Γ f ls arguments ∧ (arguments.map (·.1)).Nodup ∧
    P.definitions[f]? = some D ∧
    (∀ x literal t, (x, literal, t) ∈ arguments → x < D.parameters.length) ∧
    ∀ x t, (x, true, t) ∈ arguments → Meaning.IsLiteralArgument t := by
  cases hr with
  | apply ls ms hD _ _ hn _ hx _ hl =>
    exact ⟨ls, _, rfl, hn, hD, fun x literal t h => (hx x literal t h).1, hl⟩

theorem use_of {Γ : Meaning.Scope} {f : Nat} {ls : Nat → Meaning.Level}
    {arguments : List (Nat × Bool × Meaning.Term)} {u : LiteralUse}
    (hu : u ∈ applyLiterals S Γ f ls arguments) : (u.parameter, true, u.hyp.term) ∈ arguments ∧
      u.level = ls u.parameter ∧
      u.hyp.scope = Γ.literal f (ls u.parameter) ∧ u.hyp.ty = S.parameter f u.parameter := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  obtain ⟨x, l, T⟩ := a
  have := List.mem_filter.mp ha
  simp only at this
  obtain ⟨h, rfl⟩ := this
  exact ⟨h, rfl, rfl, rfl⟩

theorem no_literals {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty} (hr : Rule P S Γ T parts body literals τ)
    (hT : ∀ f n arguments providers, T ≠ .apply f n arguments providers) : literals = [] := by
  cases hr with
  | apply => exact absurd rfl (hT _ _ _ _)
  | _ => rfl

/-! ## Occurrences -/

theorem occurs_trans {T U V : Meaning.Term} (h : Meaning.Occurs T U) (h' : Meaning.Occurs U V) :
    Meaning.Occurs T V := by
  induction h with
  | self => exact h'
  | part hs _ ih => exact .part hs (ih h')

theorem body_part {T U : Meaning.Term} (h : TreesAccepted.bodyOf T = some U) : U ∈ T.parts := by
  cases T <;> simp only [TreesAccepted.bodyOf, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp [Meaning.Term.parts]

theorem simple_body {T : Meaning.Term} (h : Simple T) : TreesAccepted.bodyOf T = none := by
  have h := h T .self
  cases T with
  | each => exact absurd rfl (h.2.1 _ _ _)
  | total => exact absurd rfl (h.2.2 _ _ _ _)
  | _ => rfl

theorem simple_occurs {T U : Meaning.Term} (h : Simple T) (ho : Meaning.Occurs T U) : Simple U :=
  fun _ hs => h _ (occurs_trans ho hs)

/-- Every term of a spot occurs in the last. -/
theorem occurs_last {t : ir.tree.Program} (hP : TreeProgram t P) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {I : SpotInfo} (hI : SpotTyped P S (s.site t) ts I) {l : Info}
    (hl : I.infos.getLast? = some l) : ∀ (n i : Nat) info, n + i + 1 = ts.length →
    I.infos[i]? = some info → Meaning.Occurs l.term info.term := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i info hni hi
    have hlast := last_at hl
    rw [hI.length] at hlast
    cases n with
    | zero =>
      have : ts.length - 1 = i := by omega
      rw [this, hi] at hlast
      obtain rfl := Option.some.inj hlast
      exact .self
    | succ n =>
      obtain ⟨j, hij, hj, hmem⟩ := part_of_one (spot_trees hP hs) i (by omega)
      have hx := List.getElem?_eq_getElem hj
      have hy := List.getElem?_eq_getElem (l := I.infos) (i := j) (by rw [hI.length]; exact hj)
      have ho := ih (ts.length - (j + 1)) (by omega) j _ (by omega) hy
      have hn := hI.node j _ _ hx hy
      refine occurs_trans ho (.part (TreesAccepted.composes_parts hn.composes _ ?_) .self)
      obtain ⟨c, hc, y, -, hyc, -⟩ := TreesAccepted.forall_left (part_infos hI.length hj) hmem
      rw [hi] at hyc
      obtain rfl := Option.some.inj hyc
      exact List.mem_map.mpr ⟨c, hc, rfl⟩

end Lemma.Proofs.ValidNodes
