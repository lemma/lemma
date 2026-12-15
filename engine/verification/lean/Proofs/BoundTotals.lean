module
public import Proofs.BoundTotalsGen

/-! The totals of the length bound (`Long`, `Program.bound`): for every occurrence of a root, the number of
frames of its scope is at most the number it says, and the lengths of its values in them add up to at
most its total.

The answer `es` is abstract: an answer with the instances `I` of each definition. What the pieces about
the covering of the entries (`I` holds the instances of the answer) and about the instances prove is
taken as `Tot`, see its fields. The proof is that of any memos (`TotG`, `BoundTotalsGen.lean`), with
the memo of the answer for the frames and the lengths. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-- What the answer `es` has, with the instances `I d` that it holds of each definition `d`: the
fields after the plan and the answer are what the pieces of the proof of the bound about the cover and
the instances give. -/
structure Tot (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry)
    (I : Nat → Finset Instance) : Prop where
  setup : Setup c A L
  answer : IsAnswer c es
  /-- Instances: the instances of `d` are of the definition `d`. -/
  defn : ∀ d, ∀ i ∈ I d, i.definition = d
  /-- Instances: two instances of a definition, the first at a site, with one path are one. -/
  paths : ∀ d, ∀ i ∈ I d, ∀ j ∈ I d, c.evidence.site i.path = some d → i.path = j.path → i = j
  /-- Instances: a path that a request has a key below is at the site of its definition. -/
  sited : ∀ d, ∀ i ∈ I d, ∀ l, c.req (i.path ++ [.label l]) ≠ none →
    c.evidence.site i.path = some d
  /-- Instances: the arguments that bind a member of the instances of a definition are the arguments
  of the applications of it, each of a frame of the application. -/
  args : ∀ d l, ∑ i ∈ I d, argLen (Memo.ofEntries es) i l ≤
    appSum c.prog A L.rows (Memo.ofEntries es) I d l
  /-- Cover: the value of a place in a frame of an occurrence has at most as many elements as the
  evidence of the occurrence says (type soundness). -/
  within : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
    ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro,
    ∀ Φ ∈ n.2.2.2.2, lenOf (Memo.ofEntries es ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length

/-! ## The local lemmas at the memo of the whole answer -/

theorem memoAt_succ_length {es : List Entry} : memoAt es (es.length + 1) = Memo.ofEntries es := by
  unfold memoAt
  rw [List.take_of_length_le (by omega)]

theorem fin_append {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (x y : Expr) :
    lenOf (Memo.ofEntries es ⟨Φ, .append x y⟩) ≤
      lenOf (Memo.ofEntries es ⟨Φ, x⟩) + lenOf (Memo.ofEntries es ⟨Φ, y⟩) := by
  have := loc_append hA es.length Φ x y
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_map {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l b : Expr) :
    lenOf (Memo.ofEntries es ⟨Φ, .map l b⟩) ≤ lenOf (Memo.ofEntries es ⟨Φ, l⟩) := by
  have := loc_map hA es.length Φ l b
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_filter {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l b : Expr) :
    lenOf (Memo.ofEntries es ⟨Φ, .filter l b⟩) ≤ lenOf (Memo.ofEntries es ⟨Φ, l⟩) := by
  have := loc_filter hA es.length Φ l b
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_sort {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l b : Expr)
    (dir : Direction) :
    lenOf (Memo.ofEntries es ⟨Φ, .sort l b dir⟩) ≤ lenOf (Memo.ofEntries es ⟨Φ, l⟩) := by
  have := loc_sort hA es.length Φ l b dir
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_top {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l b : Expr) :
    lenOf (Memo.ofEntries es ⟨Φ, .top l b⟩) ≤ lenOf (Memo.ofEntries es ⟨Φ, l⟩) := by
  have := loc_top hA es.length Φ l b
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_index {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l : Expr) :
    lenOf (Memo.ofEntries es ⟨Φ, .index l⟩) ≤ lenOf (Memo.ofEntries es ⟨Φ, l⟩) := by
  have := loc_index hA es.length Φ l
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_choose {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (d : Expr)
    (bs : List (Expr × Expr)) (ty : Ty) :
    lenOf (Memo.ofEntries es ⟨Φ, .choose d bs ty⟩) ≤
      lenOf (Memo.ofEntries es ⟨Φ, d⟩) +
        (bs.map fun b => lenOf (Memo.ofEntries es ⟨Φ, b.2⟩)).sum := by
  have := loc_choose hA es.length Φ d bs ty
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_member {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l : Nat)
    (D : Definition) (m : MemberDecl) (hD : c.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = some m) :
    lenOf (Memo.ofEntries es ⟨Φ, .name l⟩) ≤
      lenOf (Memo.ofEntries es ⟨Φ.instance.frame l, m.expr⟩) := by
  have := loc_member hA es.length Φ l D m hD hm
  rwa [memoAt_succ_length, memoAt_length] at this

theorem fin_member_none {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l : Nat)
    (D : Definition) (hD : c.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = none) : lenOf (Memo.ofEntries es ⟨Φ, .name l⟩) = 0 := by
  have := loc_member_none hA es.length Φ l D hD hm
  rwa [memoAt_succ_length] at this

theorem fin_given {c : Ctx} {es : List Entry} (hA : IsAnswer c es) (Φ : Frame) (l : Nat)
    (fb : Option Expr) (T : Ty) (hT : c.prog.memberTy Φ.instance.definition l = some T)
    (hseq : T.IsSeq) :
    lenOf (Memo.ofEntries es ⟨Φ, .given l fb⟩) ≤
      argLen (Memo.ofEntries es) Φ.instance l + fbLen (Memo.ofEntries es) Φ fb +
        suppLen c Φ.instance l := by
  have := loc_given hA es.length Φ l fb T hT hseq
  rwa [memoAt_succ_length, memoAt_length] at this

/-! ## The totals of the sets of frames of the instances -/

/-- What the request supplies for a member, in all the instances of a definition, is at most `N` when
a request can supply it, and nothing otherwise. -/
theorem supp_sum {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {l : Nat} {Ty : Ty}
    (hT : c.prog.memberTy d l = some Ty) :
    ∑ i ∈ I d, suppLen c i l ≤ if Ty.Suppliable then L.rows else 0 := by
  have hkey : ∀ i ∈ I d, c.req (i.path ++ [.label l]) ≠ none → Ty.Suppliable := by
    intro i hi hne
    obtain ⟨p, l', d', D', m', hk, hsite, hD', hm', hg, hsup, -⟩ := T.setup.intake.1 _ hne
    obtain ⟨hp, hl'⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    subst hp
    have h1 := T.sited d i hi l hne
    rw [hsite] at h1
    have h2 : d' = d := Option.some.inj h1
    subst h2
    rw [hD'] at hD
    cases hD
    unfold Program.memberTy at hT
    simp only [hD', Option.bind_some, hm', Option.map_some, Option.some.injEq] at hT
    rw [← hT]
    exact hsup
  by_cases hs : Ty.Suppliable
  · simp only [hs, ↓reduceIte]
    obtain ⟨ks, hks, hsum⟩ := T.setup.intake.2.2
    set w : Key → Nat := fun k => ((c.req k).map ReqVal.weight).getD 0 with hw
    have h1 : ∑ i ∈ I d, suppLen c i l =
        ∑ i ∈ (I d).filter (fun i => c.req (i.path ++ [.label l]) ≠ none), w (i.path ++ [.label l]) := by
      rw [Finset.sum_filter_of_ne]
      · rfl
      · intro i hi hne hnone
        apply hne
        simp [hw, hnone]
    rw [h1]
    have hinj : Set.InjOn (fun i : Instance => i.path ++ [Segment.label l])
        ↑((I d).filter (fun i => c.req (i.path ++ [.label l]) ≠ none)) := by
      intro i hi j hj hij
      simp only [Finset.coe_filter] at hi hj
      exact T.paths d i hi.1 j hj.1 (T.sited d i hi.1 l hi.2) (List.append_cancel_right hij)
    rw [← Finset.sum_image (f := w) hinj]
    refine le_trans (Finset.sum_le_sum_of_subset ?_) hsum
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter] at hi
    exact hks _ hi.2
  · simp only [hs, ↓reduceIte]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    unfold suppLen
    by_cases hne : c.req (i.path ++ [.label l]) = none
    · simp [hne]
    · exact absurd (hkey i hi hne) hs

/-- An answer has what the proof of the totals needs, with its memo for the frames and the lengths. -/
theorem Tot.toG {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) :
    TotG c A L (Memo.ofEntries es) (Memo.ofEntries es) I (argLen (Memo.ofEntries es)) where
  setup := T.setup
  defn := T.defn
  supp := fun _ _ hD _ _ hT => supp_sum T hD hT
  args := T.args
  within := T.within
  body := fun e l S => (card_bodyFrames_le _ e l S).trans (Nat.le_add_right _ _)
  append := fin_append T.answer
  map := fin_map T.answer
  filter := fin_filter T.answer
  sort := fin_sort T.answer
  top := fin_top T.answer
  index := fin_index T.answer
  choose := fin_choose T.answer
  member := fin_member T.answer
  memberNone := fin_member_none T.answer
  given := fin_given T.answer

/-- The totals (`hn` of `entries_le_bound`): every occurrence of a root has at most as many frames as it
says. -/
theorem totals_hn {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) (k : Nat)
    (hc : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d →
      (I d).card ≤ c.prog.framesOf A L.rows d) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro,
        n.2.2.2.2.card ≤ n.2.1 :=
  totals_hnG T.toG k hc

/-- The sum invariant: the lengths of the values of an occurrence in the frames of its scope add up to
at most its total. -/
theorem totals_sum {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) (k : Nat)
    (hc : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d →
      (I d).card ≤ c.prog.framesOf A L.rows d) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro,
        ∑ Φ ∈ n.2.2.2.2, lenOf (Memo.ofEntries es ⟨Φ, n.1⟩) ≤ n.2.2.2.1.total :=
  totals_sumG T.toG k hc

end BoundProof

end Lemma.Ir
