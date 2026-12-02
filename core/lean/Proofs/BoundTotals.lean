module
public import Proofs.BoundTotalsLocal
public import Proofs.BoundTotalsStatic
public import Proofs.BoundTotalsOcc

/-! The totals of the length bound (`Long`, `Program.bound`): for every occurrence of a root, the number of
frames of its scope is at most the number it says, and the lengths of its values in them add up to at
most its total.

The answer `es` is abstract: an answer with the instances `I` of each definition. What the pieces about
the covering of the entries (`I` holds the instances of the answer) and about the instances prove is
taken as `Tot`, see its fields. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-- The lengths that the places of one expression have, in a set of frames. -/
noncomputable def vsum (M : Memo) (S : Finset Frame) (x : Expr) : Nat :=
  ∑ Φ ∈ S, lenOf (M ⟨Φ, x⟩)

/-- The lengths of the arguments that bind the member `l` of the definition `d`, in the frames of an
occurrence that applies `d`: one for each argument of that name. -/
noncomputable def appNode (M : Memo) (d l : Nat) (n : Nd) : Nat :=
  match n.1 with
  | .apply f _ args =>
    if f = d then
      (((args.zip n.2.2.2.1.parts).filter fun q => q.1.1 = l).map fun q =>
        vsum M n.2.2.2.2 q.1.2).sum
    else 0
  | _ => 0

/-- The lengths of the arguments that bind a member, over every occurrence of an application in the
program. -/
noncomputable def appSum (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (d l : Nat) : Nat :=
  ((P.definitions.zipIdx).map fun p => ((p.1.rootsOf A p.2).map fun ro =>
    ((rootNodes M (I p.2) (P.framesOf A N p.2) ro).map (appNode M d l)).sum).sum).sum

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

theorem sum_rootFrames (I' : Finset Instance) (ow : Option Nat) (f : Frame → Nat) :
    ∑ Φ ∈ rootFrames I' ow, f Φ = ∑ i ∈ I', f (Frame.mk i [] ow) := by
  unfold rootFrames
  rw [Finset.sum_image]
  intro i _ j _ h
  simpa using h

theorem sum_member {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) (l : Nat) (ow : Option Nat) (m : MemberDecl)
    (hm : D.member l = some m) :
    vsum (Memo.ofEntries es) (rootFrames (I d) ow) (.name l) ≤
      vsum (Memo.ofEntries es) (rootFrames (I d) (some l)) m.expr := by
  unfold vsum
  rw [sum_rootFrames, sum_rootFrames]
  refine Finset.sum_le_sum fun i hi => ?_
  have hid := T.defn d i hi
  have hD' : c.prog.definitions[(Frame.mk i [] ow).instance.definition]? = some D := by
    simpa [Frame.instance, hid] using hD
  exact fin_member T.answer (Frame.mk i [] ow) l D m hD' hm

theorem sum_member_none {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) (l : Nat) (ow : Option Nat)
    (hm : D.member l = none) : vsum (Memo.ofEntries es) (rootFrames (I d) ow) (.name l) = 0 := by
  unfold vsum
  rw [sum_rootFrames]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hid := T.defn d i hi
  have hD' : c.prog.definitions[(Frame.mk i [] ow).instance.definition]? = some D := by
    simpa [Frame.instance, hid] using hD
  exact fin_member_none T.answer (Frame.mk i [] ow) l D hD' hm

theorem sum_given {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d : Nat}
    (l : Nat) (ow : Option Nat) (fb : Option Expr) (Ty : Ty)
    (hT : c.prog.memberTy d l = some Ty) (hseq : Ty.IsSeq) :
    vsum (Memo.ofEntries es) (rootFrames (I d) ow) (.given l fb) ≤
      ∑ i ∈ I d, argLen (Memo.ofEntries es) i l +
        ∑ Φ ∈ rootFrames (I d) ow, fbLen (Memo.ofEntries es) Φ fb +
        ∑ i ∈ I d, suppLen c i l := by
  unfold vsum
  rw [sum_rootFrames, sum_rootFrames, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hid := T.defn d i hi
  have hT' : c.prog.memberTy (Frame.mk i [] ow).instance.definition l = some Ty := by
    simpa [Frame.instance, hid] using hT
  exact fin_given T.answer (Frame.mk i [] ow) l fb Ty hT' hseq

/-! ## `choose` -/

theorem sum_list_comm {α β : Type} (S : Finset α) (l : List β) (f : α → β → Nat) :
    ∑ x ∈ S, (l.map (f x)).sum = (l.map fun b => ∑ x ∈ S, f x b).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem flatMap_pair_get : ∀ (bs : List (Expr × Expr)) (j : Nat) (b : Expr × Expr),
    bs[j]? = some b → (bs.flatMap fun b => [b.1, b.2])[2 * j + 1]? = some b.2
  | [], j, b, h => by simp at h
  | b0 :: bs, 0, b, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | b0 :: bs, j + 1, b, h => by
    simp only [List.getElem?_cons_succ] at h
    have := flatMap_pair_get bs j b h
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    have e : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
    rw [e]
    simpa using this

theorem choose_bound (X : Expr → Nat) : ∀ (bs : List (Expr × Expr)) (rest : List Ann) (n : Nat),
    n % 2 = 1 → rest.length = 2 * bs.length →
    (∀ (j : Nat) (b : Expr × Expr) (pa : Ann), bs[j]? = some b → rest[2 * j + 1]? = some pa →
      X b.2 ≤ pa.total) →
    (bs.map fun b => X b.2).sum ≤
      (((rest.zipIdx n).filter fun p => p.2 % 2 = 0).map (·.1.total)).sum
  | [], rest, n, hn, hl, hv => by simp
  | b :: bs, rest, n, hn, hl, hv => by
    match rest, hl with
    | ac :: ab :: rest', hl =>
      have hl' : rest'.length = 2 * bs.length := by simp at hl; omega
      have ih := choose_bound X bs rest' (n + 1 + 1) (by omega) hl' (fun j b' pa hb hpa =>
        hv (j + 1) b' pa (by simpa using hb) (by
          have e : 2 * (j + 1) + 1 = 2 * j + 1 + 2 := by omega
          rw [e]; simpa using hpa))
      have h0 := hv 0 b ab (by simp) (by simp)
      have hn1 : ¬ (n % 2 = 0) := by omega
      have hn2 : (n + 1) % 2 = 0 := by omega
      simp only [List.zipIdx_cons, List.filter_cons, hn1, hn2, decide_false, decide_true,
        List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte]
      omega

theorem sum_choose {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) (S : Finset Frame) (d : Expr)
    (bs : List (Expr × Expr)) (ty : Ty) (a : Ann)
    (hl : a.parts.length = (Expr.choose d bs ty).parts.length)
    (hkid : ∀ (i : Nat) (p : Expr) (pa : Ann), (Expr.choose d bs ty).parts[i]? = some p →
      a.parts[i]? = some pa → vsum (Memo.ofEntries es) S p ≤ pa.total)
    (htot : ((a.parts.zipIdx.filter fun p => p.2 % 2 = 0).map (·.1.total)).sum ≤ a.total) :
    vsum (Memo.ofEntries es) S (.choose d bs ty) ≤ a.total := by
  have hlen : (Expr.choose d bs ty).parts.length = 1 + 2 * bs.length := by
    have : ∀ (l : List (Expr × Expr)), (l.flatMap fun b => [b.1, b.2]).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, ih]; omega
    simp only [Expr.parts, List.length_cons, this]; omega
  rw [hlen] at hl
  obtain ⟨ad, rest, hap⟩ : ∃ ad rest, a.parts = ad :: rest := by
    cases hp : a.parts with
    | nil => rw [hp] at hl; exact absurd hl (by simp only [List.length_nil]; omega)
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hap] at hl htot hkid
  have hrl : rest.length = 2 * bs.length := by simp at hl; omega
  have hd := hkid 0 d ad (by simp [Expr.parts]) (by simp)
  have hb := choose_bound (vsum (Memo.ofEntries es) S) bs rest 1 (by omega) hrl (by
    intro j b pa hb hpa
    exact hkid (2 * j + 2) b.2 pa (by
      simp only [Expr.parts, List.getElem?_cons_succ]
      exact flatMap_pair_get bs j b hb) (by simpa using hpa))
  have hz : (((ad :: rest).zipIdx.filter fun p => p.2 % 2 = 0).map (·.1.total)).sum =
      ad.total + (((rest.zipIdx 1).filter fun p => p.2 % 2 = 0).map (·.1.total)).sum := by
    simp [List.zipIdx_cons]
  rw [hz] at htot
  have h1 : vsum (Memo.ofEntries es) S (.choose d bs ty) ≤
      vsum (Memo.ofEntries es) S d + (bs.map fun b => vsum (Memo.ofEntries es) S b.2).sum := by
    unfold vsum
    rw [← sum_list_comm S bs (fun x b => lenOf (Memo.ofEntries es ⟨x, b.2⟩)), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun Φ _ => fin_choose T.answer Φ d bs ty
  omega

/-! ## The head of an occurrence -/

theorem root_ranked {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat}
    {D : Definition} (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d) : Ranked c.prog A ⟨d, []⟩ [] ro.2.1 ro.2.2 :=
  ((hS.planned.haccepted.hranked d D hD).1 ro.2 (List.mem_map_of_mem hro))

theorem parts_two {a : Ann} (h : a.parts.length = 2) : ∃ x y, a.parts = [x, y] := by
  match hp : a.parts, h with
  | [x, y], _ => exact ⟨x, y, rfl⟩
  | [], h => simp at h
  | [_], h => simp at h
  | _ :: _ :: _ :: _, h => simp at h

theorem parts_one {a : Ann} (h : a.parts.length = 1) : ∃ x, a.parts = [x] := by
  match hp : a.parts, h with
  | [x], _ => exact ⟨x, rfl⟩
  | [], h => simp at h
  | _ :: _ :: _, h => simp at h

/-- The root of a tree has the evidence of the lengths. -/
theorem root_long {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat}
    {D : Definition} (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d) :
    Long c.prog A L.rows d (c.prog.framesOf A L.rows d) false [] ro.2.1 ro.2.2 :=
  hS.planned.haccepted.hlengths.1 d D hD ro.2 (List.mem_map_of_mem hro)

/-- The sum of the lengths of the values of an occurrence in the frames of its scope is at most its
total, given the sums of its parts, the sums of the member read by `member` and the arguments of a
`given`. -/
theorem head_sum {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d)
    (hExtM : ∀ (l : Nat) (m : MemberDecl), D.member l = some m → (A.member d l).Below ro.2.2 →
      vsum (Memo.ofEntries es) (rootFrames (I d) (some l)) m.expr ≤ (A.member d l).total)
    (hExtG : ∀ l, ∑ i ∈ I d, argLen (Memo.ofEntries es) i l ≤ c.prog.argTotal A d l)
    {e : Expr} {F : Nat} {b : Bool} {a : Ann} {S : Finset Frame}
    (hn : (e, F, b, a, S) ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro)
    (hcard : S.card ≤ F)
    (hkid : ∀ (i : Nat) (p : Expr) (pa : Ann), e.parts[i]? = some p → a.parts[i]? = some pa →
      (e.bodyOp? = none ∨ i = 0) → vsum (Memo.ofEntries es) S p ≤ pa.total) :
    vsum (Memo.ofEntries es) S e ≤ a.total := by
  obtain ⟨bl, hLong⟩ := occS_long (Memo.ofEntries es) _ _ _ _ _ _ _ _ (root_long T.setup hD hro) hn
  have hl : a.parts.length = e.parts.length := by cases hLong with | node hl _ _ => exact hl
  have hloc : e.TotalLocal c.prog A L.rows d F b a := by
    cases hLong with | node _ hloc _ => exact hloc.1
  rcases hloc with hfirst | hsec
  · have hw := T.within d D hD ro hro _ hn
    calc vsum (Memo.ofEntries es) S e ≤ ∑ Φ ∈ S, a.length :=
          Finset.sum_le_sum fun Φ hΦ => hw Φ hΦ
      _ = S.card * a.length := by simp
      _ ≤ F * a.length := Nat.mul_le_mul_right _ hcard
      _ ≤ a.total := hfirst
  · cases e
    case append x y =>
      obtain ⟨ax, ay, hap⟩ := parts_two (by rw [hl]; rfl)
      have h1 := hkid 0 x ax (by simp [Expr.parts]) (by simp [hap]) (Or.inl rfl)
      have h2 := hkid 1 y ay (by simp [Expr.parts]) (by simp [hap]) (Or.inl rfl)
      have h3 := hsec ax ay hap
      have h4 : vsum (Memo.ofEntries es) S (.append x y) ≤
          vsum (Memo.ofEntries es) S x + vsum (Memo.ofEntries es) S y := by
        unfold vsum
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun Φ _ => fin_append T.answer Φ x y
      omega
    case map l body =>
      obtain ⟨ax, ay, hap⟩ := parts_two (by rw [hl]; rfl)
      have h1 := hkid 0 l ax (by simp [Expr.parts]) (by simp [hap]) (Or.inr rfl)
      have h3 := hsec ax ay hap
      have h4 : vsum (Memo.ofEntries es) S (.map l body) ≤ vsum (Memo.ofEntries es) S l :=
        Finset.sum_le_sum fun Φ _ => fin_map T.answer Φ l body
      omega
    case filter l body =>
      obtain ⟨ax, ay, hap⟩ := parts_two (by rw [hl]; rfl)
      have h1 := hkid 0 l ax (by simp [Expr.parts]) (by simp [hap]) (Or.inr rfl)
      have h3 := hsec ax ay hap
      have h4 : vsum (Memo.ofEntries es) S (.filter l body) ≤ vsum (Memo.ofEntries es) S l :=
        Finset.sum_le_sum fun Φ _ => fin_filter T.answer Φ l body
      omega
    case sort l body dir =>
      obtain ⟨ax, ay, hap⟩ := parts_two (by rw [hl]; rfl)
      have h1 := hkid 0 l ax (by simp [Expr.parts]) (by simp [hap]) (Or.inr rfl)
      have h3 := hsec ax ay hap
      have h4 : vsum (Memo.ofEntries es) S (.sort l body dir) ≤ vsum (Memo.ofEntries es) S l :=
        Finset.sum_le_sum fun Φ _ => fin_sort T.answer Φ l body dir
      omega
    case top l body =>
      obtain ⟨ax, ay, hap⟩ := parts_two (by rw [hl]; rfl)
      have h1 := hkid 0 l ax (by simp [Expr.parts]) (by simp [hap]) (Or.inr rfl)
      have h3 := hsec ax ay hap
      have h4 : vsum (Memo.ofEntries es) S (.top l body) ≤ vsum (Memo.ofEntries es) S l :=
        Finset.sum_le_sum fun Φ _ => fin_top T.answer Φ l body
      omega
    case index l =>
      obtain ⟨ax, hap⟩ := parts_one (by rw [hl]; rfl)
      have h1 := hkid 0 l ax (by simp [Expr.parts]) (by simp [hap]) (Or.inr rfl)
      have h3 := hsec ax hap
      have h4 : vsum (Memo.ofEntries es) S (.index l) ≤ vsum (Memo.ofEntries es) S l :=
        Finset.sum_le_sum fun Φ _ => fin_index T.answer Φ l
      omega
    case choose dd bs ty =>
      exact sum_choose T S dd bs ty a hl
        (fun i p pa hp hpa => hkid i p pa hp hpa (Or.inl rfl)) hsec
    case name l =>
      obtain ⟨hb, htot⟩ := hsec
      subst hb
      obtain ⟨-, hS, -⟩ := occS_nobody (Memo.ofEntries es) _ _ _ _ _ _ _ hn rfl
      subst hS
      obtain ⟨Γ', ops', hΓ, hR, hle⟩ := occS_ranked (Memo.ofEntries es) _ _ _ _ _ _ _ _ _
        (root_ranked T.setup hD hro) hn
      have hbelow : (A.member d l).Below a := by
        have hR' : Ranked c.prog A Γ' ops' (Expr.name l) a := hR
        cases hR' with
        | name _ hb => rw [hΓ] at hb; exact hb
        | plain hp _ _ _ => exact hp.elim
        | body ho _ _ _ _ _ _ _ => simp [Expr.bodyOp?] at ho
        | keyed hx _ _ _ _ _ _ => rcases hx with h | h <;> cases h
      have hbelow' : (A.member d l).Below ro.2.2 := by
        rcases hle with rfl | hle
        · exact hbelow
        · exact hbelow.trans hle
      cases hm : D.member l with
      | none => rw [sum_member_none T hD l ro.1 hm]; exact Nat.zero_le _
      | some m =>
        exact (sum_member T hD l ro.1 m hm).trans (hExtM l m hm hbelow') |>.trans htot
    case given l fb =>
      obtain ⟨Ty, hT, hseq, htot⟩ := hsec
      obtain ⟨hroot, -⟩ := given_node_root T.setup.planned.haccepted.htyped hD hro
        (Memo.ofEntries es) (I d) _ hn (by trivial)
      simp only [Prod.mk.injEq] at hroot
      obtain ⟨-, -, -, -, hSeq⟩ := hroot
      subst hSeq
      have h1 := sum_given T l ro.1 fb Ty hT hseq
      have h2 := hExtG l
      have h3 := supp_sum T hD hT
      have h4 : ∑ Φ ∈ rootFrames (I d) ro.1, fbLen (Memo.ofEntries es) Φ fb ≤
          ((fb.toList.zip a.parts).map (·.2.total)).sum := by
        cases fb with
        | none => simp [fbLen]
        | some f =>
          obtain ⟨af, hap⟩ := parts_one (by rw [hl]; rfl)
          have := hkid 0 f af (by simp [Expr.parts]) (by simp [hap]) (Or.inr rfl)
          simpa [fbLen, hap, vsum] using this
      unfold vsum at h1 ⊢
      omega
    all_goals exact hsec.elim

/-! ## The occurrences of a tree -/

/-- The claim for an occurrence: its set of frames has at most the frames it says, and the lengths of
its values in them add up to at most its total. -/
def NodeOk (M : Memo) (n : Nd) : Prop :=
  n.2.2.2.2.card ≤ n.2.1 ∧ vsum M n.2.2.2.2 n.1 ≤ n.2.2.2.1.total

theorem occS_head_mem (M : Memo) {k : Nat} (hk : 0 < k) (e : Expr) (S : Finset Frame) (F : Nat)
    (b : Bool) (a : Ann) : (e, F, b, a, S) ∈ Expr.occS M k S F b a e := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [Expr.occS]

/-- The occurrences of a tree, given the sums of the members that `member` reads and the arguments
that a `given` is bound by. -/
theorem inner_nodes {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d : Nat} {D : Definition}
    (hD : c.prog.definitions[d]? = some D) {ro : Option Nat × Expr × Ann}
    (hro : ro ∈ D.rootsOf A d)
    (hExtM : ∀ (l : Nat) (m : MemberDecl), D.member l = some m → (A.member d l).Below ro.2.2 →
      vsum (Memo.ofEntries es) (rootFrames (I d) (some l)) m.expr ≤ (A.member d l).total)
    (hExtG : ∀ l, ∑ i ∈ I d, argLen (Memo.ofEntries es) i l ≤ c.prog.argTotal A d l) :
    ∀ (k : Nat) (e : Expr) (F : Nat) (b : Bool) (a : Ann) (S : Finset Frame),
      (e, F, b, a, S) ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro →
      SizeOf.sizeOf e < k → S.card ≤ F →
      ∀ n ∈ Expr.occS (Memo.ofEntries es) k S F b a e, NodeOk (Memo.ofEntries es) n := by
  intro k
  induction k with
  | zero => intro e F b a S _ hk; omega
  | succ k ih =>
    intro e F b a S hn hk hcard n hmem
    obtain ⟨bl, hLong⟩ := occS_long (Memo.ofEntries es) _ _ _ _ _ _ _ _ (root_long T.setup hD hro) hn
    have hl : a.parts.length = e.parts.length := by cases hLong with | node hl _ _ => exact hl
    have hsub : ∀ {p : Expr} {i : Nat}, e.parts[i]? = some p → SizeOf.sizeOf p < k := by
      intro p i hp
      have := Expr.sizeOf_lt_of_mem_parts (List.mem_of_getElem? hp)
      omega
    have hV0 : ∀ (i : Nat) (p : Expr) (pa : Ann), e.parts[i]? = some p → a.parts[i]? = some pa →
        (e.bodyOp? = none ∨ i = 0) → vsum (Memo.ofEntries es) S p ≤ pa.total := by
      intro i p pa hp hpa hi
      have hnp := occS_part (Memo.ofEntries es) (k := SizeOf.sizeOf ro.2.1 + 1)
        (by omega) hn hl hp hpa hi
      have := ih p F b pa S hnp (hsub hp) hcard (p, F, b, pa, S)
        (occS_head_mem _ (by have := hsub hp; omega) p S F b pa)
      exact this.2
    have hhead : NodeOk (Memo.ofEntries es) (e, F, b, a, S) :=
      ⟨hcard, head_sum T hD hro hExtM hExtG hn hcard hV0⟩
    simp only [Expr.occS] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hhead
    · obtain ⟨cc, hc, hx⟩ := List.mem_flatMap.mp hmem
      have hcn := occS_child (Memo.ofEntries es) (SizeOf.sizeOf ro.2.1 + 1) ro.2.1 _ _ _ _
        (e, F, b, a, S) (by omega) hn cc hc
      have hcsz : SizeOf.sizeOf cc.1 < k := by have := kids_size_tot (Memo.ofEntries es) hc; omega
      have hccard : cc.2.2.2.2.card ≤ cc.2.2.1 := by
        rcases hbo : e.bodyOp? with _ | ⟨l, body⟩
        · rw [kids_plain _ hbo] at hc
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
          exact hcard
        · have hpe := Expr.parts_of_bodyOp hbo
          obtain ⟨al, ab, hap⟩ := parts_two (a := a) (by rw [hl, hpe]; rfl)
          rw [kids_body_tot _ hbo hap] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hcard
          · have h1 := hV0 0 l al (by simp [hpe]) (by simp [hap]) (Or.inr rfl)
            have h2 := card_bodyFrames_le (Memo.ofEntries es) e l S
            exact h2.trans h1
      exact ih cc.1 cc.2.2.1 cc.2.2.2.1 cc.2.1 cc.2.2.2.2 hcn hcsz hccard n hx

/-! ## The arguments -/

/-- Every occurrence of the trees of the definitions after `d` is as the claim says. -/
def HigherOk {c : Ctx} {A : Annotations} {L : Limits} (es : List Entry)
    (I : Nat → Finset Instance) (d : Nat) : Prop :=
  ∀ (d'' : Nat) (D'' : Definition), c.prog.definitions[d'']? = some D'' →
      c.prog.dnum A d < c.prog.dnum A d'' →
    ∀ ro'' ∈ D''.rootsOf A d'', ∀ n ∈ rootNodes (Memo.ofEntries es) (I d'')
      (c.prog.framesOf A L.rows d'') ro'', NodeOk (Memo.ofEntries es) n

theorem appNode_le {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d l : Nat}
    (hall : HigherOk (c := c) (A := A) (L := L) es I d) {d'' : Nat} {D'' : Definition}
    (hD'' : c.prog.definitions[d'']? = some D'') {ro'' : Option Nat × Expr × Ann}
    (hro'' : ro'' ∈ D''.rootsOf A d'') {n : Nd}
    (hn : n ∈ rootNodes (Memo.ofEntries es) (I d'') (c.prog.framesOf A L.rows d'') ro'') :
    appNode (Memo.ofEntries es) d l n ≤ appTe d l n.1 n.2.2.2.1 := by
  obtain ⟨e, F, b, a, S⟩ := n
  cases e
  case apply f nm args =>
    simp only [appNode, appTe]
    split
    · rename_i hf
      have hproj := occS_proj (Memo.ofEntries es) hn
      have hlt : c.prog.dnum A f < c.prog.dnum A d'' := by
        have := apply_lt T.setup.planned.haccepted.hscope hD'' (r := ro''.2)
          (List.mem_map_of_mem hro'') (c.prog.framesOf A L.rows d'') hproj (f := f) (n := nm)
          (args := args) rfl
        exact this
      have hdd : c.prog.dnum A d < c.prog.dnum A d'' := hf ▸ hlt
      obtain ⟨bl, hLong⟩ := occS_long (Memo.ofEntries es) _ _ _ _ _ _ _ _
        (root_long T.setup hD'' hro'') hn
      have hl : a.parts.length = (Expr.apply f nm args).parts.length := by
        cases hLong with | node hl _ _ => exact hl
      apply list_sum_le
      intro q hq
      have hqz := List.mem_of_mem_filter hq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hqz
      rw [List.getElem?_zip_eq_some] at hi
      have hp : (Expr.apply f nm args).parts[i]? = some q.1.2 := by
        simp [Expr.parts, hi.1]
      have hnp := occS_part (Memo.ofEntries es) (k := SizeOf.sizeOf ro''.2.1 + 1) (by omega) hn hl hp
        hi.2 (Or.inl rfl)
      exact (hall d'' D'' hD'' hdd ro'' hro'' _ hnp).2
    · exact Nat.le_refl _
  all_goals simp [appNode, appTe]

theorem appSum_le_argTotal {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) {d l : Nat}
    (hall : HigherOk (c := c) (A := A) (L := L) es I d) :
    appSum c.prog A L.rows (Memo.ofEntries es) I d l ≤ c.prog.argTotal A d l := by
  rw [argTotal_eq]
  unfold appSum
  apply list_sum_le
  rintro ⟨D'', d''⟩ hp
  have hD'' : c.prog.definitions[d'']? = some D'' := List.mem_zipIdx_iff_getElem?.mp hp
  apply list_sum_le
  intro ro hro
  calc ((rootNodes (Memo.ofEntries es) (I d'') (c.prog.framesOf A L.rows d'') ro).map
          (appNode (Memo.ofEntries es) d l)).sum
      ≤ ((rootNodes (Memo.ofEntries es) (I d'') (c.prog.framesOf A L.rows d'') ro).map
          fun n => appTe d l n.1 n.2.2.2.1).sum := by
        apply list_sum_le
        intro n hn
        exact appNode_le T hall hD'' hro hn
    _ = ((Expr.occFuel (SizeOf.sizeOf ro.2.1 + 1) (c.prog.framesOf A L.rows d'') false ro.2.2
          ro.2.1).map fun o => appTe d l o.1 o.2.2.2).sum := by
        rw [← occS_map (Memo.ofEntries es), List.map_map]
        rfl
    _ = ((Expr.occ 0 ro.2.2 ro.2.1).map fun o => appTe d l o.1 o.2.2.2).sum :=
        occFuel_sum_indep (fun e a => appTe d l e a) _ _ _ _ _ _

/-! ## The trees -/

theorem member_mem {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Every occurrence of every root of the program is as the claim says: the frames of its scope are no
more than it says, and the lengths of its values in them add up to no more than its total. -/
theorem all_nodes {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) (k : Nat)
    (hc : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d →
      (I d).card ≤ c.prog.framesOf A L.rows d) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro,
        NodeOk (Memo.ofEntries es) n := by
  have key : ∀ q : ℕ ×ₗ (ℕ ×ₗ ℕ), ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      k ≤ c.prog.dnum A d → ∀ ro ∈ D.rootsOf A d, toLex (c.prog.definitions.length - c.prog.dnum A d,
        toLex (ro.2.2.rank, ro.2.2.layer)) = q →
      ∀ n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro,
        NodeOk (Memo.ofEntries es) n := by
    intro q
    induction q using WellFoundedLT.induction with
    | _ q ih =>
      intro d D hD hkd ro hro hq
      have hExtM : ∀ (l : Nat) (m : MemberDecl), D.member l = some m →
          (A.member d l).Below ro.2.2 →
          vsum (Memo.ofEntries es) (rootFrames (I d) (some l)) m.expr ≤ (A.member d l).total := by
        intro l m hm hb
        obtain ⟨hmem, hlab⟩ := member_mem hm
        have hro' : (some l, m.expr, A.member d l) ∈ D.rootsOf A d :=
          mem_rootsOf.mpr (Or.inl ⟨m, hmem, by rw [hlab]⟩)
        have hlt : toLex (c.prog.definitions.length - c.prog.dnum A d,
            toLex ((A.member d l).rank, (A.member d l).layer)) < q := by
          rw [← hq]
          simp only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or]
          rcases hb with hb | ⟨hb1, hb2⟩
          · exact Or.inl hb
          · exact Or.inr ⟨hb1, hb2⟩
        have := ih _ hlt d D hD hkd _ hro' rfl
          (m.expr, c.prog.framesOf A L.rows d, false, A.member d l, rootFrames (I d) (some l))
          (occS_head_mem _ (Nat.succ_pos _) _ _ _ _ _)
        exact this.2
      have hExtG : ∀ l, ∑ i ∈ I d, argLen (Memo.ofEntries es) i l ≤ c.prog.argTotal A d l := by
        intro l
        refine (T.args d l).trans (appSum_le_argTotal T ?_)
        intro d'' D'' hD'' hdd ro'' hro'' n hn
        have hkd'' : k ≤ c.prog.dnum A d'' := le_trans hkd (by omega)
        have hlt : toLex (c.prog.definitions.length - c.prog.dnum A d'', toLex (ro''.2.2.rank, ro''.2.2.layer)) < q := by
          rw [← hq]
          have : d'' < c.prog.definitions.length := (List.getElem?_eq_some_iff.mp hD'').1
          have := c.prog.dnum_lt_length T.setup.planned.haccepted.hscope this
          simp only [Prod.Lex.toLex_lt_toLex]
          exact Or.inl (by omega)
        exact ih _ hlt d'' D'' hD'' hkd'' ro'' hro'' rfl n hn
      intro n hn
      exact inner_nodes T hD hro hExtM hExtG (SizeOf.sizeOf ro.2.1 + 1) ro.2.1
        (c.prog.framesOf A L.rows d) false ro.2.2 (rootFrames (I d) ro.1)
        (occS_head_mem _ (Nat.succ_pos _) _ _ _ _ _) (by omega)
        ((card_rootFrames _ _).trans (hc d D hD hkd)) n hn
  intro d D hD hkd ro hro
  exact key _ d D hD hkd ro hro rfl

/-- The totals (`hn` of `entries_le_bound`): every occurrence of a root has at most as many frames as it
says. -/
theorem totals_hn {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) (k : Nat)
    (hc : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d →
      (I d).card ≤ c.prog.framesOf A L.rows d) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro,
        n.2.2.2.2.card ≤ n.2.1 :=
  fun d D hD hkd ro hro n hn => (all_nodes T k hc d D hD hkd ro hro n hn).1

/-- The sum invariant: the lengths of the values of an occurrence in the frames of its scope add up to
at most its total. -/
theorem totals_sum {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {I : Nat → Finset Instance} (T : Tot c A L es I) (k : Nat)
    (hc : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d →
      (I d).card ≤ c.prog.framesOf A L.rows d) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → k ≤ c.prog.dnum A d → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes (Memo.ofEntries es) (I d) (c.prog.framesOf A L.rows d) ro,
        ∑ Φ ∈ n.2.2.2.2, lenOf (Memo.ofEntries es ⟨Φ, n.1⟩) ≤ n.2.2.2.1.total :=
  fun d D hD hkd ro hro n hn => (all_nodes T k hc d D hD hkd ro hro n hn).2

end BoundProof

end Lemma.Ir
