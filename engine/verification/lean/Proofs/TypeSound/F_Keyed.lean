module
public import Proofs.OccurrenceShape
public import Proofs.Math.NumericView
public import Proofs.TypeSound.Infra

/-! The local soundness of the keyed operations `unique`, `index` and `lookup`. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

namespace FKeyed

theorem violationOf_cases {S : List Source} {o : Outcome} (h : violationOf S = some o) :
    ∃ S' hS', o = .violation S' hS' := by
  unfold violationOf at h
  split at h
  · simp at h
  · cases h
    exact ⟨_, _, rfl⟩

theorem strict_cases {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) :
    (∃ S hS, o = .violation S hS) ∨
      ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some o := by
  unfold strict at h
  split at h
  · cases hm : os.mapM Outcome.value? with
    | none => rw [hm] at h; simp at h
    | some vs =>
      rw [hm] at h
      exact Or.inr ⟨vs, rfl, h⟩
  · exact Or.inl (violationOf_cases h)

theorem noValue_value? {o : Outcome} (h : o.NoValue) : o.value? = none := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation _ _ => rfl

/-- An outcome of a key part: a value of the part, or any violation. -/
def KP : Outcome → KeyPart → Prop
  | .val v, kp => KeyPartOk v kp
  | .violation .., _ => True

theorem valty_inst {P : Program} {A : Annotations} {Φ : Frame} {j : Instance} {E : Elem}
    {n : Nat} {s : Finset Nat} (h : ValTyFor mode P A Φ (.inst j) (.elem E) n)
    (hs : E.instDefs = some s) : InstTyFor mode P A j ∧ j.definition ∈ s := by
  cases E <;> simp [Elem.instDefs] at hs
  case inst S =>
    subst hs
    cases h with
    | scalar h => exact h.elim
    | inst hi hs' => exact ⟨hi, hs'⟩
  case row D =>
    subst hs
    cases h with
    | scalar h => exact h.elim
    | row hi hd _ => exact ⟨hi, by simp [hd]⟩

theorem keyMember_KP (I : InfraFor mode) {c : Ctx} {A : Annotations} {Mi : Memo}
    (hS : WellTyped c.prog A) (hSd : SoundInFor mode c A Mi) {j : Instance} (hj : InstTyFor mode c.prog A j)
    {D : Definition} {m : MemberDecl} {l : Nat} {e : Elem} {kp : KeyPart}
    (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (hty : m.ty = .elem e) (hkp : e.keyPart? = some kp) :
    ∀ o, Mi ⟨j.frame l, m.expr⟩ = some o → KP o kp := by
  intro o ho
  have hmem := List.mem_of_find?_eq_some hm
  have hok := (hS.2.2 _ D hD).2.1 m hmem
  have hF := (I.frameOfInstance _ _ j hj).1 l
  have := hSd _ o ho j.definition ⟨j.definition, []⟩ _ [] m.ty hF (Occ.member hD hmem)
    hok.2.2.2.1
  cases o with
  | violation _ _ => trivial
  | val v =>
    have hv : ValTyFor mode c.prog A (j.frame l) v m.ty (A.member j.definition m.label).length := this
    rw [hty] at hv
    cases e <;> simp [Elem.keyPart?, Elem.part?] at hkp <;> subst hkp <;>
      cases hv with
      | scalar h => first | exact h | (rename_i r; cases r <;> exact h)

/-- The places of the members of the labels `labels` and the key parts `g` gives their members are
related by `X` when every member with a key part is. -/
theorem labels_forall₂ {j : Instance} {D : Definition} (g : MemberDecl → Option KeyPart)
    (X : Place → KeyPart → Prop)
    (hX : ∀ l m kp, D.member l = some m → g m = some kp → X ⟨j.frame l, m.expr⟩ kp)
    (labels : List Nat) {places : List Place} {ps : List KeyPart}
    (h1 : labels.mapM (fun l => (D.member l).map fun m => (⟨j.frame l, m.expr⟩ : Place)) =
      some places)
    (h2 : labels.mapM (fun l => (D.member l).bind g) = some ps) :
    List.Forall₂ X places ps := by
  induction labels generalizing places ps with
  | nil =>
    simp at h1 h2
    subst h1 h2
    exact List.Forall₂.nil
  | cons l ls ih =>
    cases hm : D.member l with
    | none => simp [hm] at h1
    | some m =>
      simp only [List.mapM_cons, hm, Option.map_some, Option.bind_some] at h1 h2
      cases hr1 : ls.mapM (fun l => (D.member l).map fun m => (⟨j.frame l, m.expr⟩ : Place)) with
      | none => rw [hr1] at h1; simp at h1
      | some pl =>
        cases hk : g m with
        | none => rw [hk] at h2; simp at h2
        | some kp =>
          cases hr2 : ls.mapM (fun l => (D.member l).bind g) with
          | none => rw [hk, hr2] at h2; simp at h2
          | some ks =>
            rw [hr1] at h1
            rw [hk, hr2] at h2
            simp at h1 h2
            subst h1 h2
            exact List.Forall₂.cons (hX l m kp hm hk) (ih hr1 hr2)

theorem labels_KP (I : InfraFor mode) {c : Ctx} {A : Annotations} {Mi : Memo}
    (hS : WellTyped c.prog A) (hSd : SoundInFor mode c A Mi) {j : Instance} (hj : InstTyFor mode c.prog A j)
    {D : Definition} (hD : c.prog.definitions[j.definition]? = some D)
    (g : MemberDecl → Option KeyPart)
    (hg : ∀ m kp, g m = some kp → ∃ e, m.ty = .elem e ∧ e.keyPart? = some kp)
    (labels : List Nat) {places : List Place} {ps : List KeyPart}
    (h1 : labels.mapM (fun l => (D.member l).map fun m => (⟨j.frame l, m.expr⟩ : Place)) =
      some places)
    (h2 : labels.mapM (fun l => (D.member l).bind g) = some ps) :
    List.Forall₂ (fun π kp => ∀ o, Mi π = some o → KP o kp) places ps :=
  labels_forall₂ g _ (fun _ m kp hm hk => by
    obtain ⟨e, hty, hk'⟩ := hg m kp hk
    exact keyMember_KP I hS hSd hj hD hm hty hk') labels h1 h2

/-- The places of the key of an instance and the parts of the key of its definition are related by
`X` when every member of the key, of a type of an element with a key part, is. -/
theorem keyPlaces_forall₂ {P : Program} {j : Instance} {D : Definition}
    (hD : P.definitions[j.definition]? = some D) (X : Place → KeyPart → Prop)
    (hX : ∀ l m e kp, D.member l = some m → m.ty = .elem e → e.keyPart? = some kp →
      X ⟨j.frame l, m.expr⟩ kp)
    {ps : List KeyPart} {places : List Place} (hkp : D.keyParts = some ps)
    (hpl : keyPlaces P j = some places) : List.Forall₂ X places ps := by
  simp only [keyPlaces, hD, Option.bind_some] at hpl
  refine labels_forall₂
    (fun m => match m.ty with
      | .elem e => e.keyPart?
      | _ => none) X (fun l m kp hm h => ?_) D.key hpl hkp
  cases hty : m.ty with
  | elem e => rw [hty] at h; exact hX l m e kp hm hty h
  | list e => rw [hty] at h; simp at h
  | keyed s ps => rw [hty] at h; simp at h

theorem keyPlaces_KP (I : InfraFor mode) {c : Ctx} {A : Annotations} {Mi : Memo}
    (hS : WellTyped c.prog A) (hSd : SoundInFor mode c A Mi) {j : Instance} (hj : InstTyFor mode c.prog A j)
    {D : Definition} (hD : c.prog.definitions[j.definition]? = some D) {ps : List KeyPart}
    {places : List Place} (hkp : D.keyParts = some ps) (hpl : keyPlaces c.prog j = some places) :
    List.Forall₂ (fun π kp => ∀ o, Mi π = some o → KP o kp) places ps :=
  keyPlaces_forall₂ hD _ (fun _ _ _ _ hm hty hk => keyMember_KP I hS hSd hj hD hm hty hk) hkp hpl

theorem gets_KP {M : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) {kps : List KeyPart}
    (hF : List.Forall₂ (fun π kp => ∀ o, M π = some o → KP o kp) ps kps) :
    List.Forall₂ KP os kps := by
  induction h generalizing kps with
  | nil =>
    cases hF
    exact List.Forall₂.nil
  | @cons π ps o os hm _ ih =>
    cases hF with
    | cons hk hrest => exact List.Forall₂.cons (hk o hm) (ih hrest)

theorem kp_values {oks : List Outcome} {ps : List KeyPart} (h : List.Forall₂ KP oks ps) :
    ∀ {ks : List Value}, oks.mapM Outcome.value? = some ks → List.Forall₂ KeyPartOk ks ps := by
  induction h with
  | nil =>
    intro ks hm
    simp at hm
    subst hm
    exact List.Forall₂.nil
  | @cons o kp oks ps hk hr ih =>
    intro ks hm
    cases o with
    | violation _ _ => simp [Outcome.value?] at hm
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at hm
      cases hm' : oks.mapM Outcome.value? with
      | none => rw [hm'] at hm; simp at hm
      | some ks' =>
        rw [hm'] at hm
        simp at hm
        subst hm
        exact List.Forall₂.cons hk (ih hm')

/-- The flat list of values that rows are. -/
def flat (rows : List (Instance × List Value)) : List Value :=
  rows.flatMap fun r => .inst r.1 :: r.2

theorem parseRows_flat (P : Program) (rows : List (Instance × List Value)) :
    ∀ fuel, rows.length ≤ fuel → (∀ r ∈ rows, P.keyLen r.1.definition = some r.2.length) →
      P.parseRows fuel (flat rows) = some rows := by
  induction rows with
  | nil =>
    intro fuel _ _
    cases fuel <;> simp [flat, Program.parseRows]
  | cons r rows ih =>
    intro fuel hf hl
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hr := hl r (by simp)
      have hflat : flat (r :: rows) = .inst r.1 :: (r.2 ++ flat rows) := by simp [flat]
      rw [hflat]
      simp only [Program.parseRows]
      have hlen : ¬ (r.2 ++ flat rows).length < r.2.length := by
        simp
      simp only [hr, Option.bind_some, hlen, ↓reduceIte]
      rw [List.drop_left' rfl, List.take_left' rfl,
        ih f (by simpa using hf) (fun x hx => hl x (by simp [hx]))]
      rfl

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

theorem keyLen_eq {P : Program} {s : Finset Nat} {ps : List KeyPart} (hk : KeyParts P s ps)
    {d : Nat} (hd : d ∈ s) : P.keyLen d = some ps.length := by
  obtain ⟨D, hD, -, hkp⟩ := hk.2 d hd
  unfold Definition.keyParts at hkp
  simp [Program.keyLen, hD, (mapM_length hkp).symm]

theorem keys_typed (I : InfraFor mode) {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame}
    (hS : WellTyped c.prog A) (hSd : SoundInFor mode c A Mi) {E : Elem} {s : Finset Nat} {ps : List KeyPart}
    (hs : E.instDefs = some s) (hk : KeyParts c.prog s ps) {ts : List Thunk}
    {rs : List Place} {os : List Outcome}
    (hts : ∀ t ∈ ts, ThunkTyFor mode c.prog A Φ t (.elem E) 0) (h : Keys c Mi ts rs os) :
    ∀ vs, os.mapM Outcome.value? = some vs → ∃ rows : List (Instance × List Value),
        vs = flat rows ∧ rows.length ≤ ts.length ∧
        ∀ r ∈ rows, InstTyFor mode c.prog A r.1 ∧ r.1.definition ∈ s ∧
          List.Forall₂ KeyPartOk r.2 ps ∧ c.prog.keyLen r.1.definition = some r.2.length := by
  induction h with
  | nil =>
    intro vs hm
    refine ⟨[], ?_, by simp, by simp⟩
    simp at hm
    subst hm
    rfl
  | @cons t rest j pl rt rr oks os hf hp hkp hr ih =>
    have hts' : ∀ t' ∈ rest, ThunkTyFor mode c.prog A Φ t' (.elem E) 0 :=
      fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    have ih2 := ih hts'
    have hty := I.forcesTyped c A Mi Φ t (.elem E) 0 rt _ hSd hf (hts t (by simp))
    obtain ⟨hj, hjs⟩ := valty_inst hty hs
    obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ hjs
    have hF := keyPlaces_KP I hS hSd hj hD hkpD hp
    have g2 := gets_KP hkp hF
    intro vs hm
    simp only [List.mapM_cons, Outcome.value?, List.mapM_append] at hm
    cases hA : oks.mapM Outcome.value? with
    | none => rw [hA] at hm; simp at hm
    | some ks =>
      cases hB : os.mapM Outcome.value? with
      | none => rw [hA, hB] at hm; simp at hm
      | some vs' =>
        rw [hA, hB] at hm
        simp at hm
        subst hm
        obtain ⟨rows, hrows, hlen, hall⟩ := ih2 vs' hB
        have hko := kp_values g2 hA
        refine ⟨(j, ks) :: rows, by simp [flat, hrows], by simpa using hlen, ?_⟩
        intro r hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · refine ⟨hj, hjs, hko, ?_⟩
          rw [keyLen_eq hk hjs]
          simp [hko.length_eq]
        · exact hall r hr'
  | @none t rest o rt rr os hf hn hr ih =>
    intro vs hm
    simp only [List.mapM_cons, noValue_value? hn] at hm
    simp at hm

theorem part_ordered {x y : Value} {kp : KeyPart} (hx : KeyPartOk x kp)
    (hy : KeyPartOk y kp) : KeyOrdered [x] [y] := by
  refine List.Forall₂.cons ?_ List.Forall₂.nil
  cases kp with
  | plain h =>
    cases h with
    | boolean =>
      obtain ⟨a, rfl⟩ := ofElem_boolean.mp hx
      obtain ⟨b, rfl⟩ := ofElem_boolean.mp hy
      simp [opCmp, scOf, view, Sc.cmp]
    | text =>
      obtain ⟨a, rfl, -⟩ := ofElem_text.mp hx
      obtain ⟨b, rfl, -⟩ := ofElem_text.mp hy
      simp [opCmp, scOf, view, Sc.cmp]
    | number =>
      have ho := opCmp_isSome (E := .number) (.inl rfl) hx hy
      rcases ofElem_number.mp hx with ⟨_,rfl,-⟩ | ⟨_,rfl,-⟩ <;>
        rcases ofElem_number.mp hy with ⟨_,rfl,-⟩ | ⟨_,rfl,-⟩ <;> exact ho
    | measure m =>
      have ho := opCmp_isSome (E := .measure m) (.inr ⟨m,rfl⟩) hx hy
      rcases ofElem_measure.mp hx with ⟨_,rfl,-⟩ | ⟨_,_,-,rfl,-⟩ <;>
        rcases ofElem_measure.mp hy with ⟨_,rfl,-⟩ | ⟨_,_,-,rfl,-⟩ <;> exact ho
  | range h =>
    cases h with
    | boolean => exact hx.elim
    | text => exact hx.elim
    | number =>
      cases x with
      | range lo hi =>
        cases y with
        | range lo' hi' =>
          obtain ⟨h1, -⟩ := hx
          obtain ⟨h1', -⟩ := hy
          exact opCmp_isSome (Or.inl rfl) h1 h1'
        | _ => exact hy.elim
      | _ => exact hx.elim
    | measure m =>
      cases x with
      | range lo hi =>
        cases y with
        | range lo' hi' =>
          obtain ⟨h1, -⟩ := hx
          obtain ⟨h1', -⟩ := hy
          exact opCmp_isSome (Or.inr ⟨m, rfl⟩) h1 h1'
        | _ => exact hy.elim
      | _ => exact hx.elim

theorem keyOrdered_of {ps : List KeyPart} {a b : List Value}
    (ha : List.Forall₂ KeyPartOk a ps) (hb : List.Forall₂ KeyPartOk b ps) : KeyOrdered a b := by
  induction ha generalizing b with
  | nil =>
    cases hb
    exact List.Forall₂.nil
  | @cons x kp xs ps' hx hr ih =>
    cases hb with
    | cons hy hr' =>
      refine List.Forall₂.cons ?_ (ih hr')
      have := part_ordered hx hy
      cases this with
      | cons h _ => exact h

theorem length_flat (rows : List (Instance × List Value)) : rows.length ≤ (flat rows).length := by
  induction rows with
  | nil => simp [flat]
  | cons r rows ih => simp [flat] at ih ⊢; omega

theorem keyedOut_cases {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value} {o : Outcome}
    (h : keyedOut c Φ idx vs = some o) :
    ∃ rows, c.prog.parseRows vs.length vs = some rows ∧
      ((∃ S hS, o = .violation S hS) ∨ (idx = false ∧ ∃ b, o = .val (.bool b)) ∨
        (idx = true ∧ Distinct rows ∧ o = .val (.keyed rows))) := by
  unfold keyedOut at h
  cases hp : c.prog.parseRows vs.length vs with
  | none => rw [hp] at h; simp at h
  | some rows =>
    rw [hp] at h
    simp only [Option.bind_some] at h
    refine ⟨rows, rfl, ?_⟩
    by_cases h1 : emptyParts rows ≠ [] ∨ (idx = true ∧ ¬ Distinct rows)
    · simp only [h1, ↓reduceIte] at h
      exact Or.inl (violationOf_cases h)
    · simp only [h1, ↓reduceIte] at h
      have h1' : ¬ (idx = true ∧ ¬ Distinct rows) := fun hh => h1 (Or.inr hh)
      by_cases h2 : Distinct rows
      · simp only [h2, ↓reduceIte] at h
        cases idx
        · right; left; exact ⟨rfl, _, (Option.some.inj h).symm⟩
        · right; right; exact ⟨rfl, h2, (Option.some.inj h).symm⟩
      · simp only [h2, ↓reduceIte] at h
        cases idx
        · right; left; exact ⟨rfl, _, (Option.some.inj h).symm⟩
        · exact absurd ⟨rfl, h2⟩ h1'

/-- The outcome that `unique` or `index` gives, from the typed elements and the outcomes of the
keys that `Keys` reads. -/
theorem keyed_core (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    (hS : mode.check c A L) (hSd : SoundInFor mode c A Mi) {E : Elem} {s : Finset Nat} {ps : List KeyPart}
    (hs : E.instDefs = some s) (hk : KeyParts c.prog s ps) {ts : List Thunk}
    {rs : List Place} {os : List Outcome}
    (hts : ∀ t ∈ ts, ThunkTyFor mode c.prog A Φ t (.elem E) 0) (h : Keys c Mi ts rs os) {idx : Bool}
    {o : Outcome} (ho : strict os (keyedOut c Φ idx) = some o) :
    (∃ S hS, o = .violation S hS) ∨
      (idx = false ∧ ∃ b, o = .val (.bool b)) ∨
      (idx = true ∧ ∃ rows, o = .val (.keyed rows) ∧ rows.length ≤ ts.length ∧ Distinct rows ∧
        ∀ r ∈ rows, InstTyFor mode c.prog A r.1 ∧ r.1.definition ∈ s ∧ List.Forall₂ KeyPartOk r.2 ps) := by
  have g2 := keys_typed I (LengthMode.structure_of_check hS).typed hSd hs hk hts h
  rcases strict_cases ho with ⟨S, hS', rfl⟩ | ⟨vs, hm, hf⟩
  · exact Or.inl ⟨S, hS', rfl⟩
  · obtain ⟨rows, hrows, hcases⟩ := keyedOut_cases hf
    obtain ⟨rows', hv, hlen, hall⟩ := g2 vs hm
    have hp : c.prog.parseRows vs.length vs = some rows' := by
      subst hv
      exact parseRows_flat c.prog rows' _ (length_flat rows') (fun r hr => (hall r hr).2.2.2)
    rw [hp] at hrows
    cases hrows
    rcases hcases with h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, _, h3, hlen, h2,
        fun r hr => ⟨(hall r hr).1, (hall r hr).2.1, (hall r hr).2.2.1⟩⟩)

/-- The list operand of `unique` or `index`: its elements are typed. -/
theorem operand_list {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e l : Expr} {a al : Ann} {E : Elem}
    (hL : LocalHypFor mode c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a) (he : e.parts = [l])
    (hap : a.parts = [al]) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hl : Typed c.prog Γ l (.list E)) {ts : List Thunk} {v : Value}
    (hm : Mi ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts) :
    mode.fits ts.length al.length ∧ ∀ t ∈ ts, ThunkTyFor mode c.prog A Φ t (.elem E) 0 := by
  have hp : (l, al) ∈ e.parts.zip a.parts := by rw [he, hap]; simp
  have := hL.sound _ _ hm d Γ al ns _ hL.frame (Occ.part hocc hp hn hg) hl
  have hv : ValTyFor mode c.prog A Φ v (.list E) al.length := this
  obtain ⟨u, hu, hl, h⟩ := hv.asList
  rw [hva] at hu
  cases hu
  exact ⟨hl, h⟩

def Fam.uniqueOnly : Expr → Prop
  | .unique _ => True
  | _ => False

def Fam.indexOnly : Expr → Prop
  | .index _ => True
  | _ => False

def Fam.lookupOnly : Expr → Prop
  | .lookup .. => True
  | _ => False

end FKeyed

open FKeyed in
theorem soundFam_unique (I : InfraFor mode) : SoundFamFor mode FKeyed.Fam.uniqueOnly := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hL hOcc hTP hStep
  obtain ⟨l, rfl⟩ : ∃ l, e = .unique l := by
    cases e <;> first | exact ⟨_, rfl⟩ | exact absurd hF (by simp [FKeyed.Fam.uniqueOnly])
  have hS := hL.setup
  cases hTP with
  | unique hl hs hk =>
  have hlen := hOcc.arity (LengthMode.structure_of_check hS).shaped
  obtain ⟨al, hap⟩ := List.length_eq_one_iff.mp (by simpa [Expr.parts] using hlen)
  cases hStep with
  | unique hlm hva h ho =>
    obtain ⟨-, hts⟩ := operand_list hL hOcc rfl hap rfl (by simp [Expr.IsGiven]) hl hlm hva
    rcases keyed_core I hS hL.sound hs hk hts h ho with ⟨S, hS', rfl⟩ | ⟨-, b, rfl⟩ | ⟨h1, -⟩
    · trivial
    · exact ValTy.scalar (by trivial)
    · cases h1
  | @uniqueNone _ _ o hlm hn =>
    cases o with
    | val v => exact absurd rfl (hn v)
    | violation _ _ => trivial

open FKeyed in
theorem soundFam_index (I : InfraFor mode) : SoundFamFor mode FKeyed.Fam.indexOnly := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hL hOcc hTP hStep
  obtain ⟨l, rfl⟩ : ∃ l, e = .index l := by
    cases e <;> first | exact ⟨_, rfl⟩ | exact absurd hF (by simp [FKeyed.Fam.indexOnly])
  have hS := hL.setup
  cases hTP with
  | index hl hs hk hw =>
  have hlen := hOcc.arity (LengthMode.structure_of_check hS).shaped
  obtain ⟨al, hap⟩ := List.length_eq_one_iff.mp (by simpa [Expr.parts] using hlen)
  have hlal : mode.fits al.length a.length := LengthMode.of_bound hS fun bounded =>
    I.self_bound bounded hOcc al hap
  cases hStep with
  | index hlm hva h ho =>
    obtain ⟨hlt, hts⟩ := operand_list hL hOcc rfl hap rfl (by simp [Expr.IsGiven]) hl hlm hva
    rcases keyed_core I hS hL.sound hs hk hts h ho with ⟨S, hS', rfl⟩ |
      ⟨h1, -⟩ | ⟨-, rows, rfl, hlen', hd, hall⟩
    · trivial
    · cases h1
    · exact ValTy.keyed (LengthMode.trans (LengthMode.of_le hlen') (LengthMode.trans hlt hlal)) hd
        (fun x hx y hy => keyOrdered_of (hall x hx).2.2 (hall y hy).2.2)
        (fun r hr => (hall r hr).1) (fun r hr => (hall r hr).2.1)
        (fun r hr => (hall r hr).2.2)
  | @indexNone _ _ o hlm hn =>
    cases o with
    | val v => exact absurd rfl (hn v)
    | violation _ _ => trivial

namespace FKeyed

theorem gets_values {M : Memo} {ps : List Place} {os : List Outcome}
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
      | none => rw [hm'] at hm; simp at hm
      | some vs' =>
        rw [hm'] at hm
        simp at hm
        subst hm
        exact List.Forall₂.cons hmem (ih hm')

theorem exists_mem_zip {α β : Type} {xs : List α} {ys : List β} (h : ys.length = xs.length)
    {x : α} (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨ys[i], List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩⟩

/-- The outcome of a part of an expression that holds no binder, at the place of the part. -/
theorem part_ty {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e : Expr} {a : Ann} {ps : List Expr}
    (H : LocalHypFor mode c A L Mi Φ Γ ns) (ho : Occ c.prog A d Γ ns e a) (hps : e.parts = ps)
    (hl : a.parts.length = ps.length) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) {x : Expr}
    (hx : x ∈ ps) {T : Ty} {o : Outcome} (hT : Typed c.prog Γ x T) (hm : Mi ⟨Φ, x⟩ = some o) :
    ∃ n, OutcomeTyFor mode c.prog A Φ T n o := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hp : (ps[i], a.parts[i]'(by omega)) ∈ e.parts.zip a.parts := by
    subst hps
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  exact ⟨_, H.sound _ _ hm d Γ _ ns T H.frame (Occ.part ho hp hn hg) hT⟩

theorem lookupOut_cases {c : Ctx} {Φ : Frame} {vs : List Value} {o : Outcome}
    (h : lookupOut c Φ vs = some o) :
    ∃ rows vs', vs = .keyed rows :: vs' ∧
      ((∃ S hS, o = .violation S hS) ∨ ∃ r key, (r, key) ∈ rows ∧ o = .val (.inst r)) := by
  cases vs with
  | nil => simp [lookupOut] at h
  | cons v vs' =>
    cases v with
    | keyed rows =>
      refine ⟨rows, vs', rfl, ?_⟩
      unfold lookupOut at h
      dsimp only at h
      cases hm : vs'.mapM scOf with
      | none => rw [hm] at h; simp at h
      | some ks' =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq] at h
        by_cases hh : ∃ r, ∃ key, (r, key) ∈ rows ∧ List.Forall₂ partMatches key ks'
        · simp only [hh, ↓reduceDIte] at h
          obtain ⟨key, hkey, -⟩ := hh.choose_spec
          exact Or.inr ⟨_, key, hkey, h.symm⟩
        · simp only [hh, ↓reduceDIte] at h
          exact Or.inl ⟨_, _, h.symm⟩
    | _ => simp [lookupOut] at h

end FKeyed

open FKeyed in
theorem soundFam_lookup : SoundFamFor mode FKeyed.Fam.lookupOnly := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hL hOcc hTP hStep
  obtain ⟨t, ks, rfl⟩ : ∃ t ks, e = .lookup t ks := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hF (by simp [FKeyed.Fam.lookupOnly])
  have hS := hL.setup
  cases hTP with
  | lookup ht hl hk hw =>
  have hlen := hOcc.arity (LengthMode.structure_of_check hS).shaped
  have hlen' : a.parts.length = (t :: ks).length := by simpa [Expr.parts] using hlen
  have hpt := fun {x} (hx : x ∈ t :: ks) {T' : Ty} {o' : Outcome} (hT : Typed c.prog Γ x T')
    (hm : Mi ⟨Φ, x⟩ = some o') =>
    part_ty hL hOcc (ps := t :: ks) rfl hlen' rfl (by simp [Expr.IsGiven]) hx hT hm
  cases hStep with
  | lookup h ho =>
    rcases strict_cases ho with ⟨S, hS, rfl⟩ | ⟨vs, hm, hf⟩
    · trivial
    · obtain ⟨rows, vs', rfl, hcases⟩ := lookupOut_cases hf
      have hF2 := gets_values h hm
      cases hF2 with
      | cons h0 _ =>
        obtain ⟨n, hn⟩ := hpt (by simp) ht h0
        have hv : ValTyFor mode c.prog A Φ (.keyed rows) (.keyed _ _) n := hn
        cases hv with
        | keyed _ _ _ hi hs _ =>
          rcases hcases with ⟨S, hS, rfl⟩ | ⟨r, key, hr, rfl⟩
          · trivial
          · exact ValTy.inst (hi (r, key) hr) (hs (r, key) hr)

/-- The local soundness of the keyed operations. -/
theorem soundFam_keyed (I : InfraFor mode) : SoundFamFor mode Fam.keyed := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hL hOcc hTP hStep
  cases e with
  | unique l => exact soundFam_unique I c A L Mi Φ Γ ns d (.unique l) a T rs o trivial hL hOcc hTP hStep
  | index l => exact soundFam_index I c A L Mi Φ Γ ns d (.index l) a T rs o trivial hL hOcc hTP hStep
  | lookup t ks => exact soundFam_lookup c A L Mi Φ Γ ns d (.lookup t ks) a T rs o trivial hL hOcc hTP hStep
  | _ => exact hF.elim

end Lemma.Ir
