module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.F_Given
public import Proofs.TypeSound.F_Read
public import Proofs.TypeSound.P_InstanceAt
public import Proofs.TypeSound.P_ReadsSup
public import Proofs.TypeSound.P_InstanceSite

/-! The framing lemma of `given`: the places that its rule reads are places of
the program in well-typed frames. -/

@[expose] public section

namespace Lemma.Ir

variable {mode : LengthMode}

open Classical

namespace FRGiven

theorem forces_framed {c : Ctx} {A : Annotations} {Mi : Memo} {Φ : Frame} {t : Thunk} {T : Ty}
    {n : Nat} {rs : List Place} {o : Outcome} (hF : Forces Mi t rs o)
    (hT : ThunkTyFor mode c.prog A Φ t T n) : ∀ r ∈ rs, FramedFor mode c A r := by
  cases hF with
  | ready => intro r hr; simp at hr
  | pending _ =>
    cases hT with
    | pending hf ho ht _ _ =>
      intro r hr
      simp at hr
      subst hr
      exact ⟨_, _, _, _, hf, ho, _, ht⟩

theorem instanceAt_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {p : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c Mi p i rs) : ∀ r ∈ rs, FramedFor mode c A r := by
  induction h with
  | root hq => intro r hr; simp at hr
  | @app q p' i j n l' e rs hi he hm hp hq ih =>
    have hiT := I.instanceAtTyped c A L Mi _ i rs hSet hSnd hi
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr
    · simp at hr
      subst hr
      obtain ⟨D, hD', rr, hrr, rfl, o, ho, hflag, rfl, f', args', hfa⟩ := ((LengthMode.structure_of_check hSet).agrees.2.2 _ _ _ _).1 he
      have hoccs : o ∈ D.occs A i.definition 0 := by
        unfold Definition.occs Definition.roots
        exact List.mem_flatMap.mpr ⟨rr.2, List.mem_map.mpr ⟨rr, hrr, rfl⟩, ho⟩
      have hocc := (LengthMode.structure_of_check hSet).shaped.occOfOccs hD' hoccs hflag
      obtain ⟨T, hTy⟩ := (LengthMode.structure_of_check hSet).typed.occ hocc (by rw [hfa]; simp [Expr.IsSizeOf])
      have hfr : FrameTyFor mode c.prog A (i.frameOf rr.1) ⟨i.definition, []⟩ [] := by
        cases rr.1 with
        | none => exact (I.frameOfInstance c.prog A i hiT).2
        | some l => exact (I.frameOfInstance c.prog A i hiT).1 l
      exact ⟨_, _, _, _, hfr, hocc, _, hTy⟩
  | @row q p' i r l k D m ts t rs rt hi hD' hmm hm ht hf hp hq ih =>
    have hiT := I.instanceAtTyped c A L Mi _ i rs hSet hSnd hi
    obtain ⟨hmem, hlab⟩ := member_mem_label hmm
    subst hlab
    have hout := memberOutcomeTy (LengthMode.structure_of_check hSet).typed hSnd I.frameOfInstance hiT hD' hmem hm
    simp only [OutcomeTyFor] at hout
    obtain ⟨E, -, hth⟩ := hout.listTy
    have htm : t ∈ ts := List.mem_of_getElem? ht
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · simp at hx
        subst hx
        have hocc := Occ.member (P := c.prog) (A := A) hD' hmem
        exact ⟨_, _, _, _, (I.frameOfInstance c.prog A i hiT).1 _, hocc, _,
          (((LengthMode.structure_of_check hSet).typed.2.2 _ D hD').2.1 m hmem).2.2.2.1⟩
    · exact forces_framed hf (hth t htm) x hx

theorem instancesAt_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {ps : List Key} {js : List Instance}
    {rs : List Place} (h : InstancesAt c Mi ps js rs) : ∀ r ∈ rs, FramedFor mode c A r := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hi _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact instanceAt_framed I hSet hSnd hi r hr
    · exact ih r hr

theorem pathRead_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c Mi q o rs) : ∀ r ∈ rs, FramedFor mode c A r := by
  cases h with
  | inst hi _ => exact instanceAt_framed I hSet hSnd hi
  | missing hi hmp hD hmm hg hb hr hq hM =>
    have hiT := I.instanceAtTyped c A L Mi _ _ _ hSet hSnd hi
    obtain ⟨hmem, hlab⟩ := member_mem_label hmm
    subst hlab
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact instanceAt_framed I hSet hSnd hi x hx
    · simp at hx
      subst hx
      have hocc := Occ.member (P := c.prog) (A := A) hD hmem
      exact ⟨_, _, _, _, (I.frameOfInstance c.prog A _ hiT).1 _, hocc, _,
        (((LengthMode.structure_of_check hSet).typed.2.2 _ _ hD).2.1 _ hmem).2.2.2.1⟩

theorem pathsRead_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsRead c Mi ks os rs) : ∀ r ∈ rs, FramedFor mode c A r := by
  induction h with
  | nil => intro r hr; simp at hr
  | cons hp _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact pathRead_framed I hSet hSnd hp r hr
    · exact ih r hr

theorem pathsReadW_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {w : Outcome} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c Mi w ks os rs) : ∀ r ∈ rs, FramedFor mode c A r := by
  induction h with
  | nil => intro r hr; simp at hr
  | read hok hp _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact pathRead_framed I hSet hSnd hp r hr
    · exact ih r hr
  | wrong hw _ ih => exact ih

theorem pathRead_typed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c Mi q o rs) : ∀ j, o = .val (.inst j) → InstTyFor mode c.prog A j := by
  cases h with
  | inst hi _ =>
    intro j hj
    cases hj
    exact I.instanceAtTyped c A L Mi _ _ _ hSet hSnd hi
  | missing => intro j hj; simp [Ctx.raise] at hj

theorem pathsRead_typed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} (h : PathsReadW c Mi w ks os rs)
    (hw : ∀ j, w ≠ .val (.inst j)) :
    ∀ j, (Outcome.val (.inst j)) ∈ os → InstTyFor mode c.prog A j := by
  induction h with
  | nil => intro j hj; simp at hj
  | read hok hp _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with hj | hj
    · exact pathRead_typed I hSet hSnd hp j hj.symm
    · exact ih j hj
  | wrong hw' _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with hj | hj
    · exact (hw j hj.symm).elim
    · exact ih j hj

theorem sizePlaces_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) {fs : List (Key × Nat × Nat × Int)}
    {os : List Outcome} {w : Outcome} {rj : List Place}
    (hj : PathsReadW c Mi w (fs.map (·.1)) os rj) (hwv : ∃ S h', w = .violation S h')
    (hu : ∀ f ∈ fs, ∃ (dd : Nat) (e : Expr), c.evidence.site f.1 = some dd ∧
      (c.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e) :
    ∀ p ∈ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os, FramedGFor mode c A p := by
  intro p hp
  obtain ⟨f, j, hmem, rfl⟩ := mem_sizePlaces_fs (g := fun f : Key × Nat × Nat × Int => (f.2.1, f.2.2.1)) hp
  obtain ⟨rs, hrs⟩ := pathsReadW_inst (g := fun f : Key × Nat × Nat × Int => f.1) hwv hj f j hmem
  obtain ⟨dd, e, hsd, he⟩ := hu f (List.of_mem_zip hmem).1
  have hdef := instanceAt_definition I (LengthMode.structure_of_check hSet) hSnd hrs dd hsd
  obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
  refine Or.inr ⟨f.2.1, f.2.2.1, j, rfl, I.instanceAtTyped c A L Mi _ _ _ hSet hSnd hrs, D, e, ?_, hsz⟩
  rw [hdef]; exact hD

mutual

theorem readsSup_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    {Φ : Frame} {i : Instance} {l : Nat} {T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi) (h : ReadsSup c Mi Φ i l Tm T rv rs o) :
    ∀ r ∈ rs, FramedGFor mode c A r := by
  cases h with
  | wrong _ => intro r hr; simp at hr
  | bool => intro r hr; simp at hr
  | num _ => intro r hr; simp at hr
  | text _ => intro r hr; simp at hr
  | amount hs hj hg ho =>
    cases hs with
    | amount hfit hne hu hd =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact FramedG.of_typed (pathsReadW_framed I hSet hSnd hj r hr)
    · exact sizePlaces_framed I hSet hSnd hj ⟨_, _, rfl⟩
        (fun f hf => by
          obtain ⟨dd, e, hsd, he, -⟩ := hu f hf
          exact ⟨dd, e, hsd, he⟩) r hr
  | ratio _ _ => intro r hr; simp at hr
  | range hs ha hb ho =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact readsSup_framed I hSet hSnd ha r hr
    · exact readsSup_framed I hSet hSnd hb r hr
  | list hs hr ho => exact readsItems_framed I hSet hSnd hr
  | rowsInst _ => intro r hr; simp at hr
  | rowsRow => intro r hr; simp at hr

theorem readsItems_framed (I : InfraFor mode) {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo}
    {Φ : Frame} {i : Instance} {l : Nat} {e : Elem} {xs : List ReqVal} {rs : List Place}
    {os : List Outcome} (hSet : mode.check c A L) (hSnd : SoundInFor mode c A Mi)
    (h : ReadsItems c Mi Φ i l Tm e xs rs os) : ∀ r ∈ rs, FramedGFor mode c A r := by
  cases h with
  | nil => intro r hr; simp at hr
  | cons hx hr =>
    intro r hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact readsSup_framed I hSet hSnd hx r hmem
    · exact readsItems_framed I hSet hSnd hr r hmem

end

end FRGiven

theorem framedFam_given (I : InfraFor mode) : FramedFamGFor mode Fam.given := by
  intro c A L Mi Φ Γ ns d e a T rs o hF hl hocc hP hstep
  obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = .given l fb := by
    cases e <;> first | exact ⟨_, _, rfl⟩ | exact hF.elim
  obtain ⟨hΓ, hns, ha, D, m, hD, hm, hmexpr, hml⟩ := (LengthMode.structure_of_check hl.setup).typed.given_root hocc
  subst hΓ hns
  have hnd := ((LengthMode.structure_of_check hl.setup).typed.2.2 d D hD).1.1
  have hmem : D.member l = some m := FGiven.member_eq hnd hm hml
  cases hP with
  | given hT hf =>
    obtain ⟨hw, hi, hdef, hlen0, hn0, hb0⟩ := hl.frame
    cases hstep with
    | givenPresent hb hr => intro r hr'; simp at hr'
    | givenBound hb hf' =>
      obtain ⟨d', p, args, hΦ⟩ : ∃ d' p args, Φ.instance = .mk d' p args := by
        cases h : Φ.instance with
        | mk d' p args => exact ⟨_, _, _, rfl⟩
      rw [hΦ] at hb hi hdef
      have hd' : d' = d := hdef
      subst hd'
      unfold Instance.argument at hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hxm := List.mem_of_find?_eq_some hx
      have hxl : x.1 = l := by simpa using List.find?_some hx
      cases hi with
      | mk hb'' hs' =>
        have hth := hs' x hxm D m hD (by rw [hxl]; exact hmem)
        exact fun r hr => FramedG.of_typed (FRGiven.forces_framed hf' hth r hr)
    | @givenSupplied Φ' l' fb' D' m' rv rr o' hb hD' hm' hr hs =>
      exact FRGiven.readsSup_framed I hl.setup hl.sound hs
    | @givenFallback Φ' l' e' o' hb hr hh =>
      obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
        have hlenfb : (some e').toList.length = a.parts.length := by
          simpa [Expr.parts] using (hocc.arity (LengthMode.structure_of_check hl.setup).shaped).symm
        match hpl : a.parts, hlenfb with
        | [pa], _ => exact ⟨pa, rfl⟩
      intro r hr'
      simp at hr'
      subst hr'
      exact FramedG.of_typed ⟨d, ⟨d, []⟩, pa, [], hl.frame, Occ.fallback hocc (by simp [hpa]), _, hf e' rfl⟩

end Lemma.Ir
