module
public import Proofs.BoundTotals
public import Proofs.BoundCoverMain
public import Proofs.TypeSound.Main5

/-! The length bound of the answer (`Program.bound`), the assembly, the first part: the frames of the
nodes are well typed for the scope of their occurrence, so that the value of a place of a node has at
most as many elements as the evidence of the node says. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

theorem lenOf_valTy {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty} {n : Nat}
    (h : ValTy P A Φ v T n) : lenOf (some (.val v)) ≤ n := by
  cases h with
  | scalar h =>
    cases v <;> simp_all [lenOf, Value.asList?, Value.OfElem]
  | list hl _ => simpa [lenOf, Value.asList?] using hl
  | keyed hl _ _ _ _ _ => simpa [lenOf, Value.asList?] using hl
  | keyedList hl _ _ => simpa [lenOf, Value.asList?] using hl
  | inst _ _ => simp [lenOf, Value.asList?]
  | row _ _ _ => simp [lenOf, Value.asList?]

theorem typed_part {P : Program} {Γ : Scope} {e p : Expr} {T : Ty} (hT : Typed P Γ e T)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hp : p ∈ e.parts) : ∃ T', Typed P Γ p T' := by
  obtain ⟨T', -, hP⟩ := Typed.principal hT
  exact parts_typed hP hn hg hp

theorem typed_given {P : Program} {Γ : Scope} {l : Nat} {fb : Option Expr} {f : Expr} {T : Ty}
    (hT : Typed P Γ (.given l fb) T) (hp : f ∈ fb.toList) : ∃ T', Typed P Γ f T' := by
  obtain ⟨T', -, hP⟩ := Typed.principal hT
  cases hP with
  | given hT1 hf =>
    have hf' : fb = some f := by cases fb <;> simp_all
    exact ⟨_, hf f hf'⟩

/-- What a node has: an occurrence, with a typed expression, evidence of its shape, and frames that
are well typed for its scope. -/
def NodeInv (c : Ctx) (A : Annotations) (d : Nat) (ν : Expr × Nat × Bool × Ann × Finset Frame) : Prop :=
  ∃ (Γ : Scope) (ns : List Nat), Occ c.prog A d Γ ns ν.1 ν.2.2.2.1 ∧
    (∃ T, Typed c.prog Γ ν.1 T) ∧ Ann.Fits ν.2.2.2.1 ν.1 ∧
    ∀ Φ ∈ ν.2.2.2.2, FrameTy c.prog A Φ Γ ns

section

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

theorem kids_inv (hS : Setup c A L) {M : Memo} (hsnd : SoundIn c A M) (hlit : LitMemo M)
    {d : Nat} {Γ : Scope} {ns : List Nat} {e : Expr} {a : Ann} {S : Finset Frame} {F : Nat} {b : Bool}
    (ho : Occ c.prog A d Γ ns e a) (hT : ∃ T, Typed c.prog Γ e T) (hF : Ann.Fits a e)
    (hS' : ∀ Φ ∈ S, FrameTy c.prog A Φ Γ ns) :
    ∀ k ∈ Expr.kids M S F b a e, ∃ (Γ' : Scope) (ns' : List Nat),
      Occ c.prog A d Γ' ns' k.1 k.2.1 ∧ (∃ T, Typed c.prog Γ' k.1 T) ∧ Ann.Fits k.2.1 k.1 ∧
      ∀ Φ ∈ k.2.2.2.2, FrameTy c.prog A Φ Γ' ns' := by
  obtain ⟨T, hT⟩ := hT
  intro k hk
  rcases hb : e.bodyOp? with _ | ⟨l, bd⟩
  · -- no body
    unfold Expr.kids at hk
    rw [hb] at hk
    simp only at hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    have hpe : p.1 ∈ e.parts := (List.of_mem_zip hp).1
    have hfit : Ann.Fits p.2 p.1 := by
      cases hF with
      | node hl h =>
        have := h (p.2, p.1) (by rw [← List.zip_swap]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact this
    by_cases hg : e.IsGiven
    · obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = Expr.given l fb := by
        cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hg (by simp [Expr.IsGiven])
      have hpe' : p.1 ∈ fb.toList := by simpa [Expr.parts] using hpe
      obtain ⟨T', hT'⟩ := typed_given hT hpe'
      exact ⟨Γ, ns, Occ.fallback ho (by simpa [Expr.parts] using hp), ⟨T', hT'⟩, hfit, hS'⟩
    · obtain ⟨T', hT'⟩ := typed_part hT hb hg hpe
      exact ⟨Γ, ns, Occ.part ho hp hb hg, ⟨T', hT'⟩, hfit, hS'⟩
  · obtain ⟨al, ab, hap, hkids⟩ := kids_body (M := M) (S := S) (F := F) (b := b) hb hF
    rw [hkids] at hk
    obtain ⟨T1, -, hP⟩ := Typed.principal hT
    obtain ⟨E0, T0, hl, hbd⟩ := bodyOp_typed hP hb
    have hp := Expr.parts_of_bodyOp hb
    have hfl : Ann.Fits al l ∧ Ann.Fits ab bd := by
      cases hF with
      | node hl' h =>
        rw [hp, hap] at h
        exact ⟨h (al, l) (by simp), h (ab, bd) (by simp)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact ⟨Γ, ns, Occ.operand ho hb hap, ⟨_, hl⟩, hfl.1, hS'⟩
    · refine ⟨Γ.push (.elem E0), 0 :: ns, Occ.body ho hb hap hl hbd, ⟨_, hbd⟩, hfl.2, ?_⟩
      intro Φ' hΦ'
      unfold bodyFrames at hΦ'
      obtain ⟨Φ, hΦS, hΦ'⟩ := Finset.mem_biUnion.mp hΦ'
      have hFΦ := hS' Φ hΦS
      cases hM : M ⟨Φ, l⟩ with
      | none => rw [hM] at hΦ'; simp at hΦ'
      | some o =>
        rw [hM] at hΦ'
        cases o with
        | violation S1 h1 => simp at hΦ'
        | val v =>
          simp only at hΦ'
          cases hva : v.asList? with
          | none => rw [hva] at hΦ'; simp at hΦ'
          | some ts =>
            rw [hva] at hΦ'
            simp only [List.mem_toFinset] at hΦ'
            obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hΦ'
            have hv : ValTy c.prog A Φ v (.list E0) al.length :=
              hsnd ⟨Φ, l⟩ _ hM d Γ al ns _ hFΦ (Occ.operand ho hb hap) hl
            exact FIter.body_frame infra (op := e) ⟨hS, hFΦ, hsnd, hlit⟩ hl hv hva _
              (List.getElem_mem hi) (i + 1)

theorem occS_inv (hS : Setup c A L) {M : Memo} (hsnd : SoundIn c A M) (hlit : LitMemo M) {d : Nat} :
    ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) (Γ : Scope)
      (ns : List Nat), Occ c.prog A d Γ ns e a → (∃ T, Typed c.prog Γ e T) → Ann.Fits a e →
      (∀ Φ ∈ S, FrameTy c.prog A Φ Γ ns) →
      ∀ ν ∈ Expr.occS M k S F b a e, NodeInv c A d ν
  | 0, S, F, b, a, e, Γ, ns, ho, hT, hF, hS', ν, hν => by simp [Expr.occS] at hν
  | k + 1, S, F, b, a, e, Γ, ns, ho, hT, hF, hS', ν, hν => by
    rw [Expr.occS] at hν
    rcases List.mem_cons.mp hν with rfl | hν
    · exact ⟨Γ, ns, ho, hT, hF, hS'⟩
    · obtain ⟨k0, hk0, hν⟩ := List.mem_flatMap.mp hν
      obtain ⟨Γ', ns', ho', hT', hF', hS''⟩ := kids_inv hS hsnd hlit ho hT hF hS' k0 hk0
      exact occS_inv hS hsnd hlit k _ _ _ _ _ Γ' ns' ho' hT' hF' hS'' ν hν

theorem instTy_answer (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i)
    (hS : Setup c A L) : ∀ d, ∀ i ∈ answerInstances es d, InstTy c.prog A i := by
  intro d i hi
  obtain ⟨-, e, he, rfl⟩ := mem_answerInstances.mp hi
  rcases framed_all' hS hA hall e he with ⟨d', Γ', a', ns', hF, -, -⟩ | ⟨m, u, j, hp, hj, -⟩
  · cases hF with
    | mk _ hi _ _ _ _ => exact hi
  · rw [hp]
    exact hj

theorem rootNode_inv (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i)
    (hS : Setup c A L) {d : Nat} {D : Definition} (hD : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d) :
    ∀ ν ∈ rootNodes (Memo.ofEntries es) (answerInstances es d) (c.prog.framesOf A L.rows d) ro,
      NodeInv c A d ν := by
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS hA es.length
    rwa [List.take_length] at this
  have hlit : LitMemo (Memo.ofEntries es) := by
    have := lit_take hA es.length
    rwa [List.take_length] at this
  have hfit : Ann.Fits ro.2.2 ro.2.1 :=
    hS.planned.haccepted.hshaped d D hD ro.2 (List.mem_map_of_mem hro)
  have hfr : ∀ Φ ∈ rootFrames (answerInstances es d) ro.1,
      FrameTy c.prog A Φ ⟨d, []⟩ [] := by
    intro Φ hΦ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hΦ
    have hdef := (mem_answerInstances.mp hi).1
    have hit := instTy_answer hA hall hS d i hi
    have h1 := infra.frameOfInstance c.prog A i hit
    rw [hdef] at h1
    cases hro' : ro.1 with
    | none => exact h1.2
    | some l => exact h1.1 l
  rcases mem_rootsOf.mp hro with ⟨m, hm, rfl⟩ | ⟨t, ht, r, hr, rfl⟩
  · exact occS_inv hS hsnd hlit _ _ _ _ _ _ ⟨d, []⟩ [] (Occ.member hD hm)
      ⟨_, ((hS.planned.haccepted.htyped.2.2 _ D hD).2.1 m hm).2.2.2.1⟩ hfit hfr
  · exact occS_inv hS hsnd hlit _ _ _ _ _ _ ⟨d, []⟩ [] (Occ.size hD ht hr)
      ⟨_, (((hS.planned.haccepted.htyped.2.2 _ D hD).2.2 t ht r hr).1)⟩ hfit hfr

/-- Cover, the length bound: the value of a place of a node has at most as many elements as the
evidence of the node says. -/
theorem within_answer (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i)
    (hS : Setup c A L) :
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (Memo.ofEntries es) (answerInstances es d)
        (c.prog.framesOf A L.rows d) ro,
      ∀ Φ ∈ n.2.2.2.2, lenOf (Memo.ofEntries es ⟨Φ, n.1⟩) ≤ n.2.2.2.1.length := by
  intro d D hD ro hro n hn Φ hΦ
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS hA es.length
    rwa [List.take_length] at this
  obtain ⟨Γ, ns, hocc, ⟨T, hT⟩, -, hF⟩ := rootNode_inv hA hall hS hD hro n hn
  cases hM : Memo.ofEntries es ⟨Φ, n.1⟩ with
  | none => simp [lenOf]
  | some o =>
    have := hsnd ⟨Φ, n.1⟩ o hM d Γ n.2.2.2.1 ns T (hF Φ hΦ) hocc hT
    cases o with
    | violation S' h => simp [lenOf]
    | val v => exact lenOf_valTy this

end

end BoundProof

end Lemma.Ir
