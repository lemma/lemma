module
public import Proofs.BoundAssemble3

/-! The length bound of the answer (`Program.bound`), the assembly, the fourth part: two instances of an
answer at a site with one path are one instance (`paths` of `Tot`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

theorem inst_mem {e : Entry} (he : e ∈ es) {Φ : Frame} {x : Expr} (hp : e.place = ⟨Φ, x⟩) :
    Φ.instance ∈ answerInstances es Φ.instance.definition :=
  mem_answerInstances.mpr ⟨rfl, e, he, by rw [hp]⟩

theorem shape_nil {i : Instance} (h : Made c es i) (hq : i.path = []) : i = c.rootInstance := by
  rcases made_cases h with h | ⟨e, Φ, f, n, args, he, hp, rfl⟩ | ⟨dd, P, l, j0, rfl⟩
  · exact h
  · exact (app_path_ne_nil hq).elim
  · simp [Instance.path] at hq

theorem shape_app {i : Instance} {p : Key} {n0 : Nat} (h : Made c es i)
    (hq : i.path = p ++ [.application n0]) :
    ∃ (e : Entry) (Φ : Frame) (f : Nat) (args : List (Nat × Expr)), e ∈ es ∧
      e.place = ⟨Φ, .apply f n0 args⟩ ∧ Φ.bound = [] ∧ Φ.instance.path = p ∧
      i = applyInst f n0 args Φ := by
  rcases made_cases h with h | ⟨e, Φ, f, n, args, he, hp, rfl⟩ | ⟨dd, P, l, j0, rfl⟩
  · subst h
    simp [Ctx.rootInstance, Instance.path] at hq
  · simp only [applyInst, Instance.path] at hq
    obtain ⟨hps, hP, rfl⟩ := app_path_eq hq
    have hb : Φ.bound = [] := by
      simp only [Frame.positions] at hps
      exact List.map_eq_nil_iff.mp hps
    exact ⟨e, Φ, f, args, he, hp, hb, hP, rfl⟩
  · simp only [Instance.path] at hq
    exact (row_path_ne_app hq).elim

theorem shape_row {i : Instance} {p : Key} {l j : Nat} (h : Made c es i)
    (hq : i.path = p ++ [.label l, .position j]) : i = .mk i.definition i.path [] := by
  rcases made_cases h with h | ⟨e, Φ, f, n, args, he, hp, rfl⟩ | ⟨dd, P, l, j0, rfl⟩
  · subst h
    simp [Ctx.rootInstance, Instance.path] at hq
  · simp only [applyInst, Instance.path] at hq
    exact (app_path_ne_row hq).elim
  · rfl

theorem paths_answer (hS : Setup c A L) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → Swept c (Memo.ofEntries es) e.place ∨ ReadLater es i) :
    ∀ d, ∀ i ∈ answerInstances es d, ∀ j ∈ answerInstances es d,
      c.evidence.site i.path = some d → i.path = j.path → i = j := by
  have hsited := framesSited' hS hA hall
  have hR := answer_made hS hA hall
  have hX := answer_cover hS hA hall
  have hmade : ∀ d, ∀ i ∈ answerInstances es d, Made c es i := by
    intro d i hi
    obtain ⟨-, e, he, rfl⟩ := mem_answerInstances.mp hi
    exact hR e he
  have key : ∀ n d, ∀ i ∈ answerInstances es d, ∀ j ∈ answerInstances es d,
      c.evidence.site i.path = some d → i.path = j.path → i.path.length ≤ n → i = j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d i hi j hj hsite hij hlen
      have hid := (mem_answerInstances.mp hi).1
      have hjd := (mem_answerInstances.mp hj).1
      have hSite := ((Ctx.sitesRight c) _ _).mp hsite
      have hmi := hmade d i hi
      have hmj := hmade d j hj
      generalize hq : i.path = q at hSite
      cases hSite with
      | root =>
        have hq' : j.path = [] := hij.symm.trans hq
        rw [shape_nil hmi hq, shape_nil hmj hq']
      | @app p d0 n0 f args h ha =>
        have hq' : j.path = p ++ [.application n0] := hij.symm.trans hq
        obtain ⟨e, Φ, f1, a1, he, hp, hb, hΦp, hieq⟩ := shape_app hmi hq
        obtain ⟨e', Ψ, f2, a2, he', hp', hb', hΨp, hjeq⟩ := shape_app hmj hq'
        have hf1 : f1 = d := by rw [hieq] at hid; simpa [applyInst, Instance.definition] using hid
        have hf2 : f2 = d := by rw [hjeq] at hjd; simpa [applyInst, Instance.definition] using hjd
        subst hf1 hf2
        have hd0 : c.evidence.site p = some d0 := ((Ctx.sitesRight c) p d0).mpr h
        have hΦd : d0 = Φ.instance.definition := by
          have := hsited e he d0 (by rw [hp]; simpa [hΦp] using hd0)
          rw [hp] at this
          exact this
        have hΨd : d0 = Ψ.instance.definition := by
          have := hsited e' he' d0 (by rw [hp']; simpa [hΨp] using hd0)
          rw [hp'] at this
          exact this
        have hΦm : Φ.instance ∈ answerInstances es d0 := by
          rw [hΦd]; exact inst_mem he hp
        have hΨm : Ψ.instance ∈ answerInstances es d0 := by
          rw [hΨd]; exact inst_mem he' hp'
        have hlt : p.length < n := by
          have : (p ++ [Segment.application n0]).length ≤ n := by rw [← hq]; exact hlen
          simp at this
          omega
        have hinst : Φ.instance = Ψ.instance :=
          ih p.length hlt d0 Φ.instance hΦm Ψ.instance hΨm (by rw [hΦp]; exact hd0)
            (by rw [hΦp, hΨp]) (by rw [hΦp])
        have h1 := app_evidence hS hX he hp hb
        have h2 := app_evidence hS hX he' hp' hb'
        rw [← hinst] at h2
        rw [h1] at h2
        have h3 := Option.some.inj h2
        simp only [Prod.mk.injEq, Expr.apply.injEq, true_and] at h3
        obtain ⟨hown, hargs⟩ := h3
        have hfr : Φ = Ψ := by
          obtain ⟨i1, b1, o1⟩ := Φ
          obtain ⟨i2, b2, o2⟩ := Ψ
          simp only [Frame.instance, Frame.bound, Frame.owner] at hinst hb hb' hown
          subst hinst hb hb' hown
          rfl
        rw [hieq, hjeq, ← hfr, ← hargs]
      | @row p d0 l f j' D m h hD hm hg ht hj =>
        have hq' : j.path = p ++ [.label l, .position j'] := hij.symm.trans hq
        have e1 := shape_row hmi hq
        have e2 := shape_row hmj hq'
        calc i = .mk i.definition i.path [] := e1
          _ = .mk j.definition j.path [] := by rw [hid, hjd, hij]
          _ = j := e2.symm
  intro d i hi j hj hsite hij
  exact key _ d i hi j hj hsite hij le_rfl

end BoundProof

end Lemma.Ir
