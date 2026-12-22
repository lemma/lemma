module
public import Proofs.Encode.ExprRepCase

/-! What a node stands for is a function of the node: a good expression is the only expression that
its node stands for, when the nodes of its parts stand for them alone. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem fun_case (nodes : List ir.program.Node) (f : Expr → Usize) (i : ℕ) (e e' : Expr) {B : ℕ}
    (hg : Good e) (hn : nodes[i]? = some (enc f e))
    (hp : ∀ p ∈ e.parts, ∀ y, ExprRep nodes (f p).val y → y = p)
    (hr : ExprRep nodes i e') (hB : e.Below B) (hw : LabelRoom B) : e' = e := by
  have key : ∀ n, nodes[i]? = some n → n = enc f e := fun n h =>
    Option.some.inj (h.symm.trans hn)
  obtain ⟨hnm, ⟨-, hc⟩, hl⟩ := hg
  cases hr with
  | boolean h =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    simp [enc] at h2
    rw [h2]
  | number h hv hq =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i q
    simp only [enc, ir.program.Node.Number.injEq] at h2
    subst h2
    rw [← hq, (ratOf_spec (show NumSized q from hnm)).2]
  | text h hp' =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i ps
    simp only [enc, ir.program.Node.Text.injEq] at h2
    subst h2
    rw [← hp', text_enc hnm hc]
  | givenNone h hl' =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i l fb
    cases fb with
    | none =>
      simp only [enc, Option.map_none, ir.program.Node.Given.injEq, and_true] at h2
      subst h2
      rw [(hl'.1.symm.trans (uz_val hnm))]
    | some e0 => simp [enc] at h2
  | givenSome h hl' he =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i l fb
    cases fb with
    | none => simp [enc] at h2
    | some e0 =>
      simp only [enc, Option.map_some, ir.program.Node.Given.injEq, Option.some.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [(hl'.1.symm.trans (uz_val hnm)), hp e0 (by simp [Expr.parts]) _ he]
  | self h =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rfl
  | «name» h hl' =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    simp only [enc, ir.program.Node.Name.injEq] at h2
    subst h2
    rw [(hl'.1.symm.trans (uz_val hnm))]
  | binder h hk =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    simp only [enc, ir.program.Node.Binder.injEq] at h2
    subst h2
    rw [(hk.1.symm.trans (uz_val hnm))]
  | project h he hl' hs ht =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i e0 l ds t
    simp only [enc, ir.program.Node.Project.injEq] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    rw [hp e0 (by simp [Expr.parts]) _ he, (hl'.1.symm.trans (uz_val hnm.1)),
      Lemma.Link.TMFun.setRep_fun hs (setRep_enc hnm.2.1 hc.1 hB.2.1 hw),
      Lemma.Link.TMFun.tyRep_fun ht (tyRep_enc hnm.2.2 hc.2 hB.2.2 hw)]
  | apply h hd hn' ha =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i d n args
    simp only [enc, ir.program.Node.Apply.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    have hlen : args.length ≤ Usize.max := by simpa [Expr.parts] using hl
    rw [vecOf_val_le (by simpa using hlen)] at ha
    rw [(hd.1.symm.trans (uz_val hnm.1)), (hn'.1.symm.trans (uz_val hnm.2.1)),
      argsRep_fun nodes f (fun a ha' => ⟨hnm.2.2 a ha', hp a.2 (by simp [Expr.parts]; exact ⟨a.1, ha'⟩)⟩) ha]
  | unit h hf =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i fs
    simp only [enc, ir.program.Node.Unit.injEq] at h2
    subst h2
    have hlen : fs.length ≤ Usize.max := by simpa [Expr.parts] using hl
    rw [vecOf_val_le (by simpa using hlen)] at hf
    rw [factorsRep_fun nodes f (fun x hx =>
      ⟨hp x.1 (by simp [Expr.parts]; exact ⟨x.2.1, x.2.2.1, x.2.2.2, hx⟩), (hnm x hx).1,
        (hnm x hx).2.1, (hnm x hx).2.2⟩) hf]
  | prim h he =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i o es
    simp only [enc, ir.program.Node.Prim.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    rw [ids_vecOf f hlen] at he
    rw [exprList_fun nodes f (by simpa [Expr.parts] using hp) he, opIr_enc]
  | range h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Range.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | isVeto h hx =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a
    simp only [enc, ir.program.Node.IsVeto.injEq] at h2
    subst h2
    rw [hp a (by simp [Expr.parts]) _ hx]
  | lower h hx =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a
    simp only [enc, ir.program.Node.Lower.injEq] at h2
    subst h2
    rw [hp a (by simp [Expr.parts]) _ hx]
  | upper h hx =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a
    simp only [enc, ir.program.Node.Upper.injEq] at h2
    subst h2
    rw [hp a (by simp [Expr.parts]) _ hx]
  | member h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Member.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | «and» h he =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i es
    simp only [enc, ir.program.Node.And.injEq] at h2
    subst h2
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    rw [ids_vecOf f hlen] at he
    rw [exprList_fun nodes f (by simpa [Expr.parts] using hp) he]
  | «or» h he =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i es
    simp only [enc, ir.program.Node.Or.injEq] at h2
    subst h2
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    rw [ids_vecOf f hlen] at he
    rw [exprList_fun nodes f (by simpa [Expr.parts] using hp) he]
  | choose h hd hb ht =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i d bs t
    simp only [enc, ir.program.Node.Choose.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    have hlen : bs.length ≤ Usize.max := by simp [Expr.parts] at hl; omega
    rw [vecOf_val_le (by simpa using hlen)] at hb
    rw [hp d (by simp [Expr.parts]) _ hd, Lemma.Link.TMFun.tyRep_fun ht (tyRep_enc hnm hc hB.2 hw),
      branchesRep_fun nodes f (fun b hb' =>
        ⟨hp b.1 (by simp [Expr.parts]; exact Or.inr ⟨b.1, b.2, hb', Or.inl rfl⟩),
          hp b.2 (by simp [Expr.parts]; exact Or.inr ⟨b.1, b.2, hb', Or.inr rfl⟩)⟩) hb]
  | violate h hg' he ht =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i g es t
    simp only [enc, ir.program.Node.Violate.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    rw [ids_vecOf f hlen] at he
    rw [(hg'.1.symm.trans (uz_val hnm.1)), Lemma.Link.TMFun.tyRep_fun ht (tyRep_enc hnm.2 hc hB.2 hw),
      exprList_fun nodes f (by simpa [Expr.parts] using hp) he]
  | list h he ht =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i es t
    simp only [enc, ir.program.Node.List.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    rw [ids_vecOf f hlen] at he
    rw [Lemma.Link.TMFun.elemRep_fun ht (elemRep_enc hnm hc hB.2 hw), exprList_fun nodes f (by simpa [Expr.parts] using hp) he]
  | append h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Append.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | map h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Map.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | filter h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Filter.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | sort h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b d
    simp only [enc, ir.program.Node.Sort.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy, directionIr_enc]
  | find h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Find.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | any h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Any.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | all h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.All.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | sum h hx hy ht =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b t
    simp only [enc, ir.program.Node.Sum.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy,
      Lemma.Link.TMFun.elemRep_fun ht (elemRep_enc hnm hc hB.2 hw)]
  | product h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Product.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | top h hx hy =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a b
    simp only [enc, ir.program.Node.Top.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [hp a (by simp [Expr.parts]) _ hx, hp b (by simp [Expr.parts]) _ hy]
  | first h hx =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a
    simp only [enc, ir.program.Node.First.injEq] at h2
    subst h2
    rw [hp a (by simp [Expr.parts]) _ hx]
  | last h hx =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a
    simp only [enc, ir.program.Node.Last.injEq] at h2
    subst h2
    rw [hp a (by simp [Expr.parts]) _ hx]
  | unique h hx =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a
    simp only [enc, ir.program.Node.Unique.injEq] at h2
    subst h2
    rw [hp a (by simp [Expr.parts]) _ hx]
  | index h hx =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i a
    simp only [enc, ir.program.Node.Index.injEq] at h2
    subst h2
    rw [hp a (by simp [Expr.parts]) _ hx]
  | lookup h hx he =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    rename_i t ks
    simp only [enc, ir.program.Node.Lookup.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hlen : ks.length ≤ Usize.max := by simp [Expr.parts] at hl; omega
    rw [ids_vecOf f hlen] at he
    rw [hp t (by simp [Expr.parts]) _ hx,
      exprList_fun nodes f (fun p hp' => hp p (by simp [Expr.parts, hp'])) he]
  | sizeOf h hm hu =>
    have h2 := key _ h
    cases e <;> try (simp [enc] at h2; done)
    simp only [enc, ir.program.Node.SizeOf.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [(hm.1.symm.trans (uz_val hnm.1)), (hu.1.symm.trans (uz_val hnm.2))]

end Lemma.Link.Encode
