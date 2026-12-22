module
public import Proofs.Encode.ExprRepR

/-! A good expression is represented by its node when the nodes of its parts represent them. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

theorem text_enc {ps : List ℕ} (hn : ∀ p ∈ ps, p < nameLimit) (hc : ps.length < nameLimit) :
    (vecOf (ps.map uw)).val.map (fun x => x.val) = ps := by
  rw [vecOf_val (by simpa using hc), List.map_map]
  conv_rhs => rw [← List.map_id ps]
  exact List.map_congr_left fun a ha => uw_val (hn a ha)

theorem rep_case (nodes : List ir.program.Node) (f : Expr → Usize) (i : ℕ) (e : Expr) {B : ℕ}
    (hg : Good e) (hn : nodes[i]? = some (enc f e))
    (hp : ∀ p ∈ e.parts, ExprRep nodes (f p).val p) (hb : e.Below B)
    (hw : LabelRoom B) :
    ExprRep nodes i e := by
  obtain ⟨hnm, ⟨-, hc⟩, hl⟩ := hg
  cases e with
  | boolean b => exact .boolean hn
  | number q =>
    have hs : NumSized q := hnm
    exact .number hn (ratOf_spec hs).1 (ratOf_spec hs).2 hs
  | text ps => exact .text hn (text_enc hnm hc)
  | given l fb =>
    cases fb with
    | none => exact .givenNone hn (uz_natRep hnm)
    | some e0 => exact .givenSome hn (uz_natRep hnm) (hp e0 (by simp [Expr.parts]))
  | self => exact .self hn
  | «name» l => exact ExprRep.name hn (uz_natRep hnm)
  | binder k => exact .binder hn (uz_natRep hnm)
  | project e0 l ds t =>
    obtain ⟨h1, h2, h3⟩ := hnm
    obtain ⟨c1, c2⟩ := hc
    exact .project hn (hp e0 (by simp [Expr.parts])) (uz_natRep h1) (setRep_enc h2 c1 hb.2.1 hw)
      (tyRep_enc h3 c2 hb.2.2 hw)
  | apply d n args =>
    obtain ⟨h1, h2, h3⟩ := hnm
    have hlen : args.length ≤ Usize.max := by simpa [Expr.parts] using hl
    refine .apply hn (uz_natRep h1) (uz_natRep h2) ?_
    rw [vecOf_val_le (by simpa using hlen)]
    exact argsRep_enc nodes f fun a ha => ⟨h3 a ha, hp a.2 (by simp [Expr.parts]; exact ⟨a.1, ha⟩)⟩
  | unit fs =>
    have hlen : fs.length ≤ Usize.max := by simpa [Expr.parts] using hl
    refine .unit hn ?_
    rw [vecOf_val_le (by simpa using hlen)]
    exact factorsRep_enc nodes f fun x hx =>
      ⟨hp x.1 (by simp [Expr.parts]; exact ⟨x.2.1, x.2.2.1, x.2.2.2, hx⟩), (hnm x hx).1,
        (hnm x hx).2.1, (hnm x hx).2.2⟩
  | prim o es =>
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    have h := ExprRep.prim (nodes := nodes) (es := es) hn
      (by rw [ids_vecOf f hlen]; exact exprList_rep nodes f (by simpa [Expr.parts] using hp))
    rwa [opIr_enc] at h
  | range a b =>
    exact .range hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | lower a => exact .lower hn (hp a (by simp [Expr.parts]))
  | isVeto a => exact .isVeto hn (hp a (by simp [Expr.parts]))
  | upper a => exact .upper hn (hp a (by simp [Expr.parts]))
  | member a b =>
    exact .member hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | and es =>
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    refine .and hn ?_
    rw [ids_vecOf f hlen]
    exact exprList_rep nodes f (by simpa [Expr.parts] using hp)
  | or es =>
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    refine .or hn ?_
    rw [ids_vecOf f hlen]
    exact exprList_rep nodes f (by simpa [Expr.parts] using hp)
  | choose d bs t =>
    have hlen : bs.length ≤ Usize.max := by simp [Expr.parts] at hl; omega
    refine .choose hn (hp d (by simp [Expr.parts])) ?_ (tyRep_enc hnm hc hb.2 hw)
    rw [vecOf_val_le (by simpa using hlen)]
    exact branchesRep_enc nodes f fun b hb =>
      ⟨hp b.1 (by simp [Expr.parts]; exact Or.inr ⟨b.1, b.2, hb, Or.inl rfl⟩),
        hp b.2 (by simp [Expr.parts]; exact Or.inr ⟨b.1, b.2, hb, Or.inr rfl⟩)⟩
  | violate g es t =>
    obtain ⟨h1, h2⟩ := hnm
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    refine .violate hn (uz_natRep h1) ?_ (tyRep_enc h2 hc hb.2 hw)
    rw [ids_vecOf f hlen]
    exact exprList_rep nodes f (by simpa [Expr.parts] using hp)
  | list es t =>
    have hlen : es.length ≤ Usize.max := by simpa [Expr.parts] using hl
    refine .list hn ?_ (elemRep_enc hnm hc hb.2 hw)
    rw [ids_vecOf f hlen]
    exact exprList_rep nodes f (by simpa [Expr.parts] using hp)
  | append a b => exact .append hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | map a b => exact .map hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | filter a b => exact .filter hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | sort a b d =>
    have := ExprRep.sort (nodes := nodes) (d := dirEnc d) hn (hp a (by simp [Expr.parts]))
      (hp b (by simp [Expr.parts]))
    rwa [directionIr_enc] at this
  | find a b => exact .find hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | any a b => exact .any hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | all a b => exact .all hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | sum a b t =>
    exact .sum hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts])) (elemRep_enc hnm hc hb.2 hw)
  | product a b =>
    exact .product hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | top a b => exact .top hn (hp a (by simp [Expr.parts])) (hp b (by simp [Expr.parts]))
  | first a => exact .first hn (hp a (by simp [Expr.parts]))
  | last a => exact .last hn (hp a (by simp [Expr.parts]))
  | unique a => exact .unique hn (hp a (by simp [Expr.parts]))
  | index a => exact .index hn (hp a (by simp [Expr.parts]))
  | lookup t ks =>
    have hlen : ks.length ≤ Usize.max := by
      have : (Expr.lookup t ks).parts.length = 1 + ks.length := by simp [Expr.parts]; omega
      omega
    refine .lookup hn (hp t (by simp [Expr.parts])) ?_
    rw [ids_vecOf f hlen]
    exact exprList_rep nodes f fun p hp' => hp p (by simp [Expr.parts, hp'])
  | sizeOf m u => exact .sizeOf hn (uz_natRep hnm.1) (uz_natRep hnm.2)

end Lemma.Link.Encode
