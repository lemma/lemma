module
public import Proofs.Query.RoomCountRenCount
public import Proofs.Query.RoomCountReqObjs

/-! Layer 9 of the room (route B), lc-run-17 job 2 (WALK): **the field `obj` of `UnivFits`,
`obj ≤ Hsup + Hureq + Hpath + Hglob`**, from its parts:
- the objects of the request, `Sreq` (`sreq_le`: at most `Hsup + Hureq`);
- the objects `class_root` makes for the roots met (`rootObjs`, `rootObjs_card_le_Hpath`: at most
  `Hpath`);
- the objects of the global walks, at most `Hglob` (`hG`, the premise left: the model of the
  walks of layer 5, not in the tree). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomLedger

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key} {r : Key → Option ReqVal}

/-- **The objects of the universe are at most `Hsup + Hureq + Hpath + Hglob`**, when they are those
of the request (`S`), of the roots met (`rootObjs`) and of the global walks (`G`). -/
theorem obj_card_le (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X)
    (hs : ∀ R ∈ X, Sited w R) (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows)
    {S G U : Finset SObj} (hS : S.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows)
    (hG : G.card ≤ Hglob w.ctx.prog A L.rows) (hU : U ⊆ S ∪ X.biUnion (rootObjs w) ∪ G) :
    U.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows + Hpath w.ctx.prog A L.rows +
      Hglob w.ctx.prog A L.rows := by
  have hP := rootObjs_card_le_Hpath E hch hreq hX hs hrows
  have h1 := Finset.card_union_le (S ∪ X.biUnion (rootObjs w)) G
  have h2 := Finset.card_union_le S (X.biUnion (rootObjs w))
  have h3 := Finset.card_le_card hU
  omega

/-- **The same, with the objects of the request `Sreq`** (`sreq_le`), for a program with a
`given`. -/
theorem obj_card_le_sreq (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X)
    (hs : ∀ R ∈ X, Sited w R) (hrows : ∀ R ∈ X, Key.rows R ≤ L.rows)
    (hR : w.ctx.RequestRepresentable) (hMg : 0 < Mg w.ctx.prog) :
    ∃ ks : List Key, (∀ k, w.ctx.req k ≠ none → k ∈ ks) ∧
      ∀ (M : Memo) (atOf : Key → ReadAt) {G U : Finset SObj},
        G.card ≤ Hglob w.ctx.prog A L.rows →
        U ⊆ (Sreq w.ctx M atOf ks).toFinset ∪ X.biUnion (rootObjs w) ∪ G →
        U.card ≤ Hsup w.ctx.prog + Hureq w.ctx.prog A L.rows + Hpath w.ctx.prog A L.rows +
          Hglob w.ctx.prog A L.rows := by
  obtain ⟨ks, hks, hle⟩ := sreq_le w.ctx hR hMg A L.rows
  exact ⟨ks, hks, fun M atOf G U hG hU =>
    obj_card_le E hch hreq hX hs hrows ((List.toFinset_card_le _).trans (hle M atOf)) hG hU⟩

end Lemma.Link.RoomCount
