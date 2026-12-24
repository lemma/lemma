module
public import Proofs.ListFallback
public import Proofs.Query.RustGraphKnownEdges
public import Proofs.Sites.U9SiteDefs

/-! The finite site graph decides which members a request can supply.
Each application or row binds arguments only at its destination. The graph has the edges of every
definition, and the marked definitions are those that have a site. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.Encode Lemma.Link.RoomSpan Lemma.Link.QueryGraphKnown

def UnboundEdge (P : Program) (A : Annotations) (parent label : Nat)
    (seg : eval.heap.Seg) : Prop :=
  (∀ n, seg = .Application n → ∀ o d args,
    P.application A parent n.val = some (o, .apply d n.val args) → label ∉ args.map Prod.fst) ∧
  ∀ r, seg = .Label r → label ∉ (P.rowArguments parent r.val).map Prod.fst

def InputAt (P : Program) (A : Annotations)
    (edges : alloc.vec.Vec (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (sites : alloc.vec.Vec Bool) (d label : Nat) : Prop :=
  d = P.root ∨ ∃ parent v, edges.val[parent]? = some v ∧ sites.val[parent]? = some true ∧
    ∃ x ∈ v.val, x.2.val = d ∧ UnboundEdge P A parent label x.1

theorem inputAt_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hprog : ProgramRep ctx.program P)
    (hA : AppAgree ctx P A)
    (hroom : ctx.tables.application_of.entries.val.length +
      memBefore P P.definitions.length + 1 < Usize.max) :
    ∃ edges sites, eval.query.graph.site_edges ctx = ok edges ∧
      eval.query.graph.site_definitions ctx (alloc.vec.Vec.deref edges) = ok sites ∧
      sites.val.length = edges.val.length ∧
      (∀ i v, edges.val[i]? = some v → ∀ x ∈ v.val, EdgeOk P A i x) ∧
      (∀ d label, InputAt P A edges sites d label ↔ P.InputMember A d label) ∧
      edges.val.length = P.definitions.length ∧
      ∀ i v, edges.val[i]? = some v → (sites.val[i]? = some true ↔ Hnf.SiteDef P A i) := by
  obtain ⟨edges, he, hel, hok, hall, -, -, happ, hrow⟩ := spec_imp_exists
    (site_edges_seg_spec ctx P A hT hprog hA (by omega))
  obtain ⟨sites, hs, hlen, marked⟩ := spec_imp_exists (site_definitions_spec ctx P A
    (alloc.vec.Vec.deref edges) hprog.1.length_eq hprog.2.2.1 (by rw [deref_val]; exact hel)
    (by rw [deref_val]; exact hok) (by rw [deref_val]; exact hall))
  have mark : ∀ i v, edges.val[i]? = some v → (sites.val[i]? = some true ↔ Hnf.SiteDef P A i) :=
    fun i v hv => marked i (by rw [← hel]; exact (List.getElem?_eq_some_iff.mp hv).choose)
  refine ⟨edges,sites,he,hs,hlen.trans hel.symm,hok,?_,hel,mark⟩
  intro d label
  unfold InputAt Program.InputMember
  apply or_congr_right
  constructor
  · rintro ⟨i,v,hv,hi,x,hx,rfl,free⟩
    refine ⟨i,(mark i v hv).mp hi,?_⟩
    rcases hok i v hv x hx with ⟨n,hs,o,args,app⟩ | ⟨l,D,m,hs,hd,hm,hg,ht⟩
    · exact .inl ⟨n.val,o,args,app,free.1 n hs o _ args app⟩
    · exact .inr ⟨D,l.val,m,hd,hm,hg,ht,free.2 l hs⟩
  · rintro ⟨i,hi,⟨n,o,args,app,free⟩ | ⟨D,r,m,hd,hm,hg,ht,free⟩⟩
    · obtain ⟨v,hv,x,hx,⟨nm,hs,hn⟩,hd⟩ := happ i n o d args app
      refine ⟨i,v,hv,(mark i v hv).mpr hi,x,hx,hd,?_⟩
      refine ⟨?_, fun _ h => by rw [hs] at h; cases h⟩
      intro k hk owner target bound h
      rw [hs] at hk
      cases hk
      rw [hn,app] at h
      cases h
      exact free
    · obtain ⟨v,hv,x,hx,⟨lab,hs,hl⟩,hf⟩ := hrow i D r m d hd hm hg ht
      refine ⟨i,v,hv,(mark i v hv).mpr hi,x,hx,hf,?_⟩
      refine ⟨(fun _ h => by rw [hs] at h; cases h), ?_⟩
      intro k hk
      rw [hs] at hk
      cases hk
      rw [hl]
      exact free

end Lemma.Link.RoomUnit
