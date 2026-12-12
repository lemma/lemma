module
public import Proofs.Room.SuppliedRoutes
public import Proofs.Query.RoomCountSupCount
public import Proofs.Query.RustWorldGlobalNamed

/-! A finite cover of the world places read by the units of one supplied member. -/

@[expose] public section

namespace Lemma.Ir.Room.SuppliedSites

open Classical Demand Ren FramesSitedProof Lemma.Link.RoomCount Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits}

/-- The row entries of an accepted request, enumerated with their original list keys. -/
theorem rowEntries {r : Key → Option ReqVal} {N : Nat} (hr : ReqRowsIn r N) :
    ∃ rows : List (Key × Nat), (rows.map Prod.snd).sum ≤ N ∧
      ∀ k n, r k = some (.rows n) → (k,n) ∈ rows := by
  obtain ⟨ks, hkeys, hsum⟩ := hr
  suffices ∀ s : Finset Key, ∃ rows : List (Key × Nat),
      (rows.map Prod.snd).sum ≤ (s.sum fun k => ((r k).map ReqVal.weight).getD 0) ∧
      ∀ k ∈ s, ∀ n, r k = some (.rows n) → (k,n) ∈ rows by
    obtain ⟨rows, hn, hm⟩ := this ks
    exact ⟨rows, hn.trans hsum, fun k n h => hm k (hkeys k (by simp [h])) n h⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert k s hk ih =>
    obtain ⟨rows, hn, hm⟩ := ih
    rw [Finset.sum_insert hk]
    by_cases h : ∃ n, r k = some (.rows n)
    · obtain ⟨n, h⟩ := h
      refine ⟨(k,n)::rows, by simpa [h, ReqVal.weight] using hn, ?_⟩
      intro q hq m hqm
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [h] at hqm; cases hqm; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm q hq m hqm)
    · refine ⟨rows, by omega, ?_⟩
      intro q hq m hqm
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (h ⟨m,hqm⟩).elim
      · exact hm q hq m hqm

/-- A label on a site path names the row-list member at its parent site. -/
theorem site_label_prefix {P : Program} {ev : Evidence} {endKey : Key} {g : Nat}
    (hs : Site P ev endKey g) {p : Key} {l : Nat} (hp : p ++ [.label l] <+: endKey) :
    ∃ d D m f, Site P ev p d ∧ P.definitions[d]? = some D ∧ D.member l = some m ∧
      m.expr.IsGiven ∧ (m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) := by
  induction hs generalizing p l with
  | root => have := hp.length_le; simp at this
  | @app k d n g args hs ha ih =>
    by_cases hl : (p ++ [Segment.label l]).length ≤ k.length
    · exact ih (List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hl)
    · have hlen := hp.length_le
      have he := hp.eq_of_length (by simp at hl hlen ⊢; omega)
      have := congrArg List.getLast? he
      simp at this
  | @row k d label f j D m hs hd hm hg ht hj ih =>
    by_cases hl : (p ++ [Segment.label l]).length ≤ k.length
    · exact ih (List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hl)
    · have hlen := hp.length_le
      by_cases hfull : (p ++ [Segment.label l]).length = (k ++ [Segment.label label, Segment.position j]).length
      · have := congrArg List.getLast? (hp.eq_of_length hfull)
        simp at this
      · have h1 : (p ++ [Segment.label l]).length = (k ++ [Segment.label label]).length := by
          simp at hl hlen hfull ⊢; omega
        have hpre : k ++ [Segment.label label] <+: k ++ [Segment.label label, Segment.position j] := ⟨[.position j], by simp⟩
        have he := (List.prefix_of_prefix_length_le hp hpre h1.le).eq_of_length h1
        obtain ⟨rfl, e⟩ := List.append_inj' he rfl
        simp only [List.cons.injEq, Segment.label.injEq, and_true] at e
        subst e
        exact ⟨d,D,m,f,hs,hd,hm,hg,ht⟩

/-- A path slot names one application or row-list place. A size slot names one measure/unit
at its full reached key. Its factor exponent and requested spelling do not affect that place. -/
def SlotPlace (w : World) : Sum Key (Key × Nat × Nat) → Place → Prop
  | .inl k, σ => KeyPlace w k σ
  | .inr (k,m,u), σ => SizeAt w ([],m,u,0) k σ

theorem slotPlace_unique (E : Demand.Env w A L) (s) (a b : Place)
    (ha : SlotPlace w s a) (hb : SlotPlace w s b) : a = b := by
  cases s with
  | inl k => exact keyPlace_unique E ha hb
  | inr v => exact sizeAt_unique E (f := ([],v.2.1,v.2.2,0)) ha hb

theorem supPlace_slot (E : Demand.Env w A L) {N d l : Nat} (hN : w.rowLimit ≤ N)
    (rows : List (Key × Nat)) (hr : ∀ k n, w.ctx.req k = some (.rows n) → (k,n) ∈ rows)
    {f : Key × Nat × Nat × Int} {σ : Place} (hf : NamedUnit w d l f) (hσ : SupPlace w f σ) :
    ∃ s ∈ readSlots w.ctx.prog A N d l (concreteKeys w.ctx.prog A rows), SlotPlace w s σ := by
  obtain ⟨-, dd, hsite, hu⟩ := named_units hf
  rw [E.ann] at hu
  rcases hσ with ⟨k, q, hpre, hmatch, hp⟩ | ⟨k, hmatch, i, rs, hi, hs, rfl⟩
  · refine ⟨.inl k, ?_, hp⟩
    rcases hp with ⟨k,i,rs,n,o,e,rfl,hi,hs,he,rfl⟩ | ⟨k,i,rs,lab,D,m,rfl,hi,hs,hD,hm,rfl⟩
    · have hap : w.ctx.prog.ApplicationAt A i.definition n o e := by
        have h : w.ctx.prog.application w.ctx.ann i.definition n = some (o,e) := he
        rw [E.ann] at h
        exact Program.application_at E.shaped h
      obtain ⟨D,hd,ro,hro,-,occ,hocc,-,hx,g,args,rfl⟩ := hap
      obtain ⟨j,hj,hR⟩ := reached_route E rows hr hi hs
      apply path_mem_readSlots hR (hj.trans hN) (List.getElem?_eq_some_iff.mp hd).1
      simp only [localParts, hd, List.mem_append, List.mem_map]
      exact Or.inl ⟨n,List.mem_filterMap.mpr ⟨occ,List.mem_flatMap.mpr
        ⟨ro.2,List.mem_map.mpr ⟨ro,hro,rfl⟩,hocc⟩,by simp [hx]⟩,rfl⟩
    · obtain ⟨p, tail, rfl, hmk, hlast⟩ := matches_append hmatch
      obtain ⟨s,rfl,he⟩ := matches_one hlast
      have hlabel : Segment.label lab = s := he
      subst s
      obtain ⟨g,D',m',u,hp,hd,hm',hg,ht⟩ := site_label_prefix ((Ctx.sitesRight w.ctx _ dd).mp hsite) hpre
      have hdef := (chain_good E hi hs).2.2.1 g p hmk ((Ctx.sitesRight w.ctx _ g).mpr hp)
      subst g
      rw [hD] at hd
      cases hd
      rw [hm] at hm'
      cases hm'
      obtain ⟨j,hj,hR⟩ := reached_route E rows hr hi hs
      apply path_mem_readSlots hR (hj.trans hN) (List.getElem?_eq_some_iff.mp hD).1
      simp only [localParts, hD, List.mem_append, List.mem_map]
      exact Or.inr ⟨m,List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hm,by simpa using
        (show ∃ g, m.expr.IsGiven ∧ (m.ty = .list (.inst {g}) ∨ m.ty = .list (.row g)) from ⟨u,hg,ht⟩)⟩,
        by simp [show m.label = lab by simpa using List.find?_some hm]⟩
  · have hd := (chain_good E hi hs).2.2.1 dd f.1 hmatch hsite
    obtain ⟨j,hj,hR⟩ := reached_route E rows hr hi hs
    exact ⟨.inr (k,f.2.1,f.2.2.1), size_mem_readSlots hR (hj.trans hN) (hd ▸ hu),
      i, rs, hi, hs, rfl⟩

/-- A single finite cover for every factor of every shaped value of the member, in this
world. It also covers early list reads. Its size is independent of factor multiplicity. -/
theorem supplied_place_cover (E : Demand.Env w A L) {N : Nat} (hN : w.rowLimit ≤ N)
    (hreq : ReqRowsIn w.ctx.req N) (d l : Nat) :
    ∃ s : Finset Place, s.card ≤ supRd w.ctx.prog A N d l ∧
      ∀ f σ, NamedUnit w d l f → SupPlace w f σ → σ ∈ s := by
  by_cases hn : ∃ f, NamedUnit w d l f
  · obtain ⟨f, D,m,rv,hD,hm,hsh,hf⟩ := hn
    obtain ⟨rows,hrN,hr⟩ := rowEntries hreq
    let slots := readSlots w.ctx.prog A N d l (concreteKeys w.ctx.prog A rows)
    obtain ⟨s,hs,hc⟩ := card_functional slots.toFinset (SlotPlace w) (slotPlace_unique E)
    refine ⟨s,hc.trans ((List.toFinset_card_le _).trans (readSlots_length (by simp [hD,hm])
      (shape_names_amount hsh hf) (concreteKeys_length E.scope hrN))),?_⟩
    intro f σ hn hσ
    obtain ⟨i,hi,hp⟩ := supPlace_slot E hN rows hr hn hσ
    exact hs σ ⟨i,List.mem_toFinset.mpr hi,hp⟩
  · exact ⟨∅,by simp,fun f σ hf _ => (hn ⟨f,hf⟩).elim⟩

end Lemma.Ir.Room.SuppliedSites
