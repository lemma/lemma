module
public import Proofs.Machine.BytesGraph
public import Proofs.Plan.ScopeFitsB
public import Proofs.Plan.OccDef

/-! Request keys and member suffixes in the graph producers. A supplied
key passes only supplied rows. The frame count therefore applies to the
entire set of sites on the supplied keys, even when keys share prefixes. -/

@[expose] public section

namespace Lemma.Machine

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.Closure
  Lemma.Ir.QueryFinitePattern Lemma.Link Lemma.Link.QueryTop Lemma.Link.RoomCount
  Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.Link.QueryMust Lemma.Link.QueryClose
  Lemma.Link.RoomLedger Lemma.Link.QueryWorld

variable {c : Ctx} {A : Annotations} {L : Limits}

/-- The member at a supplied key is open, including at a row whose
parent is itself supplied. -/
theorem suppliedOpen (hs : Setup c A L) {p : Key} {d : Nat} (site : Site c.prog c.evidence p d)
    {l : Nat} (req : c.req (p ++ [.label l]) ≠ none) : c.prog.OpenTo A d l := by
  obtain ⟨q, a, i, D, m, eq, st, hd, hm, hg, -, unsealed⟩ := hs.intake.1 _ req
  obtain ⟨rfl, label⟩ := List.append_inj' eq rfl
  obtain rfl : l = a := by simpa using label
  rw [(Ctx.sitesRight c _ _).mpr site] at st
  cases st
  clear eq label
  induction site generalizing l D m with
  | root => exact .root _
  | @app p d n f args prev ha =>
    obtain ⟨o, ho⟩ := ha
    have ap : c.prog.application A d n = some (o, .apply f n args) := by rw [← hs.ann]; exact ho
    obtain ⟨B,hB,r,hr,-,⟨x,F,b,t⟩,hx,-,ex,-⟩ := Program.application_at hs.planned.haccepted.hshaped ap
    change x = _ at ex
    subst x
    exact .applied _ _ _ (Demand.mem_applications hB (List.mem_map_of_mem hr) hx) rfl
      (fun h => unsealed ⟨p,d,n,f,args,rfl,(Ctx.sitesRight c _ _).mpr prev,⟨o,ho⟩,h⟩)
  | @row p d a f j B u prev hB hu gu ty pos ih =>
    obtain ⟨n, supply, -⟩ := hs.intake.2.1 _ p a j _ req rfl
    have prior : c.req (p ++ [.label a]) ≠ none := by simp [supply]
    obtain ⟨q,l',i,E,v,e,-,-,-,-,-,unbound⟩ := hs.intake.1 _ prior
    obtain ⟨rfl, lab⟩ := List.append_inj' e rfl
    obtain rfl : a = l' := by simpa using lab
    exact .row f l d a B u hB (List.mem_of_find?_eq_some hu) (by simpa using List.find?_some hu)
      gu (ih prior B u gu hu unbound hB) ty D m hd (List.mem_of_find?_eq_some hm)
      (by simpa using List.find?_some hm) hg

theorem suppliedKeyOK (hs : Setup c A L) {k : Key} (req : c.req k ≠ none) (ch : Key → Key) :
    KeyOK (c.widening A L) A c.req ch k := by
  have clean := (req_key_ok ⟨_,hs.intake⟩ req).2
  constructor
  · rintro i ⟨-,l,-,zero⟩
    exact (clean (List.mem_of_getElem? zero)).elim
  · rintro q l j ⟨rest,eq⟩
    obtain ⟨n,hr,-,lt⟩ := hs.intake.2.1 k q l _ rest req eq.symm
    exact ⟨n,hr,lt⟩
  · rintro q l j d ⟨rest,eq⟩ site
    have pre : q <+: k := (List.prefix_append ..).trans ⟨rest,eq⟩
    rw [Closure.zeroToOne_self (fun h => clean (pre.subset h))] at site
    obtain ⟨n,hr,-⟩ := hs.intake.2.1 k q l j rest req eq.symm
    exact suppliedOpen hs ((Ctx.sitesRight c _ _).mp site) (by simp [hr])

/-- Count a step by its source site. Every application and row starts
at a definition with a root expression, and adds at most two segments. -/
theorem siteLengthOfSources (hs : Setup c A L) {p : Key} {d : Nat}
    (site : Site c.prog c.evidence p d) (s : Finset Key)
    (cover : ∀ q, q <+: p → ∀ i, Site c.prog c.evidence q i → ∀ D, c.prog.definitions[i]? = some D →
      (∃ r, r ∈ D.rootsOf A i) → q ∈ s) :
    p.length ≤ 2 * (s.filter fun q => q.length < p.length).card := by
  induction site with
  | root => simp
  | @app p d n f args prev ha ih =>
    obtain ⟨o, ho⟩ := ha
    have ap : c.prog.application A d n = some (o, .apply f n args) := by rw [← hs.ann]; exact ho
    obtain ⟨D,hd,r,hr,-⟩ := Program.application_at hs.planned.haccepted.hshaped ap
    have mem := cover p (List.prefix_append ..) d prev D hd ⟨r,hr⟩
    have old := ih fun q pre => cover q (pre.trans (List.prefix_append ..))
    have step := Finset.card_lt_card (show (s.filter fun q => q.length < p.length) ⊂
        s.filter (fun q => q.length < (p ++ [Segment.application n]).length) from by
      exact ⟨Finset.monotone_filter_right _ (fun q _ h => by simp; omega),
        fun sub => by simpa using sub (show p ∈ _ from Finset.mem_filter.mpr ⟨mem, by simp⟩)⟩)
    simp only [List.length_append, List.length_singleton] at step ⊢
    omega
  | @row p d l f j D m prev hd hm hg ty pos ih =>
    have root : (some m.label,m.expr,A.member d m.label) ∈ D.rootsOf A d :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hm))
    have mem := cover p (List.prefix_append ..) d prev D hd ⟨_,root⟩
    have old := ih fun q pre => cover q (pre.trans (List.prefix_append ..))
    have step := Finset.card_lt_card (show (s.filter fun q => q.length < p.length) ⊂
        s.filter (fun q => q.length < (p ++ [Segment.label l,.position j]).length) from by
      exact ⟨Finset.monotone_filter_right _ (fun q _ h => by simp; omega),
        fun sub => by simpa using sub (show p ∈ _ from Finset.mem_filter.mpr ⟨mem, by simp⟩)⟩)
    simp only [List.length_append, List.length_cons, List.length_nil] at step ⊢
    omega

/-- The projections of one catalogue count both distinct supplied keys
and their source sites. No support size supplied by the caller is needed. -/
theorem suppliedCatalogue (hs : Setup c A L) :
    (∀ k, c.req k ≠ none → k.length ≤ 2 * Dc c.prog A L.rows + 1) ∧
    QueryGraphKnown.reqParts c.req ≤ Dc c.prog A L.rows * (2 * Dc c.prog A L.rows + 1) := by
  obtain ⟨ks,sub,-⟩ := hs.intake.2.2
  let keys := ks.filter (fun k => c.req k ≠ none)
  let w := c.widening A L
  let X := keys.image (fun k => k ++ [Segment.position 0])
  have way : RootsWay w A c.req (firstMet w []) X := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    have supplied := (Finset.mem_filter.mp hk).2
    have ok := suppliedKeyOK hs supplied (firstMet w [])
    obtain ⟨p,l,d,D,m,rfl,-⟩ := hs.intake.1 _ supplied
    exact ⟨p,l,by simp,ok.prefix (List.prefix_append ..)⟩
  let cat := c.prog.definitions.zipIdx.flatMap fun x =>
    (CK w X x.2).toList.flatMap fun p => (x.1.rootsOf A x.2).map fun r => (p,r.1)
  have size : cat.length ≤ Dc c.prog A L.rows := by
    unfold cat Dc Program.bound
    rw [List.length_flatMap, Nat.mul_add]
    apply LE.le.trans _ (Nat.le_add_right ..)
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro x hx
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_const_nat,
      Finset.length_toList]
    have count := ck_card_le (env_widening hs) (firstMet_choice (env_widening hs)
      (met := []) (by simp)) hs.intake.2.2 way x.2
    refine (Nat.mul_le_mul_right _ count).trans ?_
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [Definition.roots, List.map_map]
    rw [Nat.mul_comm, ← List.sum_const_nat, ← List.map_const']
    exact List.sum_le_sum fun r _ => occ_head_le ..
  have keyMem (k) (req : c.req k ≠ none) : k ∈ keys :=
    Finset.mem_filter.mpr ⟨sub k req,req⟩
  have source (k) (req : c.req k ≠ none) (p) (pre : p <+: k) (i)
      (site : Site c.prog c.evidence p i) (D) (hd : c.prog.definitions[i]? = some D)
      (r) (hr : r ∈ D.rootsOf A i) : (p,r.1) ∈ cat := by
    have ck : p ∈ CK w X i := by
      refine mem_CK.mpr ⟨⟨_, Finset.mem_image_of_mem _ (keyMem k req),
        pre.trans (List.prefix_append ..), by simp; exact pre.length_le⟩, ?_⟩
      rw [Closure.zeroToOne_self (QuerySimBasic.site_label site).1]
      exact (Ctx.sitesRight c _ _).mpr site
    exact List.mem_flatMap.mpr ⟨(D,i),List.mem_zipIdx_iff_getElem?.mpr hd,
      List.mem_flatMap.mpr ⟨p,Finset.mem_toList.mpr ck,List.mem_map_of_mem hr⟩⟩
  have lengths (k) (req : c.req k ≠ none) : k.length ≤ 2 * Dc c.prog A L.rows + 1 := by
    obtain ⟨p,l,d,D,m,rfl,st,-⟩ := hs.intake.1 _ req
    have len := siteLengthOfSources hs ((Ctx.sitesRight c _ _).mp st)
      (cat.map Prod.fst).toFinset (by
        rintro q pre i site B hd ⟨r,hr⟩
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,source _ req q
          (pre.trans (List.prefix_append ..)) i site B hd r hr,rfl⟩))
    have cap := (Finset.card_filter_le (cat.map Prod.fst).toFinset (fun q => q.length < p.length)).trans (cat.map Prod.fst).toFinset_card_le
    have lim := len.trans (Nat.mul_le_mul_left 2 cap)
    simp only [List.length_map] at lim
    simp only [List.length_append, List.length_singleton]
    omega
  have num : keys.card ≤ Dc c.prog A L.rows := by
    let toKey (x : Key × Option Nat) := x.1 ++ x.2.toList.map Segment.label
    refine (Finset.card_le_card (show keys ⊆ (cat.map toKey).toFinset from ?_)).trans
      ((cat.map toKey).toFinset_card_le.trans (by simpa using size))
    intro k hk
    have req := (Finset.mem_filter.mp hk).2
    obtain ⟨p,l,d,D,m,rfl,st,hd,hm,-⟩ := hs.intake.1 _ req
    have lab : m.label = l := by simpa using List.find?_some hm
    have root : (some m.label,m.expr,A.member d m.label) ∈ D.rootsOf A d :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hm))
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,source _ req p (List.prefix_append ..) d
      ((Ctx.sitesRight c _ _).mp st) D hd _ root,by simp [toKey,lab]⟩)
  refine ⟨lengths,?_⟩
  simp only [QueryGraphKnown.reqParts, show ∃ s : Finset Key, ∀ k, c.req k ≠ none → k ∈ s
    from ⟨ks,sub⟩, ↓reduceDIte]
  apply LE.le.trans (Finset.sum_le_sum (fun k hk => lengths k (Finset.mem_filter.mp hk).2))
  rw [Finset.sum_const, nsmul_eq_mul]
  apply Nat.mul_le_mul_right
  refine (Finset.card_le_card ?_).trans num
  exact fun k hk => keyMem k (Finset.mem_filter.mp hk).2

/-- With shaped evidence the occurrence walk visits every annotation node. -/
theorem shapedOccurrenceSize {a : Ann} {e : Expr} (fit : Ann.Fits a e) (F : Nat) (b : Bool) :
    (occB F b a e).length = a.size := by
  rw [occB_unfold, List.length_cons, List.length_flatMap, ← rk_parts_size_le]
  have anns : (Expr.children F b a e).map (·.2.1) = a.parts := by
    apply (children_anns_prefix ..).eq_of_length
    cases fit with
    | node len h =>
      rw [List.length_map]
      unfold Expr.children
      split
      · split
        · rename_i l body al ab hp hq
          rw [hq]
          rfl
        · simp [len]
      · simp [len]
  congr 2
  unfold kidsOf
  rw [List.map_map]
  conv_rhs => rw [← anns, List.map_map]
  exact List.map_congr_left fun child hc => shapedOccurrenceSize (Expr.fits_child fit hc) _ _
termination_by SizeOf.sizeOf e
decreasing_by exact Expr.children_size hc

theorem spotNodesLimit (hs : Setup c A L) : Annotations.spotNodes c.prog A ≤ largest := by
  have cap : ((c.prog.definitions.zipIdx).map fun p => (p.1.occs A p.2 0).length).sum ≤ largest :=
    Nat.le_of_not_gt fun h => hs.planned.hsmall (.inr (.inr (.inl h)))
  apply LE.le.trans _ cap
  unfold Annotations.spotNodes
  apply List.sum_le_sum
  intro p hp
  have fit := hs.planned.haccepted.hshaped p.2 p.1 (List.mem_zipIdx_iff_getElem?.mp hp)
  rw [Definition.occs, List.length_flatMap]
  have eq : ((p.1.roots A p.2).map fun r => (Expr.occ 0 r.2 r.1).length) =
      ((p.1.roots A p.2).map fun r => r.2.size) :=
    List.map_congr_left fun r hr => shapedOccurrenceSize (fit r hr) 0 false
  rw [eq]
  simp only [Definition.roots,Definition.rootsOf,List.map_append,List.sum_append,List.map_map]
  rw [Lemma.Link.sum_flatMap_nat]
  simp [Function.comp_def]

end Lemma.Machine
