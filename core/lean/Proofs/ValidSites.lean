import Proofs.ValidSitesParts

/-! Part 2a of `TreesValid`: the terms of one spot are annotated from a derivation. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {P : Meaning.Program} {S : Meaning.Signature} {K W : Nat}

/-- How high the variables of a scope are: a variable has the rank of what it is bound to; that of a
predicate is below all terms of that rank, and that of a body is in the level of the terms that read it,
at a layer that they are above. -/
structure HeightsOk (Γ : Meaning.Scope) (heights : List Height) (start : Nat) : Prop where
  reader : ∃ r, Γ.reader = some r ∧ r.bound = heights.map (·.rank) ∧
    ∀ h ∈ heights, (h.level = 0 ∧ h.layer = 0) ∨
      (Γ.body = true ∧ h.rank = r.level.rank ∧ h.level = r.level.layer ∧ h.layer ≤ start)

/-- What a list operator owes to its body, and an application to its literal arguments: derivations of
what its rule asks of them, before it is capped. The layers leave room for the terms of the body. -/
structure Owes (P : Meaning.Program) (S : Meaning.Signature) (K : Nat) (site : TreeSite)
    (Γ : Meaning.Scope) (x : ir.tree.Term) (info : Info) (parts : List (Info × Ty)) : Prop where
  body : ∀ b, bodyOf x.form = some b → ∃ h h' us c E E',
    site.bodies[b]? = some us ∧ TreeTerms site us.terms.val [h.term] ∧ Deriv P S h ∧
    h.scope = (Γ.at info.level).bind E ∧ h.ty = .item E' ∧
    info.body = some h' ∧ Capped P K 0 h h' ∧
    parts.head? = some c ∧ c.1.level = info.level ∧
    c.1.layer + 3 * sizeOf h.term + 2 ≤ info.layer ∧
    BaseFine (capBase E) ∧ Meaning.WellFormed P (capScope Γ) (.item (capBase E))
  literals : ∀ u ∈ info.literals, Deriv P S u.hyp

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidSites

open Specification Arranging ir.program Valid

variable {P : Meaning.Program} {S : Meaning.Signature} {K W : Nat} {site : TreeSite}

theorem path_fine_of : ∀ (T : Meaning.Term) {ts : List ir.tree.Term}, TreeTerms site ts [T] →
    PathFine ts.length T
  | .project e label, ts, h => by
    intro π hπ
    simp only [Meaning.Term.path, Option.map_eq_some_iff] at hπ
    obtain ⟨ρ, hρ, rfl⟩ := hπ
    obtain ⟨us, x, parts, rfl, h1, hc⟩ := tree_one h
    generalize x.form = f at hc
    cases hc with
    | @project _ l =>
      obtain ⟨h2, h3⟩ := path_fine_of e h1 ρ hρ
      refine ⟨by simp; omega, fun l' hl' => ?_⟩
      rcases List.mem_append.mp hl' with hl' | hl'
      · exact h3 l' hl'
      · rw [List.mem_singleton.mp hl']
        scalar_tac
  | .self, ts, h | .parameter _, ts, h | .result _, ts, h | .binder _, ts, h => by
    intro π hπ
    cases hπ
    have := tree_length h
    exact ⟨this, by simp⟩
  | .boolean _, _, _ | .number _, _, _ | .ratio _, _, _ | .text _, _, _ | .date _ _, _, _
  | .time _ _, _, _ | .instant, _, _ | .primitive _ _, _, _ | .junction _ _, _, _
  | .choose _ _, _, _ | .veto _ _, _, _ | .isVeto _, _, _ | .apply _ _ _ _, _, _
  | .implicit _, _, _ | .list _, _, _ | .each _ _ _, _, _ | .end _ _, _, _
  | .quantity _ _ _ _, _, _ | .magnitude _ _ _, _, _ | .keep _ _ _, _, _
  | .fresh _ _ _ _, _, _ | .total _ _ _ _, _, _ => by
    intro π hπ
    simp [Meaning.Term.path] at hπ

/-! ## Trees one after another, annotated -/

/-- Trees one after another are annotated, for what is asked of them. -/
structure Row (P : Meaning.Program) (S : Meaning.Signature) (K : Nat) (site : TreeSite)
    (Γ : Meaning.Scope) (heights : List Height) (start : Nat) (ts us : List ir.tree.Term)
    (infos : List Info) (hs : List Hyp) : Prop where
  same : SameList ts us
  trees : Trees site.definitions site.before site.bodies.length us hs.length
  typed : SpotTyped P S site us ⟨capScope Γ, heights, infos⟩
  lasts : List.Forall₂ (fun c h => AsAsked site.count (capScope Γ) c h ∧
    c.1.layer ≤ start + 3 * sizeOf h.term) (lastInfos us infos) hs
  layers : ∀ y ∈ infos, start < y.layer ∧ ∃ h ∈ hs, y.layer ≤ start + 3 * sizeOf h.term
  levels : Γ.body = true → ∀ r, Γ.reader = some r → ∀ y ∈ infos, y.level = r.level
  owes : ∀ (i : Nat) x info, us[i]? = some x → infos[i]? = some info →
    Owes P S K site Γ x info (partInfos us infos i)

variable {Γ : Meaning.Scope} {heights : List Height} {start : Nat}

theorem row_nil : Row P S K site Γ heights start [] [] [] [] where
  same := .nil
  trees := .nil
  typed := ⟨rfl, by simp⟩
  lasts := .nil
  layers := by simp
  levels := by simp
  owes := by simp

theorem indexed_append {α β : Type} {xs ys : List α} {zs ws : List β} (hl : zs.length = xs.length)
    {Q : Nat → α → β → Prop} (h1 : ∀ i a c, i < xs.length → xs[i]? = some a → zs[i]? = some c →
      Q i a c)
    (h2 : ∀ i a c, i < ys.length → ys[i]? = some a → ws[i]? = some c → Q (xs.length + i) a c)
    (i : Nat) (a : α) (c : β) (ha : (xs ++ ys)[i]? = some a) (hc : (zs ++ ws)[i]? = some c) :
    Q i a c := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at ha
    rw [List.getElem?_append_left (hl ▸ hi)] at hc
    exact h1 i a c hi ha hc
  · rw [List.getElem?_append_right (by omega)] at ha
    rw [List.getElem?_append_right (by omega), hl] at hc
    obtain ⟨j, rfl⟩ : ∃ j, i = xs.length + j := ⟨i - xs.length, by omega⟩
    rw [Nat.add_sub_cancel_left] at ha hc
    exact h2 j a c (List.getElem?_eq_some_iff.mp ha).1 ha hc

theorem row_append {ts ts' us us' : List ir.tree.Term} {is is' : List Info} {hs hs' : List Hyp}
    (h : Row P S K site Γ heights start ts us is hs)
    (h' : Row P S K site Γ heights start ts' us' is' hs') :
    Row P S K site Γ heights start (ts ++ ts') (us ++ us') (is ++ is') (hs ++ hs') where
  same := List.rel_append h.same h'.same
  trees := by
    rw [List.length_append]
    exact trees_append h.trees h'.trees
  typed := by
    have hl := h.typed.length
    refine ⟨by simp [hl, h'.typed.length], ?_⟩
    refine indexed_append hl (fun i x y hi hx hy => ?_) fun i x y hi hx hy => ?_
    · rw [infos_left hl hi]
      exact h.typed.node i x y hx hy
    · rw [infos_right h.trees h'.trees hl hi]
      exact h'.typed.node i x y hx hy
  lasts := by
    rw [lasts_append h.trees h'.trees h.typed.length]
    exact List.rel_append h.lasts h'.lasts
  layers := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨h1, x, hx, h2⟩ := h.layers y hy
      exact ⟨h1, x, by simp [hx], h2⟩
    · obtain ⟨h1, x, hx, h2⟩ := h'.layers y hy
      exact ⟨h1, x, by simp [hx], h2⟩
  levels := by
    intro hb r hr y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.levels hb r hr y hy
    · exact h'.levels hb r hr y hy
  owes := by
    have hl := h.typed.length
    refine indexed_append hl (fun i x y hi hx hy => ?_) fun i x y hi hx hy => ?_
    · rw [infos_left hl hi]
      exact h.owes i x y hx hy
    · rw [infos_right h.trees h'.trees hl hi]
      exact h'.owes i x y hx hy

/-! ## One tree -/

/-- A tree is annotated for what is asked of it: what `annotated_site` says. -/
def Annotates (P : Meaning.Program) (S : Meaning.Signature) (K W : Nat) (site : TreeSite) (h : Hyp) :
    Prop :=
  ∀ ts, TreeTerms site ts [h.term] → ts.length ≤ W → ScopeFine P K W h.scope →
    (∀ d D, h.scope.definition = some d → P.definitions[d]? = some D →
      D.parameters.length = site.count) →
    ∀ heights start, HeightsOk h.scope heights start →
    ∃ us infos, SameList ts us ∧
      SpotTyped P S site us ⟨capScope h.scope, heights, infos⟩ ∧
      (∃ x info, us.getLast? = some x ∧ infos.getLast? = some info ∧
        AsAsked site.count (capScope h.scope) (info, x.ty)
          ⟨capScope h.scope, h.term, capTy K ts.length h.ty⟩) ∧
      (∀ y ∈ infos, start < y.layer ∧ y.layer ≤ start + 3 * sizeOf h.term) ∧
      (h.scope.body = true → ∀ r, h.scope.reader = some r → ∀ y ∈ infos, y.level = r.level) ∧
      ∀ (i : Nat) x info, us[i]? = some x → infos[i]? = some info →
        Owes P S K site h.scope x info (partInfos us infos i)

theorem heights_at {L : Meaning.Level} (h : HeightsOk Γ heights start)
    (hb : Γ.body = true → Γ.at L = Γ) : HeightsOk (Γ.at L) heights start := by
  obtain ⟨r, hr, h1, h2⟩ := h.reader
  by_cases hΓ : Γ.body = true
  · rw [hb hΓ]
    exact h
  · refine ⟨{ r with level := L }, by simp [Meaning.Scope.at, hr], h1, fun x hx => .inl ?_⟩
    rcases h2 x hx with h3 | h3
    · exact h3
    · exact absurd h3.1 hΓ

theorem node_at {L : Meaning.Level} {x : ir.tree.Term} {info : Info} {parts : List (Info × Ty)}
    (h : NodeTyped P S site (Γ.at L) heights x info parts) :
    NodeTyped P S site Γ heights x info parts where
  composes := h.composes
  rule := by
    have := h.rule
    rwa [at_at] at this
  formed := formed_at.mp h.formed
  arranged := h.arranged
  asked := h.asked.imp fun c y hy => ⟨by rw [hy.scope, at_at], hy.term, hy.fits⟩
  askedFormed := h.askedFormed
  bodyFormed := h.bodyFormed
  project := h.project
  layers := h.layers
  binder := h.binder

theorem owes_at {L : Meaning.Level} {x : ir.tree.Term} {info : Info} {parts : List (Info × Ty)}
    (h : Owes P S K site (Γ.at L) x info parts) : Owes P S K site Γ x info parts where
  body := fun b hb => by
    obtain ⟨y, y', us, c, E, E', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h.body b hb
    rw [at_at] at h4
    exact ⟨y, y', us, c, E, E', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, formed_at.mp h12⟩
  literals := h.literals

/-- A part is a row of its own. -/
theorem row_part {h h' : Hyp} {ts : List ir.tree.Term} (ha : Annotates P S K W site h)
    (ht : TreeTerms site ts [h.term]) (hW : ts.length ≤ W) (hΓ : ScopeFine P K W Γ)
    (hc : ∀ d D, Γ.definition = some d → P.definitions[d]? = some D →
      D.parameters.length = site.count)
    (hs : ∃ L, h.scope = Γ.at L ∧ (Γ.body = true → h.scope = Γ)) (hh : HeightsOk Γ heights start)
    (hcap : Capped P K ts.length h h') : ∃ us infos,
      Row P S K site Γ heights start ts us infos [h'] := by
  obtain ⟨L, hL, hb⟩ := hs
  obtain ⟨us, infos, hsame, htyped, ⟨x, info, hx, hi, hasked⟩, hlayers, hlevels, howes⟩ :=
    ha ts ht hW (hL ▸ fine_at hΓ) (by rw [hL]; exact hc) heights start
      (by rw [hL]; exact heights_at hh fun e => by rw [← hL]; exact hb e)
  have htrees := same_trees (tree_terms_trees ht) hsame
  refine ⟨us, infos, hsame, htrees, ⟨htyped.length, fun i y z hy hz => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := htyped.node i y z hy hz
    rw [hL] at this
    exact node_at this
  · rw [lasts_one htrees hx hi htyped.length]
    refine .cons ⟨⟨?_, ?_, ?_⟩, ?_⟩ .nil
    · have := hasked.scope
      rw [hcap.scope]
      refine this.trans ?_
      rw [hL]
      exact at_at (capScope Γ) _ _
    · exact hcap.term.trans hasked.term
    · exact Meaning.MeaningTypes.fits_trans hasked.fits hcap.fits
    · rw [hcap.term]
      exact (hlayers info (List.mem_of_getLast? hi)).2
  · intro y hy
    refine ⟨(hlayers y hy).1, h', by simp, ?_⟩
    rw [hcap.term]
    exact (hlayers y hy).2
  · intro e r hr y hy
    refine hlevels ?_ r ?_ y hy
    · rw [hb e]; exact e
    · rw [hb e]; exact hr
  · intro i y z hy hz
    have := howes i y z hy hz
    rw [hL] at this
    exact owes_at this

/-- The parts are a row. -/
theorem row_parts (hΓ : ScopeFine P K W Γ)
    (hc : ∀ d D, Γ.definition = some d → P.definitions[d]? = some D →
      D.parameters.length = site.count)
    (hh : HeightsOk Γ heights start) : ∀ {hs hs' : List Hyp} {tss : List (List ir.tree.Term)},
    (∀ h ∈ hs, Annotates P S K W site h ∧
      ∃ L, h.scope = Γ.at L ∧ (Γ.body = true → h.scope = Γ)) →
    List.Forall₂ (fun t T => TreeTerms site t [T]) tss (hs.map (·.term)) →
    tss.flatten.length ≤ W →
    List.Forall₂ (fun x h' => Capped P K x.1 x.2 h') ((tss.map List.length).zip hs) hs' →
    ∃ us infos, Row P S K site Γ heights start tss.flatten us infos hs'
  | [], hs', tss, _, h1, _, h3 => by
    cases h1
    cases h3
    exact ⟨[], [], row_nil⟩
  | h :: hs, hs', tss, ha, h1, h2, h3 => by
    cases h1 with
    | @cons ts _ tss _ ht h1 =>
      cases h3 with
      | cons hcap h3 =>
        rw [List.flatten_cons, List.length_append] at h2
        obtain ⟨us, infos, hr⟩ := row_part (ha h (by simp)).1 ht (by omega) hΓ hc
          (ha h (by simp)).2 hh hcap
        obtain ⟨vs, js, hr'⟩ := row_parts hΓ hc hh (fun x hx => ha x (by simp [hx])) h1 (by omega) h3
        exact ⟨_, _, row_append hr hr'⟩

/-! ## The term after its parts -/

/-- The definitions of a projection, for what is asked of its operand. -/
theorem project_form (hf : Fine P S K W) (hΓ : ScopeFine P K W Γ) {T : Meaning.Term}
    {parts : List Hyp} {body : Option Hyp} {literals : List LiteralUse} {τ : Meaning.Ty}
    (hr : Rule P S Γ T parts body literals τ) (hp : ∀ h ∈ parts, Meaning.WellFormed P h.scope h.ty)
    {f : ir.tree.Form} {ps : List Meaning.Term} (hc : Composes site f ps T) :
    ∃ g, SameForm f g ∧ Composes site g ps T ∧ ∀ label ds, g = .Project label ds →
      Arranging.Ascending ds.val ∧ ∀ h ∈ parts,
        h.ty = .item (.inst (numbersOf ds.val)) ∨ ∃ d, ds.val = [d] ∧ h.ty = .item (.row d.val) := by
  by_cases hform : ∃ label ds, f = .Project label ds
  · obtain ⟨label, ds, rfl⟩ := hform
    cases hc with
    | project =>
      cases hr with
      | project =>
        have hw := hp _ List.mem_cons_self
        obtain ⟨v, hv, hn⟩ := ascending_of hf.definitions hw.2
        refine ⟨.Project label v, .project, .project, fun _ _ e => ?_⟩
        cases e
        refine ⟨hv, fun h hh => ?_⟩
        rw [List.mem_singleton.mp hh, hn]
        exact .inl rfl
      | projectRow =>
        rename_i d _ _
        have hw := hp _ List.mem_cons_self
        have hd := hΓ.definition d hw
        have := hf.definitions
        obtain ⟨u, rfl⟩ : ∃ u : Usize, u.val = d := ⟨Usize.ofNatCore d (by scalar_tac), by simp⟩
        obtain ⟨v, hv⟩ : ∃ v : alloc.vec.Vec Usize, v.val = [u] :=
          ⟨.from [u] (by simp; scalar_tac), alloc.vec.Vec.from_val _ _⟩
        refine ⟨.Project label v, .project, .project, fun _ _ e => ?_⟩
        cases e
        refine ⟨by simp [hv, Arranging.Ascending], fun h hh => ?_⟩
        rw [List.mem_singleton.mp hh]
        exact .inr ⟨u, hv, rfl⟩
  · exact ⟨f, .same, hc, fun label ds e => absurd ⟨label, ds, e⟩ hform⟩

/-- A variable is below what reads it. -/
theorem binder_below {T : Meaning.Term} {parts : List Hyp} {body : Option Hyp}
    {literals : List LiteralUse} {τ : Meaning.Ty} (hr : Rule P S Γ T parts body literals τ)
    (hh : HeightsOk Γ heights start) {f : ir.tree.Form} {ps : List Meaning.Term}
    (hc : Composes site f ps T) {r : Meaning.Reader} (hΓ : Γ.reader = some r) {layer : Nat}
    (hl : start < layer) (k : Usize) (hk : f = .Binder k) :
    ∃ h, heights[k.val]? = some h ∧ h.AtMost ⟨r.level.rank, r.level.layer, layer⟩ := by
  subst hk
  obtain ⟨r', hr', h1, h2⟩ := hh.reader
  cases hΓ.symm.trans hr'
  cases hc with
  | binder =>
    cases hr with
    | binder _ hb =>
      obtain ⟨v, hv, hle⟩ := hb r hΓ
      rw [h1, List.getElem?_map, Option.map_eq_some_iff] at hv
      obtain ⟨h, hh, rfl⟩ := hv
      refine ⟨h, hh, ?_⟩
      unfold Height.AtMost
      simp only
      rcases h2 h (List.mem_of_getElem? hh) with ⟨h3, h4⟩ | ⟨-, h3, h4, h5⟩
      · rw [h3, h4]
        omega
      · omega

theorem annotates (hf : Fine P S K W) {h : Hyp} (hd : Deriv P S h) : Annotates P S K W site h := by
  induction hd with
  | @mk h parts body literals τ hr hτ hfits hformed hparts hbody hliterals ihp ihb ihl =>
  intro ts ht hW hΓ hc heights start hh
  obtain ⟨r, hreader, -⟩ := hh.reader
  obtain ⟨us', x, ps, rfl, hts, hcomp⟩ := tree_one ht
  have hterms := rule_composes hr hcomp
  subst hterms
  obtain ⟨tss, rfl, hsplit⟩ := trees_splits hts
  have hlen : tss.length = parts.length := by simpa using hsplit.length_eq
  have hpieces : List.Forall₂ (fun t y => TreeTerms site t [y.term]) tss parts := by
    simpa [List.forall₂_map_right_iff] using hsplit
  have hsum : (tss.map List.length).sum + 1 = (tss.flatten ++ [x]).length := by
    simp [List.length_flatten]
  have hscopes : ∀ y ∈ parts, ∃ L, y.scope = h.scope.at L ∧
      (h.scope.body = true → y.scope = h.scope) := by
    intro y hy
    obtain ⟨L, h1, h2⟩ := rule_scopes hr y hy
    refine ⟨L, h1, fun hb => h2 fun f n args provs e => ?_⟩
    rw [e] at hr
    cases hr with
    | apply _ _ _ hb' => rw [hb] at hb'; cases hb'
  obtain ⟨τ', parts', body', hr', hcaps, hbody', hfits', hfine', hformed'⟩ :=
    rule_capped hf (weights := tss.map List.length) hr hΓ hτ (by simpa using hlen)
      (by
        intro v hv
        obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hv
        obtain ⟨y, -, hy⟩ := forall_left hpieces t ht'
        exact tree_length hy)
      hsum.le hW
      (by
        rw [List.forall₂_map_left_iff]
        exact hpieces.imp fun t y hy => path_fine_of y.term hy)
      (fun y hy => deriv_formed (hparts y hy)) fun y hy => deriv_formed (hbody y hy)
  obtain ⟨us, infos, hrow⟩ := row_parts (S := S) (site := site) hΓ hc hh
    (fun y hy => ⟨ihp y hy, hscopes y hy⟩) hsplit
    (by rw [← hsum] at hW; simp [List.length_flatten] at hW ⊢; omega) hcaps
  have hterms' : parts'.map (·.term) = parts.map (·.term) := by
    have := rule_composes hr' hcomp
    exact this
  have hps' : ∀ y ∈ parts', ∃ z ∈ parts, y.term = z.term ∧
      Meaning.WellFormed P y.scope y.ty := by
    intro y hy
    obtain ⟨z, hz, hcap⟩ := forall_right hcaps y hy
    exact ⟨z.2, (List.of_mem_zip hz).2, hcap.term, hcap.formed⟩
  obtain ⟨ty, hty, harr⟩ := written_of hf (fine_cap hΓ) (count := site.count) hc hfine' hformed'
  obtain ⟨g, hsg, hcg, hproject⟩ := project_form hf (fine_cap hΓ) hr'
    (fun y hy => by obtain ⟨_, _, _, h3⟩ := hps' y hy; exact h3) hcomp
  let x' : ir.tree.Term := ⟨ty, g⟩
  let info : Info := ⟨h.term, r.level, start + 3 * sizeOf h.term, parts', body', literals⟩
  have hl := hrow.typed.length
  have hself : h.scope.at r.level = h.scope := at_self hreader
  have hcapself : (capScope h.scope).at r.level = capScope h.scope := at_self (Γ := capScope h.scope) hreader
  have hsmall : ∀ y ∈ parts', sizeOf y.term < sizeOf h.term := by
    intro y hy
    obtain ⟨z, hz, e, -⟩ := hps' y hy
    rw [e]
    exact TreesAccepted.part_smaller (TreesAccepted.composes_parts hcomp _
      (List.mem_map_of_mem hz))
  have hcount : partCount g = parts'.length := by
    rw [← composes_count hcg, ← hterms', List.length_map]
  have htrees := hrow.trees
  rw [← hcount] at htrees
  have hinfos : partInfos (us ++ [x']) (infos ++ [info]) us.length = lastInfos us infos :=
    infos_snoc (x := x') htrees hl
  have hlastterm : (lastInfos us infos).map (·.1.term) = parts'.map (·.term) :=
    forall_map hrow.lasts fun _ _ h1 => h1.1.term.symm
  have hlastlayer : ∀ c ∈ lastInfos us infos, c.1.layer < start + 3 * sizeOf h.term := by
    intro c hc'
    obtain ⟨y, hy, h1⟩ := forall_left hrow.lasts c hc'
    have := hsmall y hy
    have := h1.2
    omega
  have hpos : 0 < sizeOf h.term := by
    cases h.term <;> simp
  refine ⟨us ++ [x'], infos ++ [info], List.rel_append hrow.same (.cons hsg .nil), ⟨by simp [hl], ?_⟩,
    ⟨x', info, by simp, by simp, ?_⟩, ?_, ?_, ?_⟩
  · refine indexed_append hl (fun i a c hi ha hc' => ?_) fun i a c hi ha hc' => ?_
    · rw [infos_left hl hi]
      exact hrow.typed.node i a c ha hc'
    · obtain rfl : i = 0 := by simpa using hi
      cases ha
      cases hc'
      rw [Nat.add_zero, hinfos]
      refine ⟨?_, ?_, ?_, harr, hrow.lasts.imp fun _ _ hy => hy.1, ?_, ?_, hproject, hlastlayer, ?_⟩
      · rw [hlastterm, hterms']
        exact hcg
      · simp only [info, x']
        rw [hcapself, hty]
        exact hr'
      · simp only [x']
        rw [hty]
        exact hformed'
      · intro y hy
        obtain ⟨_, _, _, h3⟩ := hps' y hy
        exact h3
      · intro b hb
        simp only [info] at hb
        rw [hb] at hbody'
        cases hbody' with
        | some hcapb => exact hcapb.formed
      · intro k hk
        exact binder_below (Γ := capScope h.scope) hr' ⟨hh.reader⟩ hcg hreader
          (by show start < start + _; omega) k hk
  · refine ⟨hcapself.symm, rfl, ?_⟩
    simp only [x']
    rw [hty]
    exact Meaning.MeaningTypes.fits_trans hfits' (cap_fits hfits le_rfl)
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨h1, z, hz, h2⟩ := hrow.layers y hy
      have := hsmall z hz
      exact ⟨h1, by omega⟩
    · rw [List.mem_singleton.mp hy]
      simp only [info]
      omega
  · intro hb r' hr' y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hrow.levels hb r' hr' y hy
    · rw [List.mem_singleton.mp hy]
      cases hreader.symm.trans hr'
      rfl
  · refine indexed_append hl (fun i a c hi ha hc' => ?_) fun i a c hi ha hc' => ?_
    · rw [infos_left hl hi]
      exact hrow.owes i a c ha hc'
    · obtain rfl : i = 0 := by simpa using hi
      cases ha
      cases hc'
      rw [Nat.add_zero, hinfos]
      refine ⟨fun b hb => ?_, hliterals⟩
      obtain ⟨y, vs, e, hy, hvs, hvt, hhead, -, hsize⟩ := rule_bodies hr hcg hb
      obtain ⟨e', E, E', n, hfirst, hsc, hyty⟩ := rule_body (hy ▸ hr)
      rw [hy] at hbody'
      generalize hbe : body' = b0 at hbody'
      cases hbody' with
      | @some _ y' hcapb =>
        have hlasts := hrow.lasts
        rw [List.head?_map, hfirst] at hhead
        cases hhead
        have hcons : ∃ rest, parts = ⟨h.scope, e', .list E n⟩ :: rest := by
          cases parts with
          | nil => simp at hfirst
          | cons a l => simp at hfirst; exact ⟨l, by rw [hfirst]⟩
        obtain ⟨rest, hrest⟩ := hcons
        have hcons' : ∃ p0 rest', parts' = p0 :: rest' ∧ p0.term = e' ∧ p0.scope = capScope h.scope := by
          rw [hrest] at hcaps
          cases htss : tss with
          | nil => rw [htss, hrest] at hlen; simp at hlen
          | cons t0 tss0 =>
            rw [htss, List.map_cons, List.zip_cons_cons] at hcaps
            cases hcaps with
            | cons hc0 _ => exact ⟨_, _, rfl, hc0.term, hc0.scope⟩
        obtain ⟨p0, rest', rfl, hp0, hp0s⟩ := hcons'
        generalize hli : lastInfos us infos = li at hlasts ⊢
        cases hlasts with
        | @cons c _ li' _ hcl _ =>
          have hlist : Meaning.WellFormed P h.scope (.list E n) :=
            deriv_formed (hparts ⟨h.scope, e', .list E n⟩ (by rw [hrest]; simp))
          refine ⟨y, y', vs, c, E, E', hvs, hvt, hbody y hy, ?_, hyty, hbe, hcapb, rfl, ?_, ?_, ?_, ?_⟩
          · simp only [info]
            rw [hself]
            exact hsc
          · have := hcl.1.scope
            rw [hp0s] at this
            exact at_level (Γ := capScope h.scope) hreader this
          · have := hcl.2
            rw [hp0] at this
            simp only [info] at hsize ⊢
            omega
          · exact (cap_fine (K := K) (w := 0) (T := .item E) (by simp)).base
          · exact cap_formed (K := K) (w := 0) (T := .item E) hlist

end Lemma.Proofs.ValidSites

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {P : Meaning.Program} {S : Meaning.Signature} {K W : Nat}

/-- The terms of a spot are annotated. By induction over the derivation. The terms of a tree are those
of its parts, one tree after another, and then the term itself (`tree_terms_snoc`). The rule, capped by
the numbers of the terms of the parts (`rule_capped`, with `K * ts.length` as the cap of a list), has a
type that can be written (`written_of`), which the term gets; the parts have types that fit what the
capped rule asks, by the induction. A projection gets the sorted definitions of what is asked of its
operand, or that of a row. The infos are those of the parts, and then that of the term, with indices by
`parts_append` and `parts_last`.

The layers: the parts of a term have the ranges `(start, start + 3 * sizeOf part]`, and the term
the layer `start + 3 * sizeOf term`, which is above the layer of the list plus three times the size of
the body, and two.

A variable is read above its height: in a predicate that has the rank of the parameter, which is not
above the level (`VariableBelow`), with layer 0; in a body it is in this level, and at `start` at most.
An application is in no body, so the level of its arguments may be another. -/
theorem annotated_site (hf : Fine P S K W) (site : TreeSite) {ts : List ir.tree.Term} {h : Hyp}
    (ht : TreeTerms site ts [h.term]) (hd : Deriv P S h) (hW : ts.length ≤ W)
    (hs : ScopeFine P K W h.scope)
    (hc : ∀ d D, h.scope.definition = some d → P.definitions[d]? = some D →
      D.parameters.length = site.count)
    {heights : List Height} {start : Nat} (hh : HeightsOk h.scope heights start) :
    ∃ us infos, SameList ts us ∧
      SpotTyped P S site us ⟨capScope h.scope, heights, infos⟩ ∧
      (∃ x info, us.getLast? = some x ∧ infos.getLast? = some info ∧
        AsAsked site.count (capScope h.scope) (info, x.ty)
          ⟨capScope h.scope, h.term, capTy K ts.length h.ty⟩) ∧
      (∀ y ∈ infos, start < y.layer ∧ y.layer ≤ start + 3 * sizeOf h.term) ∧
      (h.scope.body = true → ∀ r, h.scope.reader = some r → ∀ y ∈ infos, y.level = r.level) ∧
      ∀ (i : Nat) x info, us[i]? = some x → infos[i]? = some info →
        Owes P S K site h.scope x info (partInfos us infos i) :=
  ValidSites.annotates hf hd ts ht hW hs hc heights start hh

/-- The numbers of terms of trees of terms: every term of a tree spells a path with fewer labels than
it has terms, since every projection is a term, and the labels are numbers. Used above for `PathFine`. -/
theorem path_fine {site : TreeSite} {ts : List ir.tree.Term} {T : Meaning.Term}
    (h : TreeTerms site ts [T]) : PathFine ts.length T :=
  ValidSites.path_fine_of T h

end Lemma.Proofs.Valid
