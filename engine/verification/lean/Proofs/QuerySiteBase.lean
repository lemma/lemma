module
public import Proofs.FramesSited
public import Proofs.RankOcc

/-! An instance at the site of its path (`Evidence.AtSite`, here `Ren.MS`): the keys that a key
stands for (`Key.Matches`), and the sitedness of the paths that the world makes: the root, a row
that a request gives, the rows that a request may yet give (`rowPath`), the instance that an
application makes (`ms_apply`), and the member of a key that the key of a sited frame stands for. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

open FramesSitedProof

/-- The definition `d` is that of the site of every path that the path `p` stands for. -/
abbrev MS (ev : Evidence) (d : Nat) (p : Key) : Prop := ev.AtSite d p

/-- The sitedness of the world `w`. -/
abbrev GW (w : World) : Nat → Key → Prop := MS w.ctx.evidence

/-! ## Keys that a key stands for -/

theorem matches_append {a b p : Key} (h : Key.Matches (a ++ b) p) :
    ∃ a' b', p = a' ++ b' ∧ Key.Matches a a' ∧ Key.Matches b b' := by
  induction a generalizing p with
  | nil => exact ⟨[], p, rfl, List.Forall₂.nil, h⟩
  | cons s a ih =>
    unfold Key.Matches at h
    rw [List.cons_append] at h
    cases h with
    | cons hs hr =>
      obtain ⟨a', b', rfl, ha, hb⟩ := ih hr
      exact ⟨_ :: a', b', rfl, List.Forall₂.cons hs ha, hb⟩

theorem matches_nil {p : Key} (h : Key.Matches [] p) : p = [] := by
  unfold Key.Matches at h
  cases h
  rfl

theorem seg_label {l : Nat} {t : Segment} (h : Segment.Matches (.label l) t) : t = .label l := by
  simp only [Segment.Matches] at h
  exact h.symm

theorem seg_app {n : Nat} {t : Segment} (h : Segment.Matches (.application n) t) :
    t = .application n := by
  simp only [Segment.Matches] at h
  exact h.symm

theorem seg_pos {j : Nat} {t : Segment} (h : Segment.Matches (.position j) t) :
    ∃ j', t = .position j' := by
  cases j with
  | zero =>
    simp only [Segment.Matches] at h
    obtain ⟨j', rfl, -⟩ := h
    exact ⟨j', rfl⟩
  | succ j =>
    simp only [Segment.Matches] at h
    exact ⟨j + 1, h.symm⟩

theorem matches_two {s₁ s₂ : Segment} {p : Key} (h : Key.Matches [s₁, s₂] p) :
    ∃ t₁ t₂, p = [t₁, t₂] ∧ Segment.Matches s₁ t₁ ∧ Segment.Matches s₂ t₂ := by
  unfold Key.Matches at h
  cases h with
  | cons h1 h2 =>
    cases h2 with
    | cons h3 h4 =>
      cases h4
      exact ⟨_, _, rfl, h1, h3⟩

theorem matches_one {s : Segment} {p : Key} (h : Key.Matches [s] p) :
    ∃ t, p = [t] ∧ Segment.Matches s t := by
  unfold Key.Matches at h
  cases h with
  | cons h1 h2 =>
    cases h2
    exact ⟨_, rfl, h1⟩

theorem matches_positions : ∀ {ps : List Nat} {p : Key}, Key.Matches (ps.map .position) p →
    ∃ ps' : List Nat, p = ps'.map .position ∧ ps'.length = ps.length
  | [], p, h => ⟨[], by simpa using matches_nil h, rfl⟩
  | j :: ps, p, h => by
    unfold Key.Matches at h
    rw [List.map_cons] at h
    cases h with
    | cons hs hr =>
      obtain ⟨j', rfl⟩ := seg_pos hs
      obtain ⟨ps', rfl, hl⟩ := matches_positions hr
      exact ⟨j' :: ps', rfl, by simp [hl]⟩

/-! ## Sites of the paths that the world makes -/

theorem ms_root (c : Ctx) : MS c.evidence c.prog.root [] := by
  intro p' hp d' hs
  rw [matches_nil hp] at hs
  exact site_nil (Ctx.sitesRight c) hs

theorem ms_row {c : Ctx} {i : Instance} (hi : MS c.evidence i.definition i.path) {D : Definition}
    {m : MemberDecl} {l dd : Nat} (hD : c.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) (j : Nat) :
    MS c.evidence dd (i.path ++ [.label l, .position j]) := by
  intro p' hp d' hsite
  obtain ⟨a', b', rfl, ha, hb⟩ := matches_append hp
  obtain ⟨t₁, t₂, rfl, h1, h2⟩ := matches_two hb
  rw [seg_label h1] at hsite
  obtain ⟨j', rfl⟩ := seg_pos h2
  obtain ⟨d0, D0, m0, hd0, hD0, hm0, ht0⟩ := site_row_inv (Ctx.sitesRight c) hsite
  have hdef : d0 = i.definition := hi a' ha d0 hd0
  rw [hdef] at hD0
  have e1 := hD0.symm.trans hD
  cases e1
  have e2 := hm0.symm.trans hm
  cases e2
  rcases hT with h1 | h1 <;> rcases ht0 with h2 | h2
  · rw [h1] at h2
    exact (Finset.singleton_inj.mp (Elem.inst.inj (Ty.list.inj h2))).symm
  · rw [h1] at h2
    cases h2
  · rw [h1] at h2
    cases h2
  · rw [h1] at h2
    exact (Elem.row.inj (Ty.list.inj h2)).symm

/-- No site is at the path of the rows that a request may yet give. -/
theorem ms_rowPath (c : Ctx) (dd : Nat) : MS c.evidence dd rowPath := by
  intro p' hp d' hsite
  obtain ⟨t, rfl, ht⟩ := matches_one hp
  obtain ⟨j, rfl⟩ := seg_pos ht
  have hS := (Ctx.sitesRight c _ _).mp hsite
  generalize hq : ([Segment.position j] : Key) = q at hS
  cases hS with
  | root => cases hq
  | app _ _ =>
    obtain ⟨-, h2⟩ := List.append_inj' (s₁ := []) hq rfl
    cases h2
  | row _ _ _ _ _ _ =>
    have h2 := congrArg List.length hq
    simp at h2

/-- The instance that an application at a place with a tied occurrence makes is at the site of every
path that its path stands for. -/
theorem ms_apply {w : World} {A : Annotations} (hS : Setup w.ctx A) {Φ : Frame}
    {f n : Nat} {args : List (Nat × Expr)} (hg : ∃ r l, TiedW w A ⟨Φ, .apply f n args⟩ r l)
    (hF : MS w.ctx.evidence Φ.instance.definition Φ.instance.path) :
    MS w.ctx.evidence f
      (Φ.instance.path ++ [.application n] ++ Φ.positions.map Segment.position) := by
  intro p' hp d' hsite
  obtain ⟨a', b', rfl, ha, hb⟩ := matches_append hp
  obtain ⟨q', x, rfl, hq, hx⟩ := matches_append ha
  obtain ⟨t, rfl, ht⟩ := matches_one hx
  rw [seg_app ht] at hsite
  obtain ⟨ps', rfl, hlen⟩ := matches_positions hb
  by_cases hpos : Φ.positions = []
  · have hps' : ps' = [] := by
      rw [hpos] at hlen
      exact List.length_eq_zero_iff.mp hlen
    subst hps'
    rw [List.map_nil, List.append_nil] at hsite
    obtain ⟨d0, l, args', hs0, hap⟩ := site_app_inv (Ctx.sitesRight w.ctx) hsite
    have hd0 : d0 = Φ.instance.definition := hF q' hq d0 hs0
    obtain ⟨r0, l0, d1, Γ, ops, a, hd1, hoccR, hFT, -⟩ := hg
    have hocc := hoccR.toOcc
    have hΓ : Γ.definition = d1 := hoccR.definition
    cases hFT with
    | mk hw hi hd hl hb hz =>
      have hdd : Φ.instance.definition = d1 := hd.trans hΓ
      have hbound : Φ.bound = [] := List.map_eq_nil_iff.mp hpos
      have hbl : Φ.binders = [] := by simp [Frame.binders, hbound]
      have hns : Γ.binders = [] := by
        have h1 : Γ.binders.length = 0 := by
          rw [← hl]
          simp [hbound]
        exact List.length_eq_zero_iff.mp h1
      obtain ⟨D, hD, r, hr, b, hm, hflag⟩ := occ_flag hocc (by simp [Expr.IsSizeOf])
      have hb : b = false := hflag hns
      subst hb
      have hd01 : d0 = d1 := hd0.trans hdd
      subst hd01
      obtain ⟨D', hD', r', hr', hr'l, o, ho, hofl, hoe, -⟩ :=
        (hS.agrees.2.2 d0 n l (.apply d' n args')).mp hap
      have hDD : D' = D := by
        rw [hD] at hD'
        exact (Option.some.inj hD').symm
      subst hDD
      have hnd := hS.planned.hscope.1 d0 D' hD
      unfold Definition.names at hnd
      have hx : ((Expr.apply f n args), false, a) ∈ D'.occs A d0 :=
        List.mem_flatMap.mpr ⟨r, hr, hm⟩
      have hy : o ∈ D'.occs A d0 :=
        List.mem_flatMap.mpr ⟨r'.2, List.mem_map.mpr ⟨r', hr', rfl⟩, ho⟩
      have gx : (fun (o : Expr × Bool × Ann) =>
          match o.1 with
          | .apply _ n _ => some n
          | _ => none) (Expr.apply f n args, false, a) = some n := rfl
      have gy : (fun (o : Expr × Bool × Ann) =>
          match o.1 with
          | .apply _ n _ => some n
          | _ => none) o = some n := by
        simp only [hoe]
      have := filterMap_nodup_inj hnd hx hy gx gy
      rw [← this] at hoe
      simp only [Expr.apply.injEq] at hoe
      exact hoe.1.symm
  · have hne : ps' ≠ [] := by
      intro h0
      subst h0
      exact hpos (List.length_eq_zero_iff.mp hlen.symm)
    exact (site_pos_none (Ctx.sitesRight w.ctx) hne (by simpa using hsite)).elim

/-! ## The member of a key that the key of a sited frame stands for -/

/-- A key of a member that the key of the member `l` of a sited frame stands for is the key of the
member `l` of the definition of the frame, at a site of that definition. -/
theorem ms_key_member {c : Ctx} {Φ : Frame} {l : Nat} {k : Key}
    (hF : MS c.evidence Φ.instance.definition Φ.instance.path)
    (hm : Key.Matches (Φ.keyOf l) k) (hk : c.evidence.KeyOf c.prog k) :
    ∃ D m, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      m.expr.IsGiven ∧ m.ty.Suppliable ∧ k = k.dropLast ++ [.label l] ∧
      c.evidence.site k.dropLast = some Φ.instance.definition := by
  obtain ⟨p, l', d, D, m, rfl, hs, hD, hmm, hg, hsu, -⟩ := hk
  obtain ⟨a', b', he, ha, hb⟩ := matches_append (a := Φ.instance.path) (b := [.label l]) hm
  obtain ⟨t, rfl, ht⟩ := matches_one hb
  rw [seg_label ht] at he
  obtain ⟨rfl, hl⟩ := List.append_inj' he rfl
  have hl' : l' = l := by simpa using hl
  subst hl'
  have hd : d = Φ.instance.definition := hF p ha d hs
  subst hd
  exact ⟨D, m, hD, hmm, hg, hsu, by simp, by simpa using hs⟩

/-- A key of a member with no fallback that the key of the member `l` of a sited frame stands for
is of no list: a list that a request can supply has a fallback. -/
theorem ms_no_list {c : Ctx} {A : Annotations} (hS : Setup c A) {Φ : Frame} {l : Nat} {k : Key}
    (hF : MS c.evidence Φ.instance.definition Φ.instance.path)
    (hm : Key.Matches (Φ.keyOf l) k) (hn : c.evidence.KeyOfNoFallback c.prog k)
    (hk : c.evidence.KeyOf c.prog k) :
    ∀ D m, c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
      ∀ E, m.ty ≠ .list E := by
  intro D m hD hmm E hE
  obtain ⟨D₁, m₁, hD₁, hm₁, -, -, hkl, hsite⟩ := ms_key_member hF hm hk
  cases hD₁.symm.trans hD
  cases hm₁.symm.trans hmm
  have hev : c.evidence = Evidence.ofPlan c.prog A := by
    unfold Ctx.evidence
    rw [hS.ann]
  have hin : c.evidence.ListInput c.prog k := by
    obtain ⟨p, l', d, D', m', hk', hs, hD', hm', hg, hsu, hse⟩ := hk
    refine ⟨p, l', d, D', m', E, hk', hs, hD', hm', hg, ?_, hsu, hse⟩
    rw [hkl] at hk'
    obtain ⟨hp, hl⟩ := List.append_inj' hk' rfl
    have hl' : l = l' := by simpa using hl
    subst hl' hp
    cases hsite.symm.trans hs
    cases hD'.symm.trans hD
    cases hm'.symm.trans hmm
    exact hE
  rw [hev] at hin
  have hfb := hS.planned.hlists k hin
  rw [← hev] at hfb
  obtain ⟨p₁, l₁, d₁, D₁, m₁, e, hk₁, hs₁, hD₁, hm₁, he₁⟩ := hfb
  obtain ⟨p₂, l₂, d₂, D₂, m₂, hk₂, hs₂, hD₂, hm₂, he₂⟩ := hn
  rw [hk₁] at hk₂
  obtain ⟨hp, hl⟩ := List.append_inj' hk₂ rfl
  have hl' : l₁ = l₂ := by simpa using hl
  subst hl' hp
  cases hs₁.symm.trans hs₂
  cases hD₁.symm.trans hD₂
  cases hm₁.symm.trans hm₂
  rw [he₁] at he₂
  cases he₂

end Ren

end Lemma.Ir
