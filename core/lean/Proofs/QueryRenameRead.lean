module
public import Proofs.QueryRenameOpen

/-! `MayRead'` of a place of the regions under the swap of two roots of one class, both ways
(design A.7, revision 3): a read inside the regions is renamed with the place, and the global reads
of `openReads` form a set that the swap maps onto the set of the renamed place (`openRead_swap`),
so `MayRead' w π ρ ↔ MayRead' w (σ π) (σ ρ)` for every `ρ` (`mayRead_iff`). The worlds of `query`
and `must` (`mayRead_iff_widening`, `mayRead_iff_accepting`), and one definition at a root
(`root_def_unique`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

/-- **The units that `Shape` allows are the same below either root**: a value of the shape of a
member that names a unit names, in its place, the same unit in a table at a site of the same
definition. -/
theorem shape_swap {c : Ctx} {d l : Nat} {rv : ReqVal} {f : Key × Nat × Nat × Int}
    (hn : rv.Names f) {f' : Key × Nat × Nat × Int} (h2 : f'.2 = f.2)
    (hs : ∀ dd, c.evidence.site f.1 = some dd → c.evidence.site f'.1 = some dd) :
    ∀ {T : Ty}, Shape c d l T rv → ∃ rv', Shape c d l T rv' ∧ rv'.Names f' := by
  induction hn with
  | @amount n fs f hf =>
    intro T hsh
    cases hsh with
    | amount h hne hu hd =>
      let φ : Key × Nat × Nat × Int → Key × Nat × Nat × Int := fun g => if g = f then f' else g
      refine ⟨.amount n (fs.map φ), .amount h (by simpa using hne) (fun g' hg' => ?_) ?_,
        .amount (List.mem_map.mpr ⟨f, hf, by simp [φ]⟩)⟩
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
        by_cases hgf : g = f
        · subst hgf
          obtain ⟨dd, e, h1, h2', h3⟩ := hu g hg
          simp only [φ, ↓reduceIte]
          exact ⟨dd, e, hs dd h1, by rw [h2]; exact h2', by rw [h2]; exact h3⟩
        · simp only [φ, hgf, ↓reduceIte]
          exact hu g hg
      · rw [← hd]
        unfold Program.factorsDim
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun g _ => ?_
        by_cases hgf : g = f
        · subst hgf; simp [φ, h2]
        · simp [φ, hgf]
  | rangeLo _ ih =>
    intro T hsh
    cases hsh with
    | range ha hb =>
      obtain ⟨a', ha', hn'⟩ := ih h2 hs ha
      exact ⟨_, .range ha' hb, .rangeLo hn'⟩
  | rangeHi _ ih =>
    intro T hsh
    cases hsh with
    | range ha hb =>
      obtain ⟨b', hb', hn'⟩ := ih h2 hs hb
      exact ⟨_, .range ha hb', .rangeHi hn'⟩
  | @item items x f hx _ ih =>
    intro T hsh
    cases hsh with
    | list he hi =>
      obtain ⟨x', hx', hn'⟩ := ih h2 hs (hi x hx)
      refine ⟨.list (x' :: items), .list he fun y hy => ?_, .item List.mem_cons_self hn'⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx'
      · exact hi y hy

/-- A global read is a read. -/
theorem openRead_mayRead {w : World} {π ρ : Place} (h : OpenRead w π ρ) : MayRead' w π ρ := by
  obtain ⟨Φ, l, fb, D, m, rv, f, us, rfl, hb, hD, hm, hs, hsh, hf, hu, hρ⟩ := h
  exact .step (M := fun _ => none) (.openReads hb hD hm hs hsh hf hu) (fun _ _ _ h => by cases h) hρ

section Class

variable {w : World} {A : Annotations} {L : Limits} {R1 R2 : Key} {dd : Nat}

/-- **The swap maps the global reads of a `given` of the regions onto those of the renamed
`given`.** -/
theorem openRead_swap (H : QueryDepthW.TS.Hyp w A L) (hW : WLaws w (swapK R1 R2) (Below R1 R2))
    (hc : OneClass w R1 R2 dd) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    {π ρ : Place} (h : OpenRead w π ρ) (hπ : oP (Below R1 R2) π) :
    OpenRead w (rP (swapK R1 R2) π) (rP (swapK R1 R2) ρ) := by
  obtain ⟨Φ, l, fb, D, m, rv, f, us, rfl, hb, hD, hm, hs, hsh, hf, hu, hρ⟩ := h
  obtain ⟨f', us', hu', hρ', h2, hsite⟩ := unitRead_swap H hW hc hO hu hρ
  obtain ⟨rv', hsh', hf'⟩ := shape_swap hf h2 hsite hsh
  refine ⟨_, l, fb, D, m, rv', f', us', rP_mk _ _ _, ?_, ?_, hm, hW.sup _ l hπ hs, ?_, hf', hu', hρ'⟩
  · simp only [rF_instance, rI_argument, hb, Option.map_none]
  · simpa [rP] using hD
  · simpa [rP] using hsh'

/-- `MayRead'` of a place of the regions, renamed. -/
theorem mayRead_swap (H : QueryDepthW.TS.Hyp w A L) (hW : WLaws w (swapK R1 R2) (Below R1 R2))
    (hc : OneClass w R1 R2 dd) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    {π ρ : Place} (h : MayRead' w π ρ) (hπ : oP (Below R1 R2) π) :
    MayRead' w (rP (swapK R1 R2) π) (rP (swapK R1 R2) ρ) := by
  rcases mayRead_ren hW h hπ with ⟨-, h'⟩ | ⟨hop, -⟩
  · exact h'
  · exact openRead_mayRead (openRead_swap H hW hc hO hop hπ)

/-- **`MayRead'` of a place of the regions is renamed with it, both ways, for every place read.** -/
theorem mayRead_iff (H : QueryDepthW.TS.Hyp w A L) (hW : WLaws w (swapK R1 R2) (Below R1 R2))
    (hc : OneClass w R1 R2 dd) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    {π : Place} (hπ : oP (Below R1 R2) π) (ρ : Place) :
    MayRead' w π ρ ↔ MayRead' w (rP (swapK R1 R2) π) (rP (swapK R1 R2) ρ) := by
  refine ⟨fun h => mayRead_swap H hW hc hO h hπ, fun h => ?_⟩
  have := mayRead_swap H hW hc hO h (oP_rP hW.laws.keep hπ)
  rwa [rP_rP hW.laws.inv, rP_rP hW.laws.inv] at this

/-- **The global reads of a `given` of the regions, as a set, are mapped onto those of the renamed
`given`**, both ways. -/
theorem openRead_iff (H : QueryDepthW.TS.Hyp w A L) (hW : WLaws w (swapK R1 R2) (Below R1 R2))
    (hc : OneClass w R1 R2 dd) (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k)
    {π : Place} (hπ : oP (Below R1 R2) π) (ρ : Place) :
    OpenRead w π ρ ↔ OpenRead w (rP (swapK R1 R2) π) (rP (swapK R1 R2) ρ) := by
  refine ⟨fun h => openRead_swap H hW hc hO h hπ, fun h => ?_⟩
  have := openRead_swap H hW hc hO h (oP_rP hW.laws.keep hπ)
  rwa [rP_rP hW.laws.inv, rP_rP hW.laws.inv] at this

/-- **Item 5: no two definitions at one root.** A root has one definition: that of the site of a
row it stands for. -/
theorem root_def_unique {R : Key} {d1 d2 : Nat} (h1 : IsRoot w R d1) (h2 : IsRoot w R d2)
    (hO : ∀ k, w.Open k → w.ctx.evidence.KeyOf w.ctx.prog k) : d1 = d2 := by
  obtain ⟨k0, -, hm, hs⟩ := root_site h2 hO
  exact (root_ms h1 _ hm d2 hs).symm

end Class

/-! ## The worlds of `query` and `must` -/

section Worlds

variable {c : Ctx} {A : Annotations} {L : Limits} {R1 R2 : Key} {dd : Nat}

theorem mayRead_iff_widening (hS : Setup c A L) (hc : OneClass (c.widening A L) R1 R2 dd)
    {π : Place} (hπ : oP (Below R1 R2) π) (ρ : Place) :
    MayRead' (c.widening A L) π ρ ↔
      MayRead' (c.widening A L) (rP (swapK R1 R2) π) (rP (swapK R1 R2) ρ) :=
  mayRead_iff (QueryDepthW.TS.hyp_widening hS _) (wlaws_widening hS hc) hc (fun _ hk => hk.2.2)
    hπ ρ

theorem mayRead_iff_accepting (hS : Setup c A L) (hc : OneClass (c.accepting A L) R1 R2 dd)
    {π : Place} (hπ : oP (Below R1 R2) π) (ρ : Place) :
    MayRead' (c.accepting A L) π ρ ↔
      MayRead' (c.accepting A L) (rP (swapK R1 R2) π) (rP (swapK R1 R2) ρ) :=
  mayRead_iff (QueryDepthW.TS.hyp_accepting hS _) (wlaws_accepting hc) hc (fun _ hk => hk) hπ ρ

end Worlds

end Ren

end Lemma.Ir
