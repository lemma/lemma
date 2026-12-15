module
public import Proofs.Query.RustCloseNoZero
public import Proofs.Query.RustCloseGlobalDone
public import Proofs.Query.RustWorldEnsure
public import Proofs.QueryRecordRename

/-! Part C10a of goal 5, run 5: **what a place met by the closure is** in the run of `query`.

A place met in a node is the canonical place of a place asked for (`MetOK`: `Done` of an `Asked`
place), its innermost root is the root of its node, a prefix of its path. From the run:

- it is good and of a region (`same_canon`, `loop_inv`), and satisfies the check `NoZ`
  (`asked_noZ`: every place asked for does; `loop_noZ`), so its `given`, when no argument binds it,
  has no position `0` below the root of its node (`met_noZero`: the premise `hz` of
  `visit_given_specL`);
- a read of it other than `openReads` is asked for (`Asked.demand`, `Demands.read`) and is below
  the root of its node (`read_below`: the premise `a.base node <+: ρ.path` of `route_specL`, by
  `mayReadOwn_ren` with the root swapped for itself, from the check of the regions). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure Lemma.Link.QueryWorld
  Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

section Asked

variable (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {π₀ : Place}
  (hg : GoodP w A π₀) (hF : HoldF (Region w) π₀.frame)

include E hG hg hF

/-- **Every place asked for satisfies the check `NoZ`** when the entry does: a walk reaches
instances that satisfy every check of the world, a read and a demand keep it, and canonicalizing
keeps it (`loop_noZ`). -/
theorem asked_noZ (h0 : HoldF (NoZ w.ctx.prog A) π₀.frame) {σ : Place} (h : Asked w T π₀ σ) :
    HoldF (NoZ w.ctx.prog A) σ.frame := by
  have hch := firstMet_choice E (goodMet_roots hG)
  have hroots := goodMet_roots hG
  induction h with
  | entry => exact h0
  | walk hρ hl hf hw _ =>
    obtain ⟨-, -, hFρ⟩ := asked_good E hG hg hF hρ
    have hm := (state_good E hG hch hl hFρ hf).2.2.2
    exact walk_hold E (worldCheck_noZ E) (toRoot_keys (meets_props E hch hm).1) hw
  | demand hρ hd hq ih =>
    have hc := loop_noZ E hroots hd.choose_spec.1 ih
    exact demands_hold E (worldCheck_noZ E) (same_canon E hG hg hF hρ hd).1 hc hq
  | global hρ hd hq hx ih =>
    have hc := loop_noZ E hroots hd.choose_spec.1 ih
    have hτ := demands_hold E (worldCheck_noZ E) (same_canon E hG hg hF hρ hd).1 hc
      (.read (openRead_mayRead hq))
    exact loop_noZ E hroots hx.choose_spec.1 hτ

/-- **The canonical place of a place asked for** is good, of a region, and satisfies `NoZ`. -/
theorem canon_facts (h0 : HoldF (NoZ w.ctx.prog A) π₀.frame) {ρ c : Place}
    (hρ : Asked w T π₀ ρ) (hd : Done w T ρ c) :
    GoodP w A c ∧ HoldF (Region w) c.frame ∧ HoldF (NoZ w.ctx.prog A) c.frame := by
  have hch := firstMet_choice E (goodMet_roots hG)
  obtain ⟨-, -, hFρ⟩ := asked_good E hG hg hF hρ
  refine ⟨(same_canon E hG hg hF hρ hd).1,
    (loop_inv E hG hch hd.choose_spec.1 hFρ (fixedIn_zero T _)).1,
    loop_noZ E (goodMet_roots hG) hd.choose_spec.1 (asked_noZ E hG hg hF h0 hρ)⟩

end Asked

/-- **The `given` of a place met, when no argument binds it, has no position `0` below the root of
its node** (the premise `hz` of `visit_given_specL`). -/
theorem met_noZero (E : Demand.Env w A L) {π : Place} (hg : GoodP w A π)
    (hN : HoldF (NoZ w.ctx.prog A) π.frame) {B : Key} (hinn : Innermost (Place.path π) B.length) :
    ∀ l fb, π.expr = .given l fb → π.frame.instance.argument l = none →
      Segment.position 0 ∉ π.frame.instance.path.drop B.length := by
  intro l fb he hb
  obtain ⟨Φ, e⟩ := π
  simp only at he
  subst he
  exact given_noZero E hg hN hb hinn

/-- **A read other than `openReads` of a place of a region is below the innermost root of the
place** (the premise `a.base node <+: ρ.path` of `route_specL`): the place holds only keys below its
innermost root `B` (the check of the regions), and such a read keeps that (`mayReadOwn_ren` with
`B` swapped for itself). -/
theorem read_below (E : Demand.Env w A L) {π q : Place} (hF : HoldF (Region w) π.frame) {B : Key}
    (hinn : Innermost (Place.path π) B.length) (hB : B <+: Place.path π)
    (hr : MayReadOwn w π q) : B <+: Place.path q := by
  rcases hinn with ⟨h0, -⟩ | ⟨hroot, -⟩
  · rw [List.length_eq_zero_iff.mp h0]
    exact List.nil_prefix
  · have ht : (Place.path π).take B.length = B := (List.prefix_iff_eq_take.mp hB).symm
    have hbelow := region_frame hF hroot
    obtain ⟨dd, hR⟩ := (region_inst hF.instance').2.1 _ hroot
    rw [ht] at hbelow hR
    have h := (mayReadOwn_ren (E.wlaws (oneClass_refl hR)) hr hbelow).1
    exact (QueryWorld.oP_path h).elim id id

/-- **A read of the record of a place met is asked for**: the place is the canonical place of a
place asked for, and its record demands what it may read. -/
theorem read_asked {T : List Key} {π₀ ρ π q : Place} (hρ : Asked w T π₀ ρ) (hd : Done w T ρ π)
    (hq : MayRead' w π q) : Asked w T π₀ q :=
  .demand hρ hd (.read hq)

end Lemma.Link.QueryClose
