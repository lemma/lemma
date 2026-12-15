module
public import Proofs.Query.RoomCountRenObjs
public import Proofs.Query.RoomCountMemo
public import Proofs.Room.O1Frames

/-! Bounds on keys and objects visited by the renamer.

1. **`hK`: the sub-keys of what a swap renames have at most `Kq` parts.** A check `C` holds of an
   object (`SHold`) when it holds of every instance in it (`HoldV`, `HoldT`, `HoldI`; a frame: its
   instance and its binders; a key: an instance with that path satisfies `C.inst`). It passes from
   an object to its parts (`sHold_kids`), so to every sub-object (`sHold_sub`). With `C = KB` the
   instance of a sub-key is made (`MadeB`), so the key has at most `Kq` parts (`madeB_kq`):
   `sub_key_kq`. The frames of the places of the run are `KB` frames (`ids_kb_query`,
   `ids_kb_must`), and the objects of an exact record of a good place in a `KB` frame satisfy `KB`
   (`sHold_recObjs`: its values and elements are outcomes and elements of the place, its families
   and reads are reads, `hold_mayOut`, `hold_elem`, `rep_hold`). So `hK` of `objCover_renOb` and
   `recCover_renOb` holds (`renOb_kq`, `objCover_renOb_kb`, `recCover_renOb_kb`).
2. **The region bound, weighted** (mirrors `occS_occWF`, `rootPlaces_sum_le`, `sum_le_occs`
   for the regions, without importing them): the nodes of the bound (`Expr.occS`) and the planner's
   occurrences of the regions (`occWF .. true`, any frames) are one list, expression and evidence
   at each index (`occS_occWFR`; the frames differ: a region's body has `F * (len al + 1)` frames,
   the bound's `al.total + F`, so the relation does not hold `F`); the places of the bound weigh,
   node by node, at most the occurrences of the regions of `dd` (`occW .. true (regionFrames dd)`):
   `sum_le_regionOccs`, a fiber sum (no injectivity). The places of the bound do not depend on the
   frame counts the nodes carry (`rootPlaces` takes `framesOf` only as the counts).
3. **`hFr` and `hRec` from a cover and node weights** (`subClo_card_le_regC`): a finite set of
   objects within the objects `ob π` of a finite set `s` of places below the root and objects `Z`,
   with the objects of the places of each node at most `Occ.cells .. true o + o.F` of its region
   occurrence, those of the places that lift into no node and `Z` at most the `sized` terms, has at
   most `regC dd` members; `memoU_card_le_Hren_cover` is `memoU ≤ Hren` from those premises. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Link.RoomLedger Lemma.Link.QueryCanon
  Lemma.Link.QueryWorld

/-! ## 1. `hK`: the sub-keys of what a swap renames -/

section Keys

variable {C : Check}

/-- **A check holds of an object**: of every instance in a value, thunk or instance; of the instance
and the binders of a frame; at a key, of an instance with that path. -/
def SHold (C : Check) : SObj → Prop
  | .key k => ∃ d al, C.inst (.mk d k al)
  | .val v => HoldV C v
  | .thunk t => HoldT C t
  | .inst I => HoldI C I
  | .frame Φ => HoldI C Φ.instance ∧ ∀ b ∈ Φ.bound, HoldT C b.1.1
  | _ => True

/-- **A check that holds of an object holds of its parts.** -/
theorem sHold_kids {x y : SObj} (h : SHold C x) (hy : y ∈ SObj.kids x) : SHold C y := by
  match x, h, hy with
  | .val (.range a b), h, hy =>
    cases h with
    | range ha hb =>
      simp only [SObj.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ha
      · exact hb
  | .val (.list ts), h, hy =>
    cases h with
    | list ht =>
      simp only [SObj.kids, List.mem_map] at hy
      obtain ⟨t, htm, rfl⟩ := hy
      exact ht t htm
  | .val (.inst I), h, hy =>
    cases h with
    | inst hI =>
      simp only [SObj.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact hI
  | .val (.keyed rl), h, hy =>
    cases h with
    | keyed hi hv =>
      simp only [SObj.kids, List.mem_flatMap, List.mem_cons, List.mem_map] at hy
      obtain ⟨q, hq, hy⟩ := hy
      rcases hy with rfl | rfl | ⟨v, hv', rfl⟩
      · exact hi q hq
      · exact HoldV.inst (hi q hq)
      · exact hv q hq v hv'
  | .thunk (.ready v), h, hy =>
    cases h with
    | ready hv =>
      simp only [SObj.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact hv
  | .thunk (.pending e Φ), h, hy =>
    cases h with
    | pending hF =>
      simp only [SObj.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact ⟨hF.instance', hF.bound⟩
  | .inst (.mk d k al), h, hy =>
    cases h with
    | mk hc ha =>
      simp only [SObj.kids, List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨a, ham, rfl⟩
      · exact ⟨d, al, hc⟩
      · exact ha a ham
  | .frame (.mk I [] o), h, hy =>
    simp only [SObj.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact h.1
  | .frame (.mk I (((t, n), op) :: bl) o), h, hy =>
    simp only [SObj.kids, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact h.1
    · exact h.2 _ List.mem_cons_self
    · exact ⟨h.1, fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩
  | .val (.bool _), _, hy => simp [SObj.kids] at hy
  | .val (.num _), _, hy => simp [SObj.kids] at hy
  | .val (.amt _ _), _, hy => simp [SObj.kids] at hy
  | .val (.text _), _, hy => simp [SObj.kids] at hy
  | .key _, _, hy => simp [SObj.kids] at hy
  | .subj .., _, hy => simp [SObj.kids] at hy
  | .src .., _, hy => simp [SObj.kids] at hy
  | .srcs .., _, hy => simp [SObj.kids] at hy

/-- **A check that holds of an object holds of every sub-object.** -/
theorem sHold_sub {x o : SObj} (h : SHold C x) (hs : SubStar x o) : SHold C o := by
  induction hs with
  | refl => exact h
  | tail _ hk ih => exact sHold_kids ih hk

theorem sHold_frame {Φ : Frame} (h : HoldF C Φ) : SHold C (.frame Φ) :=
  ⟨h.instance', h.bound⟩

variable {w : World} {A : Annotations} {L : Limits}

/-- **A key that `KB` holds of has at most `Kq` parts**: it is the path of a made instance. -/
theorem key_kq (E : Demand.Env w A L) {k : Key} (h : SHold (KB w A) (.key k)) :
    k.length ≤ Kq w.ctx.prog A L.rows := by
  obtain ⟨d, al, hm, -⟩ := h
  exact (madeB_kq E hm).2

/-- **Every sub-key of an object that `KB` holds of has at most `Kq` parts.** -/
theorem sub_key_kq (E : Demand.Env w A L) {x : SObj} (h : SHold (KB w A) x) {k : Key}
    (hs : SubStar x (.key k)) : k.length ≤ Kq w.ctx.prog A L.rows :=
  key_kq E (sHold_sub h hs)

/-- **The objects of an exact record of a good place in a frame that satisfies a check the world
keeps satisfy it**: its values are outcomes of the place, its elements elements of it, its families
and reads reads of it. -/
theorem sHold_recObjs (H : WorldCheck w A C) (hR : RankedWorld w A) {σ : Place} {a : ARec}
    (hg : GoodP w A σ) (hF : HoldF C σ.frame) (ha : ARec.Rep w σ a) :
    ∀ x ∈ recObjs a, SHold C x := by
  have hval : ∀ v, MayOut w σ (.val v) → SHold C (.val v) := fun v h =>
    FrameHold.hold_mayOut H hR h hg hF
  intro x hx
  unfold recObjs at hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with (hx | ⟨t, ht, rfl⟩) | ⟨π, hπ, rfl⟩
  · have hparts : ∀ p, x ∈ Lemma.Link.QueryWorld.AParts.objs p → a.rep.parts = p →
        (∀ v ∈ p.lists, MayOut w σ (.val v)) → SHold C x := by
      intro p hxp hp hl
      unfold Lemma.Link.QueryWorld.AParts.objs at hxp
      simp only [List.mem_append, List.mem_map] at hxp
      rcases hxp with (⟨v, hv, rfl⟩ | ⟨I, hI, rfl⟩) | ⟨v, hv, rfl⟩
      · exact hval v (hl v hv)
      · exact hval _ ((ha.insts I).mpr (hp ▸ hI))
      · have hk := ha.otherKind v (hp ▸ hv)
        exact hval v ((ha.other v hk.1 hk.2.1 hk.2.2).mpr (hp ▸ hv))
    cases hrep : a.rep with
    | top p =>
      rw [hrep] at hx
      exact hparts p hx (by rw [hrep]; rfl) fun v hv => by
        rw [ha.topLists p hrep] at hv
        cases hv
    | single r =>
      rw [hrep] at hx
      cases hx
    | plain f p =>
      rw [hrep] at hx
      refine hparts p hx (by rw [hrep]; rfl) fun v hv => ?_
      have hlike := ha.listsLike v (by rw [hrep]; exact hv)
      exact (ha.lists v hlike).mpr (by rw [hrep]; exact hv)
  · exact FrameHold.hold_elem H hR ((ha.elems t).mpr (Or.inl ht)) hg hF
  · have hπ' : π ∈ a.reads ++ a.families := by
      rcases hπ with h | h <;> simp [h]
    exact sHold_frame (rep_hold H hR hg hF ha π hπ').2

variable {Fr : Key → Finset Place} {Rs : Key → Finset ARec} {R : Key}

/-- **`hK` of `objCover_renOb` and `recCover_renOb`**: when the frames renamed at `R` are `KB`
frames and the records renamed back are exact records of good places in `KB` frames, every key in
`renOb Fr Rs R` has at most `Kq` parts. -/
theorem renOb_kq (E : Demand.Env w A L) (hFr : ∀ π ∈ Fr R, HoldF (KB w A) π.frame)
    (hRs : ∀ a ∈ Rs R, ∃ σ, GoodP w A σ ∧ HoldF (KB w A) σ.frame ∧ ARec.Rep w σ a) :
    ∀ k, SObj.key k ∈ renOb Fr Rs R → k.length ≤ Kq w.ctx.prog A L.rows := by
  intro k hk
  rcases Finset.mem_union.mp hk with h | h
  · obtain ⟨x, hx, hs⟩ := mem_subClo.mp h
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
    exact sub_key_kq E (sHold_frame (hFr π hπ)) hs
  · obtain ⟨x, hx, hs⟩ := mem_subClo.mp h
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨σ, hg, hF, hrep⟩ := hRs a ha
    exact sub_key_kq E
      (sHold_recObjs (worldCheck_kb E) E.ranked hg hF hrep x (List.mem_toFinset.mp hxa)) hs

/-- **The frame of a place renamed at a root met is covered, with no key premise**: `objCover_renOb`
with `hK` from `renOb_kq`. -/
theorem objCover_renOb_kb {nodes : List ir.program.Node} {U : Univ} {X : Finset Key}
    {ch : Key → Key} (E : Demand.Env w A L) (hU : memoU X ch (renOb Fr Rs) ⊆ U.memo) (hR : R ∈ X)
    {π : Place} (hπ : π ∈ Fr R) (hFr : ∀ π ∈ Fr R, HoldF (KB w A) π.frame)
    (hRs : ∀ a ∈ Rs R, ∃ σ, GoodP w A σ ∧ HoldF (KB w A) σ.frame ∧ ARec.Rep w σ a) :
    ObjCover nodes U (Kq w.ctx.prog A L.rows) R (ch R) (.frame π.frame) :=
  objCover_renOb hU hR hπ (renOb_kq E hFr hRs)

/-- **A record renamed back at a root met is covered, with no key premise**: `recCover_renOb` with
`hK` from `renOb_kq`. -/
theorem recCover_renOb_kb {nodes : List ir.program.Node} {U : Univ} {X : Finset Key}
    {ch : Key → Key} (E : Demand.Env w A L) (hU : memoU X ch (renOb Fr Rs) ⊆ U.memo) (hR : R ∈ X)
    {a : ARec} (ha : a ∈ Rs R) (hFr : ∀ π ∈ Fr R, HoldF (KB w A) π.frame)
    (hRs : ∀ a ∈ Rs R, ∃ σ, GoodP w A σ ∧ HoldF (KB w A) σ.frame ∧ ARec.Rep w σ a) :
    RecCover nodes U (Kq w.ctx.prog A L.rows) R (ch R) a :=
  recCover_renOb hU hR ha (renOb_kq E hFr hRs)

end Keys

/-! ## 2. The region bound, weighted -/

section Region

/-- A node of the bound and an occurrence of the planner with the same expression and evidence (the
frames differ in a region: `F * (len al + 1)` at a body, the bound's `al.total + F`). -/
def NodeOccR (n : Expr × Nat × Bool × Ann × Finset Frame) (o : Occ) : Prop :=
  n.1 = o.e ∧ n.2.2.2.1 = o.a

theorem forall₂_flatMapR {α β γ : Type} {R : β → γ → Prop} (l : List α) (f : α → List β)
    (g : α → List γ) (h : ∀ x ∈ l, List.Forall₂ R (f x) (g x)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x l ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The nodes of the bound and the planner's occurrences, with or without regions and with any
frames, index by index**: the same expression and evidence. -/
theorem occS_occWFR (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (M : Memo) :
    ∀ (k : Nat) (S : Finset Frame) (F F' : Nat) (b : Bool) (a : Ann) (e : Expr) (d : Nat)
      (W C : Env) (xs : List Abs) (pr : Bool),
      List.Forall₂ NodeOccR (Expr.occS M k S F b a e) (occWF P A N reg k d W C xs pr F' e a) := by
  intro k
  induction k with
  | zero => intro S F F' b a e d W C xs pr; simp [Expr.occS, occWF]
  | succ k ih =>
    intro S F F' b a e d W C xs pr
    have key : ∀ (pr' : Bool) (ps : List Expr) (qs : List Ann),
        List.Forall₂ NodeOccR
          (((ps.zip qs).map fun p => (p.1, p.2, F, b, S)).flatMap fun c =>
            Expr.occS M k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1)
          ((ps.zip qs).flatMap fun p => occWF P A N reg k d W C xs pr' F' p.1 p.2) := by
      intro pr' ps qs
      rw [List.flatMap_map]
      exact forall₂_flatMapR _ _ _ fun p _ => ih S F F' b p.2 p.1 d W C xs pr'
    simp only [Expr.occS, occWF]
    refine List.Forall₂.cons ⟨rfl, rfl⟩ ?_
    unfold Expr.kids
    cases hbo : e.bodyOp? with
    | none => exact key _ _ _
    | some x =>
      simp only
      rcases hp : e.parts with _ | ⟨l, _ | ⟨body, _ | ⟨_, _⟩⟩⟩ <;>
        rcases ha : a.parts with _ | ⟨al, _ | ⟨ab, _ | ⟨_, _⟩⟩⟩ <;>
        first
        | exact key _ _ _
        | (simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
           exact List.rel_append (ih S F F' b al l d W C xs false)
             (ih _ _ _ true ab body d _ _ _ _))

theorem forall₂_zip_sum_leR {β γ : Type} {R : β → γ → Prop} {l₁ : List β} {l₂ : List γ}
    (h : List.Forall₂ R l₁ l₂) (f : β → Nat) (g : γ → Nat)
    (hfg : ∀ x ∈ l₁.zip l₂, f x.1 ≤ g x.2) : (l₁.map f).sum ≤ (l₂.map g).sum := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfg _ List.mem_cons_self) (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))

/-- The planner's occurrences of the root `ro` of `d`, with `Fr d` frames, with or without regions. -/
noncomputable def rootOccsR (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (Fr : Nat → Nat)
    (d : Nat) (ro : Option Nat × Expr × Ann) : List Occ :=
  occWF P A N reg (SizeOf.sizeOf ro.2.1 + 1) d (rootEnv P A N d) (rootEnv P A N d) [] false
    (Fr d) ro.2.1 ro.2.2

/-- **The weights of the places of the bound sum, node by node, to at most the weights of the
planner's occurrences with `Fr` frames per definition** (with or without regions): when, at each
node paired with its occurrence, the weights of the places of the node's frames sum to at most `Wt`
of the occurrence. The places of the bound do not depend on the frame counts. -/
theorem rootPlaces_sum_leR (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (Fr : Nat → Nat)
    (M : Memo) (I : Nat → Finset Instance) (g : Place → Nat) (Wt : Occ → Nat)
    (h : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccsR P A N reg Fr d ro),
        (x.1.2.2.2.2.toList.map fun Φ => g ⟨Φ, x.1.1⟩).sum ≤ Wt x.2) :
    ((BoundProof.rootPlaces P A N M I).map g).sum ≤ ((occW P A N reg Fr).map Wt).sum := by
  unfold BoundProof.rootPlaces occW
  simp only [List.map_flatMap, Room.sum_flatMap_nat]
  rw [sum_range_zipIdx P.definitions (fun d => ((occD P A N reg d (Fr d)).map Wt).sum)
    (fun D d => ((D.roots A d).map fun r => ((occWF P A N reg (SizeOf.sizeOf r.1 + 1) d
      (rootEnv P A N d) (rootEnv P A N d) [] false (Fr d) r.1 r.2).map Wt).sum).sum)
    (fun d hd => by
      simp only [occD, List.getElem?_eq_getElem hd, List.map_flatMap, Room.sum_flatMap_nat])]
  apply list_sum_le
  rintro ⟨D, d⟩ hi
  have hD : P.definitions[d]? = some D := List.mem_zipIdx_iff_getElem?.mp hi
  simp only [Definition.roots, List.map_map]
  apply list_sum_le
  intro ro hro
  simp only [Function.comp_apply]
  exact forall₂_zip_sum_leR (occS_occWFR P A N reg M _ _ _ _ _ _ _ _ _ _ _ _) _ _ (h d D hD ro hro)

/-- **The weighted count over the planner's occurrences with `Fr` frames** (with or without
regions): the weights of the places of `s` sum to at most the weights of the occurrences when the
places of `s` that do not lift into a node of the bound weigh nothing, and at each node the weights
of the places of `s` lifted into it sum to at most `Wt` of its occurrence. A fiber sum: no
injectivity is needed. -/
theorem sum_le_occsR (P : Program) (A : Annotations) (N : Nat) (reg : Bool) (Fr : Nat → Nat)
    (M : Memo) (I : Nat → Finset Instance) (s : Finset Place) (r : Place → Nat) (Wt : Occ → Nat)
    (hsz : ∀ π ∈ s, liftP π ∉ BoundProof.rootPlaces P A N M I → r π = 0)
    (hnode : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccsR P A N reg Fr d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩), r π).sum ≤ Wt x.2) :
    ∑ π ∈ s, r π ≤ ((occW P A N reg Fr).map Wt).sum := by
  set RP := BoundProof.rootPlaces P A N M I
  let g : Place → Nat := fun q => ∑ π ∈ s.filter (fun π => liftP π = q), r π
  have hsplit : ∑ π ∈ s, r π = ∑ π ∈ s.filter (fun π => liftP π ∈ RP), r π := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun π => liftP π ∈ RP)]
    have : ∑ π ∈ s.filter (fun π => ¬ liftP π ∈ RP), r π = 0 :=
      Finset.sum_eq_zero fun π hπ =>
        hsz π (Finset.mem_filter.mp hπ).1 (Finset.mem_filter.mp hπ).2
    omega
  have hfib : ∑ π ∈ s.filter (fun π => liftP π ∈ RP), r π = ∑ q ∈ RP.toFinset, g q := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun π => liftP π ∈ RP))
      (t := RP.toFinset) (g := liftP) (fun π hπ => List.mem_toFinset.mpr (Finset.mem_filter.mp hπ).2)]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [g, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext π
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, h3 ▸ List.mem_toFinset.mp hq, h3⟩
  have hlist : ∑ q ∈ RP.toFinset, g q ≤ (RP.map g).sum := by
    rw [Finset.sum_list_map_count]
    refine Finset.sum_le_sum fun q hq => ?_
    have : 1 ≤ RP.count q := List.count_pos_iff.mpr (List.mem_toFinset.mp hq)
    simp only [smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ this
  rw [hsplit, hfib]
  exact hlist.trans (rootPlaces_sum_leR P A N reg Fr M I g Wt hnode)

/-- **The region bound, weighted**: the weights of a finite set of places sum to at most the weights
of the occurrences of the regions of `dd` (`occW .. true (regionFrames dd)`), when the places that
lift into no node of the bound over the instances `I` weigh nothing and the places lifted into each
node weigh at most its region occurrence. -/
theorem sum_le_regionOccs (P : Program) (A : Annotations) (N dd : Nat) (M : Memo)
    (I : Nat → Finset Instance) (s : Finset Place) (r : Place → Nat) (Wt : Occ → Nat)
    (hsz : ∀ π ∈ s, liftP π ∉ BoundProof.rootPlaces P A N M I → r π = 0)
    (hnode : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip
          (rootOccsR P A N true (regionFrames P A N dd) d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩), r π).sum ≤ Wt x.2) :
    ∑ π ∈ s, r π ≤ ((occW P A N true (regionFrames P A N dd)).map Wt).sum :=
  sum_le_occsR P A N true (regionFrames P A N dd) M I s r Wt hsz hnode

end Region

/-! ## 3. `hFr` and `hRec` from a cover and node weights -/

section Count

/-- **The count of a set of objects of the region of one root of `dd`**: the objects are within
the objects `ob π` of a finite set `s` of places and a set `Z`; at every node of the bound over the
instances `I` (memo `M`), paired with its region occurrence `o`, the objects of the places of `s`
lifted into it number at most `Occ.cells .. true o + o.F`; the objects of the places of `s` that lift
into no node, with `Z`, at most the `sized` terms of `regC` (the places that check the size of a
unit). -/
def RegionCount (P : Program) (A : Annotations) (N dd : Nat) (X : Finset SObj) : Prop :=
  ∃ (M : Memo) (I : Nat → Finset Instance) (s : Finset Place) (ob : Place → Finset SObj)
    (Z : Finset SObj),
    X ⊆ s.biUnion ob ∪ Z ∧
    (∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip
          (rootOccsR P A N true (regionFrames P A N dd) d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩), (ob π).card).sum ≤
          Occ.cells P A N true x.2 + x.2.F) ∧
    (∑ π ∈ s.filter (fun π => liftP π ∉ BoundProof.rootPlaces P A N M I), (ob π).card) +
        Z.card ≤
      sized P (regionFrames P A N dd) * cellsSize P A N + 2 * sized P (regionFrames P A N dd)

/-- **A set of objects counted by `RegionCount` has at most `regC dd` members.** -/
theorem card_le_regC {P : Program} {A : Annotations} {N dd : Nat} {X : Finset SObj}
    (h : RegionCount P A N dd X) : X.card ≤ regC P A N dd := by
  obtain ⟨M, I, s, ob, Z, hcov, hnode, hrest⟩ := h
  set RP := BoundProof.rootPlaces P A N M I
  let r : Place → Nat := fun π => if liftP π ∈ RP then (ob π).card else 0
  have hr : ∑ π ∈ s, r π ≤
      ((occW P A N true (regionFrames P A N dd)).map fun o => Occ.cells P A N true o + o.F).sum := by
    refine sum_le_regionOccs P A N dd M I s r _ (fun π _ hπ => ite_eq_right_iff.mpr fun h => absurd h hπ)
      fun d D hD ro hro x hx => (List.sum_le_sum fun Φ _ => ?_).trans (hnode d D hD ro hro x hx)
    exact Finset.sum_le_sum fun π _ => by
      simp only [r]
      split <;> omega
  have hsplit : ∑ π ∈ s, (ob π).card =
      ∑ π ∈ s, r π + ∑ π ∈ s.filter (fun π => liftP π ∉ RP), (ob π).card := by
    rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [r]
    split <;> simp_all
  have hX : X.card ≤ ∑ π ∈ s, (ob π).card + Z.card :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_biUnion_le _))
  have hsum : ((occW P A N true (regionFrames P A N dd)).map fun o => Occ.cells P A N true o + o.F).sum =
      ((occW P A N true (regionFrames P A N dd)).map (Occ.cells P A N true)).sum +
        ((occW P A N true (regionFrames P A N dd)).map (·.F)).sum := List.sum_map_add
  unfold regC regB
  omega

/-- **`memoU ≤ Hren` from the region counts**: `memoU_card_le_Hren_of` with `hFr` and `hRec` from
`RegionCount` of the sub-objects of the frames renamed and of the records renamed back at each root
met. -/
theorem memoU_card_le_Hren_region {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}
    {r : Key → Option ReqVal} (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X)
    (hs : ∀ R ∈ X, Sited w R) (Fr : Key → Finset Place) (Rs : Key → Finset ARec)
    (hFr : ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      RegionCount w.ctx.prog A L.rows dd (subClo ((Fr R).image fun π => SObj.frame π.frame)))
    (hRec : ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      RegionCount w.ctx.prog A L.rows dd (subClo ((Rs R).biUnion fun a => (recObjs a).toFinset))) :
    (memoU X ch (renOb Fr Rs)).card ≤ Hren w.ctx.prog A L.rows :=
  memoU_card_le_Hren_of E hch hreq hX hs Fr Rs (fun R hR dd hdd => card_le_regC (hFr R hR dd hdd))
    fun R hR dd hdd => card_le_regC (hRec R hR dd hdd)

end Count

end Lemma.Link.RoomCount
