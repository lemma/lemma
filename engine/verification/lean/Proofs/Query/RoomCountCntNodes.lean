module
public import Proofs.Query.RoomCountCntRest
public import Proofs.Room.O1Frames
public import Proofs.Query.RoomCountSupRecs

/-! **The weighted node bound**. The weights of a finite set
of canonical places of the table of `query` sum to at most the sum over the planner's occurrences
(`Room.occs`) of any weight `Wt` per occurrence, when the weights of the places that lift into each
node of the bound sum to at most `Wt` of the occurrence of that node (`canon_weight_widening`).

- `occS_occWF`: the nodes of the bound (`Expr.occS`) and the planner's occurrences (`occWF` without
  regions) are one list: the same expression, frames and evidence at each index;
- `rootPlaces_sum_le`: the weights of the places of the bound sum, node by node, to at most the
  weights of the occurrences;
- `lift_widening`: what the node bound proves of a finite set of canonical places (`liftP` injective, the
  instances and the nodes within their frames, the lifted places among the places the bound counts),
  for the premises of the node weights;
- `canon_weight_widening`: the weighted count (a fiber sum, so it needs no injectivity);
- `rest_widening`: `KMat ∪ KRead ≤ Cm * (rrSum + matSum)` from the far places per canonical place
  and the node weights;
- `places_fit_widening`: `places ≤ Pid` for `query` from the same two premises, with `canon` (the node bound)
  and `sup` proven. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain

/-! ## The nodes of the bound are the planner's occurrences -/

/-- A node of the bound and an occurrence of the planner with the same expression, frames and
evidence. -/
def NodeOcc (n : Expr × Nat × Bool × Ann × Finset Frame) (o : Occ) : Prop :=
  n.1 = o.e ∧ n.2.1 = o.F ∧ n.2.2.2.1 = o.a

theorem forall₂_flatMap_same {α β γ : Type} {R : β → γ → Prop} (l : List α) (f : α → List β)
    (g : α → List γ) (h : ∀ x ∈ l, List.Forall₂ R (f x) (g x)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons x l ih =>
    simp only [List.flatMap_cons]
    exact List.rel_append (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The nodes of the bound and the occurrences of the planner without regions, index by index.** -/
theorem occS_occWF (P : Program) (A : Annotations) (N : Nat) (M : Memo) :
    ∀ (k : Nat) (S : Finset Frame) (F : Nat) (b : Bool) (a : Ann) (e : Expr) (d : Nat) (W C : Env)
      (xs : List Abs) (pr : Bool),
      List.Forall₂ NodeOcc (Expr.occS M k S F b a e) (occWF P A N false k d W C xs pr F e a) := by
  intro k
  induction k with
  | zero => intro S F b a e d W C xs pr; simp [Expr.occS, occWF]
  | succ k ih =>
    intro S F b a e d W C xs pr
    have key : ∀ (pr' : Bool) (ps : List Expr) (qs : List Ann),
        List.Forall₂ NodeOcc
          (((ps.zip qs).map fun p => (p.1, p.2, F, b, S)).flatMap fun c =>
            Expr.occS M k c.2.2.2.2 c.2.2.1 c.2.2.2.1 c.2.1 c.1)
          ((ps.zip qs).flatMap fun p => occWF P A N false k d W C xs pr' F p.1 p.2) := by
      intro pr' ps qs
      rw [List.flatMap_map]
      exact forall₂_flatMap_same _ _ _ fun p _ => ih S F b p.2 p.1 d W C xs pr'
    simp only [Expr.occS, occWF]
    refine List.Forall₂.cons ⟨rfl, rfl, rfl⟩ ?_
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
           exact List.rel_append (ih S F b al l d W C xs false)
             (ih _ _ true ab body d _ _ _ _))

theorem forall₂_zip_sum_le {β γ : Type} {R : β → γ → Prop} {l₁ : List β} {l₂ : List γ}
    (h : List.Forall₂ R l₁ l₂) (f : β → Nat) (g : γ → Nat)
    (hfg : ∀ x ∈ l₁.zip l₂, f x.1 ≤ g x.2) : (l₁.map f).sum ≤ (l₂.map g).sum := by
  induction h with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfg _ List.mem_cons_self) (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))

/-- The occurrences of the planner of the root `ro` of `d`. -/
noncomputable def rootOccs (P : Program) (A : Annotations) (N d : Nat) (ro : Option Nat × Expr × Ann) :
    List Occ :=
  occWF P A N false (SizeOf.sizeOf ro.2.1 + 1) d (rootEnv P A N d) (rootEnv P A N d) [] false
    (P.framesOf A N d) ro.2.1 ro.2.2

/-- **The weights of the places of the bound sum, node by node, to at most the weights of the
planner's occurrences**: when, at each node paired with its occurrence, the weights of the places
of the node's frames sum to at most `Wt` of the occurrence. -/
theorem rootPlaces_sum_le (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (g : Place → Nat) (Wt : Occ → Nat)
    (h : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccs P A N d ro),
        (x.1.2.2.2.2.toList.map fun Φ => g ⟨Φ, x.1.1⟩).sum ≤ Wt x.2) :
    ((BoundProof.rootPlaces P A N M I).map g).sum ≤ ((occs P A N).map Wt).sum := by
  unfold BoundProof.rootPlaces occs occW
  simp only [List.map_flatMap, Room.sum_flatMap_nat]
  rw [sum_range_zipIdx P.definitions (fun d => ((occD P A N false d (P.framesOf A N d)).map Wt).sum)
    (fun D d => ((D.roots A d).map fun r => ((occWF P A N false (SizeOf.sizeOf r.1 + 1) d
      (rootEnv P A N d) (rootEnv P A N d) [] false (P.framesOf A N d) r.1 r.2).map Wt).sum).sum)
    (fun d hd => by
      simp only [occD, List.getElem?_eq_getElem hd, List.map_flatMap, Room.sum_flatMap_nat])]
  apply list_sum_le
  rintro ⟨D, d⟩ hi
  have hD : P.definitions[d]? = some D := List.mem_zipIdx_iff_getElem?.mp hi
  simp only [Definition.roots, List.map_map]
  apply list_sum_le
  intro ro hro
  simp only [Function.comp_apply]
  exact forall₂_zip_sum_le (occS_occWF P A N M _ _ _ _ _ _ _ _ _ _ _) _ _ (h d D hD ro hro)

/-! ## The weighted count -/

/-- **The weighted count of a finite set of places**: the weights of the places of `s` sum to at
most the weights of the planner's occurrences when the places of `s` that do not lift into a node of
the bound weigh nothing, and at each node the weights of the places of `s` lifted into it sum to at
most `Wt` of its occurrence. A fiber sum: no injectivity is needed. -/
theorem sum_le_occs (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) (s : Finset Place) (r : Place → Nat) (Wt : Occ → Nat)
    (hsz : ∀ π ∈ s, liftP π ∉ BoundProof.rootPlaces P A N M I → r π = 0)
    (hnode : ∀ (d : Nat) (D : Definition), P.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccs P A N d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩), r π).sum ≤ Wt x.2) :
    ∑ π ∈ s, r π ≤ ((occs P A N).map Wt).sum := by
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
  exact hlist.trans (rootPlaces_sum_le P A N M I g Wt hnode)

/-! ## `query`: the facts of the node bound for the node weights, and the counts -/

variable {A : Annotations} {L : Limits} {c : Ctx} {es : List Entry} {e : Entry}
  {rec : Place → ARec → Prop}

/-- **What the node bound proves of a finite set of canonical places of the table of `query`**: `liftP` is
injective on it, its instances (`instS`) are at most `framesOf` per definition, every node of the
bound over them (`gMemo`) has at most its frames, and every lifted place is a place the bound
counts. The facts a proof of the node weights (`hnode` of `rest_widening`) starts from. -/
theorem lift_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {ch : Key → Key} (hch : ClassChoice (c.widening A L) ch)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (s : Finset Place)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) :
    Set.InjOn liftP (↑s : Set Place) ∧
    (∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (instS (c.widening A L) A s d).card ≤ c.prog.framesOf A L.rows d) ∧
    (∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      ∀ ro ∈ D.rootsOf A d, ∀ n ∈ rootNodes (gMemo (c.widening A L) A)
        (instS (c.widening A L) A s d) (c.prog.framesOf A L.rows d) ro, n.2.2.2.2.card ≤ n.2.1) ∧
    (∀ π ∈ s, liftP π ∈ BoundProof.rootPlaces c.prog A L.rows (gMemo (c.widening A L) A)
      (instS (c.widening A L) A s) ∨ liftP π ∈ sizeOfPlaces c.prog (instS (c.widening A L) A s)) := by
  have E := env_widening hS
  have W := chWorld_widening hS
  have hg0 := answer_good_widening hS (chOf c A L) hT e he
  have hcw : ∀ π ∈ s, GoodP (c.widening A L) A π ∧ HoldF (CW (c.widening A L) A) π.frame :=
    fun π hπ => ids_cw_widening hS hT he hch hrep (hs π hπ).1
  have hrecL : ∀ σ a, GoodP (c.widening A L) A σ → HoldF (Legit (c.widening A L)) σ.frame →
      rec σ a → ∀ π ∈ a.reads ++ a.families, GoodP (c.widening A L) A π ∧
        HoldF (Legit (c.widening A L)) π.frame :=
    fun σ a hg hF ha => rep_hold worldCheck_legit E.ranked hg hF (hrep σ a ha)
  have hinj := ids_liftP_injOn (k := .query) E hch (changes_widening hS) hrecL hg0
    (entry_legit_widening hS hT he)
  have hrows : ∀ d, (rowsS (c.widening A L) A s d).card ≤
      if c.prog.RequestRows A d then 2 * L.rows else 0 :=
    fun d => rowsS_card hS rfl hch (fun π hπ => (hcw π hπ).2) d (rowsS_rep0 hS hT he hch hrep s hs d)
  obtain ⟨hI, hn⟩ := instS_count W hS (fun π hπ => (hcw π hπ).2) hrows
    (within_widening hS hT he hch hrep s hs)
  refine ⟨hinj.mono fun π hπ => (hs π hπ).1, hI, hn, fun π hπ => ?_⟩
  obtain ⟨hg, hF⟩ := hcw π hπ
  have hL := legit_of_lp (lp_of_cw hF)
  exact lift_cover_g hS.planned.haccepted.hshaped W L.rows (instS (c.widening A L) A s) hg hL
    (zeroCh_of_legit (changes_widening hS) (OutcomeChain.goodP_frame hg) hL)
    (pin_of_lp (lp_of_cw hF)) (instS_self hπ)

/-- The planner's per occurrence weight of `KMat ∪ KRead`, summed. -/
theorem occs_rest_sum (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) :
    ((occs P A N).map fun o => Cm * (o.rr P A N + o.mat P A N)).sum =
      Cm * (rrSum P A N + matSum P A N) := by
  simp only [rrSum, matSum, List.sum_map_mul_left, List.sum_map_add]

/-- **The node weights** for a weight `r` of the canonical places of the table of `query`: for every
finite set `s` of them, a place of `s` that lifts into no node of the bound weighs nothing (the
lifted sizes, `sizeOfPlaces`), and at every node of the bound over `s` paired with its occurrence
`o`, the weights of the places of `s` lifted into it sum to at most `Cm * (o.rr + o.mat)`. -/
structure NodeWeights (c : Ctx) (A : Annotations) (L : Limits) (ch : Key → Key) (π₀ : Place)
    (rec : Place → ARec → Prop) (r : Place → Nat) : Prop where
  size : ∀ s : Finset Place, (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch π₀ rec) →
    ∀ π ∈ s, liftP π ∉ BoundProof.rootPlaces c.prog A L.rows (gMemo (c.widening A L) A)
      (instS (c.widening A L) A s) → r π = 0
  node : ∀ s : Finset Place, (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch π₀ rec) →
    ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
    ∀ x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A s d)
        (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
      (x.1.2.2.2.2.toList.map fun Φ =>
        ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩), r π).sum ≤
        Cm * (x.2.rr c.prog A L.rows + x.2.mat c.prog A L.rows)

/-- **The weighted node bound for `query`**: under the node weights, the weights of every finite set of
canonical places of the table sum to at most `Cm * (rrSum + matSum)`. -/
theorem canon_weight_widening {ch : Key → Key} {r : Place → Nat}
    (hW : NodeWeights c A L ch e.place rec r) (s : Finset Place)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) ch e.place rec) :
    ∑ π ∈ s, r π ≤ Cm * (rrSum c.prog A L.rows + matSum c.prog A L.rows) := by
  rw [← occs_rest_sum]
  exact sum_le_occs c.prog A L.rows (gMemo (c.widening A L) A) (instS (c.widening A L) A s) s r _
    (hW.size s hs) (hW.node s hs)

/-- **CNT for `query`: `KMat ∪ KRead ≤ Cm * (rrSum + matSum)`**, with the run's choice of
representatives, exact records and the families of the records (`FamsRec`), from two premises on a weight `r` of the canonical places of the
table: the far places of each are held by `r π'` places (`hfar`), and the node weights
(`NodeWeights`). -/
theorem rest_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hfam : FamsRec (c.widening A L) (firstMet (c.widening A L) T) rec)
    (r : Place → Nat)
    (hfar : ∀ π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec,
      FinLe (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π') (r π'))
    (hW : NodeWeights c A L (firstMet (c.widening A L) T) e.place rec r) :
    FinLe (KMat .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec ∪
      KRead .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec)
      (Cm * (rrSum c.prog A L.rows + matSum c.prog A L.rows)) :=
  rest_of_weights hS hT he hG hrep hfam r _ hfar fun s hs => canon_weight_widening hW s hs

/-- **`places ≤ Pid` for `query`**: the places of the table of the run of `query` from an entry of
the answer of `total`, with the run's choice of representatives (`firstMet` of a table the run
keeps, `GoodMet`) and exact records, are held by a finset of at most `Pid` places, given a request of
at most `2^40` cells, the families of the records of the sizes on the reads of the supplied amounts
(`SizeFams`), the families of the records (`FamsRec`), and for a weight `r` of the canonical places the far places (`hfar`) and the node
weights (`NodeWeights`). `canon` is the node bound (`canon_widening_exact`), `sup` is `sup_count_rep`. -/
theorem places_fit_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hreq : c.RequestRepresentable) (hsize : SizeFams (c.widening A L) rec)
    (hfam : FamsRec (c.widening A L) (firstMet (c.widening A L) T) rec) (r : Place → Nat)
    (hfar : ∀ π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec,
      FinLe (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π') (r π'))
    (hW : NodeWeights c A L (firstMet (c.widening A L) T) e.place rec r) :
    FinLe {π | Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec π}
      (Pid c.prog A L.rows) := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  have hc := canon_widening_exact hS hT he hch hrep
  have hsup : FinLe (KSup .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec)
      (3 * Rreq c.prog A L.rows) :=
    sup_count_rep (k := .query) E hreq hS.intake.2.1 (N := L.rows) (le_refl _) hrep hsize
  have hrest := rest_widening hS hT he hG hrep hfam r hfar hW
  have h4 := (hc.union hsup).union hrest
  refine (h4.mono ?_).le ?_
  · intro π hπ
    rcases ids_cover .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec hπ with
      ((h | h) | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · simp only [Pid, Dc]
    rw [← show factors = reqCap / 24 from rfl]
    omega

/-! ## The weight `ncard ∘ RestOf`: the sizes weigh nothing -/

/-- The families of the record of the size of a unit are the place or its row (the Rust: the place,
when its rep is `Top`; `compute` adds no family of another record, as a size recalls no element
source). `FamSrc` at a size place, where `srcs` is empty (`aCompute_families_sizeOf`), for
every record of the run; `SizeFams` is its case on the reads of a supplied amount. The count no
longer needs it: the far places (`RestOf`) hold no family of the record of the canonical place
itself, and the families of the records are `FamsRec`. -/
def SizeFamsRec (w : World) (rec : Place → ARec → Prop) : Prop :=
  ∀ τ a (Φ : Frame) (m u : Nat), rec τ a → τ = ⟨Φ, .sizeOf m u⟩ →
    ∀ σ ∈ a.families, σ = τ ∨ SizeRow w τ σ

/-- **A canonical size of the table of `query` has no far place**: what it reads is its row, on its
path; no element rule leaves its instance. -/
theorem restOf_sizeOf (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) {Φ : Frame} {m u : Nat}
    (hK : (⟨Φ, .sizeOf m u⟩ : Place) ∈
      KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) :
    RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec ⟨Φ, .sizeOf m u⟩ = ∅ := by
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  have hfx := fixed_of_canon E hG (ids_region hS hT he hch hrep hK.1) hK.2
  have near : ∀ ρ, SizeRow (c.widening A L) ⟨Φ, .sizeOf m u⟩ ρ →
      Canon (c.widening A L) (firstMet (c.widening A L) T) 0 ρ ρ := by
    rintro ρ ⟨Φ', m', u', D, e', h1, -, -, rfl⟩
    simp only [Place.mk.injEq] at h1
    obtain ⟨rfl, -⟩ := h1
    exact canonical_samePath hfx rfl
  have noFar : ∀ ρ, ¬ ElemFar (c.widening A L) ⟨Φ, .sizeOf m u⟩ ρ := by
    intro ρ h
    cases h with
    | picked hx _ => simp [Expr.picksFrom?] at hx
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hnc, -, hr | hf | ⟨τ, a, hτ, hτc, -, -⟩⟩
  · exact hnc (near σ (sizeOf_reads hr))
  · exact noFar σ hf
  · rcases hτ with hr | hf
    · exact hτc (near τ (sizeOf_reads hr))
    · exact noFar τ hf

/-- **The field `size` of the node weights for the weight `ncard ∘ RestOf`**: a canonical place that
lifts into no node of the bound lifts into a size (`lift_widening`), and has no far place. -/
theorem nodeWeights_size (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a) (s : Finset Place)
    (hs : ∀ π ∈ s, π ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) :
    ∀ π ∈ s, liftP π ∉ BoundProof.rootPlaces c.prog A L.rows (gMemo (c.widening A L) A)
      (instS (c.widening A L) A s) →
      (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π).ncard = 0 := by
  intro π hπ hnr
  have E : Env (c.widening A L) A L := env_widening hS
  have hch := firstMet_choice E (goodMet_roots hG)
  rcases (lift_widening hS hT he hch hrep s hs).2.2.2 π hπ with h | h
  · exact absurd h hnr
  · obtain ⟨-, -, j, t, ru, -, -, -, -, heq⟩ := mem_sizeOfPlaces.mp h
    have hx : π.expr = .sizeOf t.measure ru.name := congrArg Place.expr heq
    obtain ⟨Φ, x⟩ := π
    simp only at hx
    subst hx
    rw [restOf_sizeOf hS hT he hG hrep (hs _ hπ), Set.ncard_empty]

/-- **`places ≤ Pid` for `query` with the weight `ncard ∘ RestOf`**: as `places_fit_widening`, the
far places of each canonical place finite (`hfin`), and the node weights at the nodes of the bound
(`hnode`); the sizes weigh nothing (`nodeWeights_size`). -/
theorem places_fit_widening_ncard (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {T : List Key} (hG : GoodMet (c.widening A L) T)
    (hrep : ∀ σ a, rec σ a → ARec.Rep (c.widening A L) σ a)
    (hreq : c.RequestRepresentable) (hsize : SizeFams (c.widening A L) rec)
    (hfam : FamsRec (c.widening A L) (firstMet (c.widening A L) T) rec)
    (hfin : ∀ π' ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec,
      (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π').Finite)
    (hnode : ∀ s : Finset Place,
      (∀ π ∈ s, π ∈ KCanon .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec) →
      ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ x ∈ (rootNodes (gMemo (c.widening A L) A) (instS (c.widening A L) A s d)
          (c.prog.framesOf A L.rows d) ro).zip (rootOccs c.prog A L.rows d ro),
        (x.1.2.2.2.2.toList.map fun Φ =>
          ∑ π ∈ s.filter (fun π => liftP π = ⟨Φ, x.1.1⟩),
            (RestOf (c.widening A L) (firstMet (c.widening A L) T) e.place rec π).ncard).sum ≤
          Cm * (x.2.rr c.prog A L.rows + x.2.mat c.prog A L.rows)) :
    FinLe {π | Ids .query (c.widening A L) (firstMet (c.widening A L) T) e.place rec π}
      (Pid c.prog A L.rows) :=
  places_fit_widening hS hT he hG hrep hreq hsize hfam _
    (fun π' hK => ⟨(hfin π' hK).toFinset,
      fun σ hσ => (hfin π' hK).mem_toFinset.mpr (show σ ∈ _ from hσ),
      (Set.ncard_eq_toFinset_card _ (hfin π' hK)).ge⟩)
    ⟨fun s hs => nodeWeights_size hS hT he hG hrep s hs, hnode⟩

end Lemma.Link.RoomCount
