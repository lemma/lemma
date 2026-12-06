module
public import Proofs.QueryClosure
public import Proofs.QueryClosureWalk

/-! G13 for `known` (proof plan sections 2.7 and 2.8, part B4b): the reach graph and the known graph
that `reach_graph` and `known_graph` of `graph.rs` build from the closure `Reaches` of the place of
an entry of an answer spell exactly the keys of `Reach` and of `Known` (`closed_reach`,
`closed_known`).

What the rule of a `given` that no argument binds consults (`Ctx.Consults`) is, in a request that
widens the request (`consults_split`):

- its own key;
- the row keys of the value that the request supplies at a key its key matches, when the value has
  the shape of the member: only at node 0, as no key below a root is supplied;
- when a request of the world may yet supply it (`World.Supplies`, `GivenAt::open`), the row keys of
  every value of the shape of the member, which the site walk spells (`openWalk_iff`).

So the reach graph is the graph of the closure with every `given` (`closedGraph cl allSel`) and the
keys that `consults_rows` adds (`RowsSpelled` with every end). The known graph keeps the `given`s
whose key is of a member with a fallback (`knownSel`, `key_of_fallback` of the key at the root of
the node; every root of a class gives the same answer, `own_fallback`), the keys that
`consults_rows` adds with the fallback ends, and every key the request supplies that the reach graph
spells. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Closure

open Ren Demand FramesSitedProof QueryFinitePattern

/-! ## The graphs -/

/-- Every `given`: the own keys of the reach graph. -/
def allSel (_ : AGiven) : Bool := true

/-- The `given`s whose own key the known graph keeps (`known_graph`): the key at the root of its
node, with every position `0` made `1`, is of a member with a fallback (`key_of_fallback`). -/
noncomputable def knownSel (c : Ctx) (cl : AClosed) (g : AGiven) : Bool :=
  decide (c.evidence.KeyOfFallback c.prog
    (zeroToOne (cl.base g.node ++ (g.inst ++ [.label g.label]))))

/-- The row keys of the value that the request supplies for a `given`, when it has the shape of the
member, through at most `L.rows` rows (`consults_rows`, the supplied value). -/
def SupKeys (c : Ctx) (L : Limits) (g : AGiven) (k : Key) : Prop :=
  ∃ D m rv, c.prog.definitions[g.definition]? = some D ∧ D.member g.label = some m ∧
    g.supplied = some rv ∧ Shape c g.definition g.label m.ty rv ∧ ReqVal.RowKey rv k ∧
    Key.rows k ≤ L.rows

/-- The keys that `consults_rows` adds for the `given`s of a closure, from the start: the row keys
of the supplied values that `F` keeps, and the site walk with the ends `sel` of every `given` that a
request of the world may yet supply. -/
def RowsSpelled (c : Ctx) (L : Limits) (cl : AClosed) (F : Key → Prop) (sel : Nat → Nat → Prop)
    (k : Key) : Prop :=
  ∃ g ∈ cl.givens, (SupKeys c L g k ∧ F k) ∨ (g.opens = true ∧ OpenWalk c L g.definition g.label sel k)

/-- The keys of the reach graph (`reach_graph`): the own key of every `given`, and what
`consults_rows` adds with every end (`Ends::All`). -/
def ReachSpells (c : Ctx) (L : Limits) (cl : AClosed) (k : Key) : Prop :=
  (closedGraph cl allSel).Spells k ∨ RowsSpelled c L cl (fun _ => True) (fun _ _ => True) k

/-- The keys of the known graph (`known_graph`): the own keys that `knownSel` keeps, what
`consults_rows` adds with the fallback ends (`Ends::Fallback`), and every key the request supplies
that the reach graph spells. -/
def KnownSpells (c : Ctx) (L : Limits) (cl : AClosed) (k : Key) : Prop :=
  (closedGraph cl (knownSel c cl)).Spells k ∨
    RowsSpelled c L cl (c.evidence.KeyOfFallback c.prog) (HasFallback c.prog) k ∨
    (c.req k ≠ none ∧ ReachSpells c L cl k)

/-! ## What a `given` consults -/

section Consults

variable {c : Ctx} {A : Annotations} {L : Limits}

/-- **What the rule of a `given` consults**: its own key; the row keys of the value that the request
supplies at a key its key matches; and, when a request of the world may yet supply it, the row keys
of every value of the shape of the member. -/
theorem consults_split (hS : Setup c A L) {Φ : Frame} {l : Nat} {fb : Option Expr} {κ : Key} :
    c.Consults L ⟨Φ, .given l fb⟩ κ ↔ Φ.instance.argument l = none ∧
      (κ = Φ.keyOf l ∨
        (∃ K rv D m, Key.Matches (Φ.keyOf l) K ∧ c.req K = some rv ∧
          c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
          Shape c Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ ∧ Key.rows κ ≤ L.rows) ∨
        ((c.widening A L).Supplies Φ l ∧ ∃ D m rv,
          c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
          Shape c Φ.instance.definition l m.ty rv ∧ ReqVal.RowKey rv κ ∧ Key.rows κ ≤ L.rows)) := by
  constructor
  · rintro ⟨Φ', l', fb', heq, hb, hκ⟩
    simp only [Place.mk.injEq, Expr.given.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    refine ⟨hb, ?_⟩
    rcases hκ with hκ | ⟨c', K, rv, D, m, hW, hKm, hrv, hD, hmm, hsh, hrk, hrows⟩
    · exact Or.inl hκ
    have hsh' : Shape c Φ.instance.definition l m.ty rv := finP_shape_congr hW.1.1 hW.1.2.2.1 hsh
    cases hK : c.req K with
    | some v =>
      have h1 := hW.1.2.2.2.1 K v hK
      rw [hrv] at h1
      cases h1
      exact Or.inr (Or.inl ⟨K, rv, D, m, hKm, hK, hD, hmm, hsh', hrk, hrows⟩)
    | none =>
      have hne : c'.req K ≠ none := by rw [hrv]; simp
      have hev : c'.evidence = c.evidence := Ctx.evidence_eq hW.1.1 hW.1.2.2.1
      have hKO : c.evidence.KeyOf c.prog K := by
        have := hW.2 K hne
        rwa [hev, hW.1.1] at this
      exact Or.inr (Or.inr ⟨⟨K, hKm, hK, hW.1.2.2.2.2 K hK hne, hKO⟩, D, m, rv, hD, hmm, hsh', hrk,
        hrows⟩)
  · rintro ⟨hb, hκ | ⟨K, rv, D, m, hKm, hK, hD, hmm, hsh, hrk, hrows⟩ |
      ⟨⟨K, hKm, hO⟩, D, m, rv, hD, hmm, hsh, hrk, hrows⟩⟩
    · exact ⟨Φ, l, fb, rfl, hb, Or.inl hκ⟩
    · exact ⟨Φ, l, fb, rfl, hb, Or.inr ⟨c, K, rv, D, m, finP_widens_refl hS, hKm, hK, hD, hmm, hsh,
        hrk, hrows⟩⟩
    · obtain ⟨hK, hNF, hKO⟩ : c.req K = none ∧ c.evidence.KeyOfNoFallback c.prog K ∧
          c.evidence.KeyOf c.prog K := hO
      let c' : Ctx := { c with req := fun x => if x = K then some rv else c.req x }
      have hW : Widens c c' := by
        refine ⟨⟨rfl, rfl, rfl, fun x v hx => ?_, fun x hx hx' => ?_⟩, fun x hx => ?_⟩
        · show (if x = K then some rv else c.req x) = some v
          by_cases hxK : x = K
          · subst hxK; rw [hK] at hx; cases hx
          · simp only [hxK, ↓reduceIte]; exact hx
        · by_cases hxK : x = K
          · subst hxK; exact hNF
          · exact (hx' (by
              show (if x = K then some rv else c.req x) = none
              simp only [hxK, ↓reduceIte]; exact hx)).elim
        · change c.evidence.KeyOf c.prog x
          by_cases hxK : x = K
          · subst hxK; exact hKO
          · exact hS.intake.1 x (by
              have : (if x = K then some rv else c.req x) ≠ none := hx
              simpa only [hxK, ↓reduceIte] using this)
      exact ⟨Φ, l, fb, rfl, hb, Or.inr ⟨c', K, rv, D, m, hW, hKm,
        (by show (if K = K then some rv else c.req K) = some rv; simp), hD, hmm,
        finP_shape_congr (c := c') (c' := c) rfl rfl hsh, hrk, hrows⟩⟩

end Consults

/-! ## A `given` of a node, renamed -/

section Renamed

variable {w : World} {A : Annotations} {L : Limits} {cl : AClosed} {n : Nat} {P : Key}

theorem rF_nil (h : cl.base n = []) (Φ : Frame) : rF (swapK (cl.base n) []) Φ = Φ := by
  rw [h]
  have : swapK ([] : Key) [] = fun k => k := funext swapK_nil
  rw [this]
  exact rF_id Φ

/-- **A request of the world may yet supply a `given` of a node renamed to a root that the node
stands for exactly when it may supply the `given`.** -/
theorem supplies_unfold (E : Env w A L) (hc : Corr w cl n P) {Φ : Frame}
    (hΦ : oF (Below (cl.base n) (cl.base n)) Φ) (l : Nat) :
    w.Supplies (rF (swapK (cl.base n) P) Φ) l ↔ w.Supplies Φ l := by
  rcases hc with ⟨h0, rfl⟩ | ⟨dd, hc⟩
  · rw [rF_nil h0]
  have hW := E.wlaws hc
  have hK : oF (Below (cl.base n) P) Φ := oF_mono (fun _ hk => hk.elim Or.inl Or.inl) hΦ
  constructor
  · intro hs
    have := hW.sup _ l (oF_rF hW.laws.keep hK) hs
    rwa [rF_rF hW.laws.inv] at this
  · exact hW.sup Φ l hK

end Renamed

/-! ## G13 for the reach -/

section Reach

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry} {cl : AClosed}

/-- The places that `Reaches` reaches from the place of an entry of an answer are good and satisfy
the check of the reached roots. -/
theorem reaches_hold (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} (h : Reaches (c.widening A L) e.place ρ) :
    GoodP (c.widening A L) A ρ ∧ HoldF (Demand.Reach (c.widening A L)) ρ.frame := by
  have hR := (env_widening hS).ranked
  induction h with
  | here => exact ⟨QueryDepthW.Rank.answer_good_widening hS _ hT e he, entry_reach hS hT he⟩
  | read _ hr ih =>
    exact ⟨(hR.read ih.1 hr).1, hold_mayRead (worldCheck_reach hS) hR hr ih.1 ih.2⟩

/-- The `given` of a place of a node that no argument binds, as `close` records it. -/
noncomputable def givenOf (c : Ctx) (A : Annotations) (L : Limits) (cl : AClosed) (n : Nat)
    (Φ : Frame) (l : Nat) (fb : Option Expr) : AGiven :=
  ⟨n, ⟨Φ, .given l fb⟩, Φ.instance.path.drop (cl.base n).length, Φ.instance.definition, l,
    fb.isSome, if n = 0 then c.req (Φ.keyOf l) else none,
    decide ((c.widening A L).Supplies Φ l)⟩

/-- The path of the instance of a place of a node below the root of the node. -/
theorem givenOf_path {time : Nat → Place → Nat} {etime : Nat × Key × Nat → Nat} {π₀ : Place}
    {kind : ClosureKind} (hcl : ClosedCore (c.widening A L) cl π₀ kind time etime) {n : Nat}
    {Φ : Frame} {l : Nat} {fb : Option Expr} (hp : ⟨Φ, .given l fb⟩ ∈ cl.places n) :
    cl.base n ++ Φ.instance.path.drop (cl.base n).length = Φ.instance.path ∧
      cl.base n <+: Φ.instance.path := by
  have hbase : cl.base n <+: Φ.instance.path :=
    (oI_path _ (oF_instance _ (hcl.below n _ hp))).elim id id
  exact ⟨List.prefix_iff_eq_append.mp hbase, hbase⟩

theorem givenOf_mem {time : Nat → Place → Nat} {etime : Nat × Key × Nat → Nat} {π₀ : Place}
    {kind : ClosureKind} (hcl : ClosedCore (c.widening A L) cl π₀ kind time etime) {n : Nat}
    {Φ : Frame} {l : Nat} {fb : Option Expr} (hp : ⟨Φ, .given l fb⟩ ∈ cl.places n)
    (hb : Φ.instance.argument l = none) : givenOf c A L cl n Φ l fb ∈ cl.givens :=
  (hcl.givens _).mpr ⟨Φ, l, fb, rfl, hp, hb, rfl, rfl, rfl, (givenOf_path hcl hp).1.symm, rfl,
    decide_eq_true_iff⟩

/-- The key of a `given` of a node renamed along a walk: the root of the walk, then the parts of
the key below the root of the node. -/
theorem key_unfold {B P : Key} {Φ : Frame} {l : Nat} (hbase : B <+: Φ.instance.path) :
    (rF (swapK B P) Φ).keyOf l = P ++ (Φ.instance.path.drop B.length ++ [.label l]) := by
  simp only [Frame.keyOf, rF_instance, rI_path]
  rw [swap_one hbase, List.append_assoc]

theorem no_zero_rowKey {d l : Nat} {T : Ty} {rv : ReqVal} {κ : Key} (hsh : Shape c d l T rv)
    (h : ReqVal.RowKey rv κ) : Segment.position 0 ∉ κ := by
  obtain ⟨-, -, -, -, -, -, -, h0⟩ := finP_rowKey_prefix hsh h
  exact h0

/-- **G13 for the reach** (proof plan 2.8): the reach graph that `reach_graph` builds from the
closure `Reaches` of the place of an entry of an answer spells exactly the keys of `Reach`. -/
theorem closed_reach (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hcl : ClosedSem (c.widening A L) cl e.place .reaches) :
    ∀ k, Reach c A L e.place k ↔ ReachSpells c L cl k := by
  obtain ⟨time, etime, hcl⟩ := hcl
  have E := env_widening hS
  intro k
  unfold ReachSpells
  rw [closedGraph_spells hcl.graph]
  constructor
  · rintro ⟨ρ, κ, hr, hcon, hm⟩
    obtain ⟨es', n, P, ⟨Φ0, e0⟩, hw, hp, rfl⟩ := complete E hcl (closes_reaches.mpr hr)
    obtain ⟨Φ', l, fb, heq, -⟩ := id hcon
    simp only [unfoldP, rP, Place.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [unfoldP, rP] at hcon hr
    obtain ⟨hb, hκ⟩ := (consults_split hS).mp hcon
    have hb0 : Φ0.instance.argument l = none := by
      rw [rF_instance, rI_argument, Option.map_eq_none_iff] at hb; exact hb
    obtain ⟨hpath, hbase⟩ := givenOf_path hcl hp
    have hg := givenOf_mem hcl hp hb0
    have hd : (rF (swapK (cl.base n) P) Φ0).instance.definition = Φ0.instance.definition := by
      simp
    rw [hd] at hκ
    rcases hκ with rfl | ⟨K, rv, D, m, hKm, hK, hD, hmm, hsh, hrk, hrows⟩ |
        ⟨hsup, D, m, rv, hD, hmm, hsh, hrk, hrows⟩
    · refine Or.inl ⟨es', n, P, _, hw, hg, rfl, rfl, ?_⟩
      show Key.Matches (P ++ (Φ0.instance.path.drop (cl.base n).length ++ [.label l])) k
      rw [← key_unfold hbase]
      exact hm
    · have hk : k = κ := Key.eq_of_matches (no_zero_rowKey hsh hrk) hm
      subst hk
      by_cases hn : n = 0
      · subst hn
        obtain ⟨rfl, rfl⟩ := walk_zero hcl hw
        rw [rF_nil hcl.base0] at hKm
        have hnz := hcl.noZero _ hg
        have hk0 : Segment.position 0 ∉ Φ0.keyOf l := by
          have hinst : Φ0.instance.path.drop (cl.base 0).length = Φ0.instance.path := by
            rw [hcl.base0]; rfl
          simp only [givenOf, hinst] at hnz
          simp only [Frame.keyOf, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
          exact hnz
        have hKe : K = Φ0.keyOf l := Key.eq_of_matches hk0 hKm
        subst hKe
        refine Or.inr ⟨_, hg, Or.inl ⟨⟨D, m, rv, hD, hmm, ?_, hsh, hrk, hrows⟩, trivial⟩⟩
        simp only [givenOf, ↓reduceIte]
        exact hK
      · exfalso
        obtain ⟨dd0, hR0⟩ := walk_root hcl hw hn
        rcases walk_corr E hcl hw with ⟨h0, -⟩ | ⟨dd, hc⟩
        · exact isRoot_ne_nil hR0 h0
        have hF := (reaches_hold hS hT he hr).2
        have hpre : P <+: (rF (swapK (cl.base n) P) Φ0).instance.path := by
          simp only [rF_instance, rI_path]
          rw [swap_one hbase]
          exact List.prefix_append _ _
        rw [key_unfold hbase] at hKm
        rw [req_below_root hS hF hc.root2 hpre hKm] at hK
        cases hK
    · have hk : k = κ := Key.eq_of_matches (no_zero_rowKey hsh hrk) hm
      subst hk
      have hc := walk_corr E hcl hw
      have hΦ : oF (Below (cl.base n) (cl.base n)) Φ0 := hcl.below n _ hp
      have hsup0 := (supplies_unfold E hc hΦ l).mp hsup
      refine Or.inr ⟨_, hg, Or.inr ⟨decide_eq_true hsup0, ?_⟩⟩
      exact (openWalk_iff hD hmm k).mpr ⟨rv, hsh, hrk, hrows⟩
  · rintro (⟨es', n, P, g, hw, hg, -, rfl, hm⟩ | ⟨g, hg, ⟨⟨D, m, rv, hD, hmm, hsup, hsh, hrk,
        hrows⟩, -⟩ | ⟨hop, hwalk⟩⟩)
    · obtain ⟨Φ0, l, fb, hpl, hmem, hb0, hl, -, -, hpath, -, -⟩ := (hcl.givens g).mp hg
      rw [hpl] at hmem
      have hsnd := closes_reaches.mp (sound E hcl hmem hw)
      simp only [unfoldP, rP] at hsnd
      have hbase : cl.base g.node <+: Φ0.instance.path := ⟨g.inst, hpath.symm⟩
      have hkey := key_unfold (P := P) (l := l) hbase
      have hinst : Φ0.instance.path.drop (cl.base g.node).length = g.inst := by
        rw [hpath]; simp
      rw [hinst] at hkey
      refine ⟨_, _, hsnd, (consults_split hS).mpr ⟨?_, Or.inl rfl⟩, ?_⟩
      · rw [rF_instance, rI_argument, hb0]; rfl
      · rw [hkey, ← hl]; exact hm
    · obtain ⟨Φ0, l, fb, hpl, hmem, hb0, hl, -, hdef, hpath, hsg, -⟩ := (hcl.givens g).mp hg
      rw [hpl] at hmem
      have hn : g.node = 0 := by
        by_contra hn
        rw [hsg] at hsup
        simp [hn] at hsup
      obtain ⟨es', P, hw, -⟩ := hcl.reach _ _ hmem
      have hreq : (c.widening A L).ctx.req (Φ0.keyOf l) = some rv := by
        rw [hsg, hn] at hsup
        simpa using hsup
      rw [hn] at hw hmem hpath
      obtain ⟨rfl, rfl⟩ := walk_zero hcl hw
      have hsnd := closes_reaches.mp (sound E hcl hmem (CWalk.nil 0))
      rw [unfold_nil hcl.base0] at hsnd
      rw [hcl.base0, List.nil_append] at hpath
      have hnz := hcl.noZero g hg
      have hk0 : Segment.position 0 ∉ Φ0.keyOf l := by
        simp only [Frame.keyOf, hpath, List.mem_append, List.mem_singleton, reduceCtorEq,
          or_false]
        exact hnz
      subst hl
      rw [hdef] at hD hsh
      exact ⟨_, k, hsnd, (consults_split hS).mpr ⟨hb0, Or.inr (Or.inl ⟨Φ0.keyOf g.label, rv, D, m,
        finP_matches_self hk0, hreq, hD, hmm, hsh, hrk, hrows⟩)⟩,
        finP_matches_self (no_zero_rowKey hsh hrk)⟩
    · obtain ⟨Φ0, l, fb, hpl, hmem, hb0, hl, -, hdef, hpath, -, hopen⟩ := (hcl.givens g).mp hg
      rw [hpl] at hmem
      obtain ⟨es', P, hw, -⟩ := hcl.reach _ _ hmem
      have hsnd := closes_reaches.mp (sound E hcl hmem hw)
      simp only [unfoldP, rP] at hsnd
      have hc := walk_corr E hcl hw
      have hΦ : oF (Below (cl.base g.node) (cl.base g.node)) Φ0 := hcl.below _ _ hmem
      have hsup := (supplies_unfold E hc hΦ l).mpr (hopen.mp hop)
      obtain ⟨D, m, dim, hD, hmm, -⟩ := hwalk.1
      subst hl
      rw [hdef] at hD hwalk
      obtain ⟨rv, hsh, hrk, hrows⟩ := (openWalk_iff hD hmm k).mp hwalk
      have hd : (rF (swapK (cl.base g.node) P) Φ0).instance.definition = Φ0.instance.definition :=
        by simp
      refine ⟨_, k, hsnd, (consults_split hS).mpr ⟨?_, Or.inr (Or.inr ⟨hsup, D, m, rv,
        by rw [hd]; exact hD, hmm, by rw [hd]; exact hsh, hrk, hrows⟩)⟩,
        finP_matches_self (no_zero_rowKey hsh hrk)⟩
      rw [rF_instance, rI_argument, hb0]; rfl

end Reach

/-! ## G13 for `known` -/

section Known

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry} {cl : AClosed}

theorem zeroToOne_append (a b : Key) : zeroToOne (a ++ b) = zeroToOne a ++ zeroToOne b :=
  List.map_append

theorem zeroToOne_no_zero (k : Key) : Segment.position 0 ∉ zeroToOne k := by
  simp only [zeroToOne, List.mem_map, not_exists, not_and]
  intro s _ h
  split at h
  · cases h
  · rename_i hs
    exact hs h

theorem zeroToOne_self {k : Key} (h : Segment.position 0 ∉ k) : zeroToOne k = k :=
  Key.eq_of_matches h (matches_zeroToOne k)

theorem finPZero_zeroToOne (k : Key) : finPZero (zeroToOne k) = finPZero k := by
  unfold finPZero zeroToOne
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  rcases s with l | n | j
  · rfl
  · rfl
  · by_cases hj : j = 0
    · subst hj; rfl
    · simp [finPZ, hj]

/-- A key of a member with a fallback below a row stays one below a row of the same site. -/
theorem keyOfFallback_shift {a a' y : Key} {d0 j : Nat} (ha : a.getLast? = some (.position j))
    (h0 : c.evidence.site a = some d0) (h0' : c.evidence.site a' = some d0)
    (h : c.evidence.KeyOfFallback c.prog (a ++ y)) :
    c.evidence.KeyOfFallback c.prog (a' ++ y) := by
  obtain ⟨p, l, d, D, m, ex, hk, hs, hD, hm, he⟩ := h
  rcases List.eq_nil_or_concat y with rfl | ⟨y0, t, rfl⟩
  · exact (last_ne_label ha (by simpa using hk)).elim
  rw [List.concat_eq_append, ← List.append_assoc] at hk
  obtain ⟨rfl, ht⟩ := List.append_inj' hk rfl
  simp only [List.cons.injEq, and_true] at ht
  subst ht
  exact ⟨a' ++ y0, l, d, D, m, ex, by simp, site_shift_ev ha hs h0 h0', hD, hm, he⟩

/-- **The own key of a `given` of a node, along every walk to the node, is of a member with a
fallback exactly when its key at the root of the node, with every position `0` made `1`, is**
(`knownSel`): the roots of a class have one site. -/
theorem own_fallback (E : Env (c.widening A L) A L) {π₀ : Place} {kind : ClosureKind}
    {time : Nat → Place → Nat} {etime : Nat × Key × Nat → Nat}
    (hcl : ClosedCore (c.widening A L) cl π₀ kind time etime) {g : AGiven} (hg : g ∈ cl.givens)
    {es' : List (Nat × Key × Nat)} {P k : Key} (hw : CWalk cl 0 es' g.node P)
    (hm : Key.Matches (P ++ (g.inst ++ [.label g.label])) k) :
    c.evidence.KeyOfFallback c.prog k ↔ knownSel c cl g = true := by
  unfold knownSel
  rw [decide_eq_true_iff]
  have hX0 : Segment.position 0 ∉ g.inst ++ [.label g.label] := by
    simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
    exact hcl.noZero g hg
  by_cases hn : g.node = 0
  · rw [hn] at hw
    obtain ⟨rfl, rfl⟩ := walk_zero hcl hw
    rw [hn, hcl.base0, List.nil_append, zeroToOne_self hX0]
    rw [List.nil_append] at hm
    rw [Key.eq_of_matches hX0 hm]
  obtain ⟨dd0, hR0⟩ := walk_root hcl hw hn
  rcases walk_corr E hcl hw with ⟨h0, -⟩ | ⟨dd, hc⟩
  · exact (isRoot_ne_nil hR0 h0).elim
  obtain ⟨a, b, rfl, ha, hb⟩ := matches_append hm
  have hZs : c.evidence.site (zeroToOne (cl.base g.node)) = some dd := isRoot_site E hc.root1
  have hPs : c.evidence.site (zeroToOne P) = some dd := isRoot_site E hc.root2
  obtain ⟨hz, ha0⟩ := finP_matches ha
  have has : c.evidence.site a = some dd := by
    rw [finP_site_eq c (x := a) (x' := zeroToOne P) (by rw [hz, finPZero_zeroToOne])
      (iff_of_false ha0 (zeroToOne_no_zero P))]
    exact hPs
  obtain ⟨j, haL⟩ := matches_last ha hc.root2.last
  have hZL : (zeroToOne (cl.base g.node)).getLast? = some (.position 1) := by
    obtain ⟨q, l, hq⟩ := hc.root1.shape
    rw [hq, zeroToOne_append]
    simp [zeroToOne]
  have hZ0 := finP_matches_self (zeroToOne_no_zero (cl.base g.node))
  rw [zeroToOne_append]
  constructor
  · intro h
    exact finP_fallback_move (matches_join hZ0 (matches_zeroToOne _)) (matches_join hZ0 hb)
      (keyOfFallback_shift haL has hZs h)
  · intro h
    exact keyOfFallback_shift hZL hZs has
      (finP_fallback_move (matches_join hZ0 hb) (matches_join hZ0 (matches_zeroToOne _)) h)

/-- **G13 for `known`** (proof plan 2.7, 2.8): the known graph that `known_graph` builds from the
closure `Reaches` of the place of an entry of an answer spells exactly the keys of `Known`. -/
theorem closed_known (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hcl : ClosedSem (c.widening A L) cl e.place .reaches) :
    ∀ k, Known c A L e.place k ↔ KnownSpells c L cl k := by
  have hR := closed_reach hS hT he hcl
  obtain ⟨time, etime, hcl⟩ := hcl
  have E := env_widening hS
  intro k
  unfold Known KnownSpells Ctx.HasValue
  rw [hR k]
  unfold ReachSpells
  rw [closedGraph_spells hcl.graph, closedGraph_spells hcl.graph]
  constructor
  · rintro ⟨hRS, hreq | hfb⟩
    · exact Or.inr (Or.inr ⟨hreq, hRS⟩)
    rcases hRS with ⟨es', n, P, g, hw, hg, -, rfl, hm⟩ |
        ⟨g, hg, ⟨hsup, -⟩ | ⟨hop, hgate, hwalk⟩⟩
    · exact Or.inl ⟨es', _, P, g, hw, hg, (own_fallback E hcl hg hw hm).mp hfb, rfl, hm⟩
    · exact Or.inr (Or.inl ⟨g, hg, Or.inl ⟨hsup, hfb⟩⟩)
    · exact Or.inr (Or.inl ⟨g, hg, Or.inr ⟨hop, hgate, (walkSpells_fallback k).mpr ⟨hwalk, hfb⟩⟩⟩)
  · rintro (⟨es', n, P, g, hw, hg, hsel, rfl, hm⟩ | ⟨g, hg, ⟨hsup, hfb⟩ | ⟨hop, hgate, hwalk⟩⟩ |
        ⟨hreq, hRS⟩)
    · exact ⟨Or.inl ⟨es', _, P, g, hw, hg, rfl, rfl, hm⟩,
        Or.inr ((own_fallback E hcl hg hw hm).mpr hsel)⟩
    · exact ⟨Or.inr ⟨g, hg, Or.inl ⟨hsup, trivial⟩⟩, Or.inr hfb⟩
    · obtain ⟨hw', hfb⟩ := (walkSpells_fallback k).mp hwalk
      exact ⟨Or.inr ⟨g, hg, Or.inr ⟨hop, hgate, hw'⟩⟩, Or.inr hfb⟩
    · exact ⟨hRS, Or.inl hreq⟩

end Known

end Closure

end Lemma.Ir
