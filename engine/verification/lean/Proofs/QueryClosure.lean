module
public import Proofs.QueryClosureGraph
public import Proofs.QueryDemandReached
public import Proofs.QueryRenameKeys

/-! What `close` of `machine.rs` establishes (`ClosedSem`), and graph correctness for `needed`: the key graph that `needed_graph` builds from the closure `Pending` of the
place of an entry of an answer spells exactly the keys of `Needed` (`closed_needed`).

`ClosedSem` is the state of the closure when the work list is empty, as the Rust builds it, over
canonical places:

- node 0 has the empty root and no entry, every other node a root `base n`; an edge
  `(m, path, n)` enters a region whose root, `base m ++ path`, is a root of the class of `base n`
  (`OneClass`); each node holds only places whose keys are below its root;
- closed: the entry is in node 0 when the closure follows it; a read that the closure follows of a
  place of a node is in the node, or enters a deeper region along an edge whose node has the read,
  renamed to the root of the node, as its entry, or is a global read of `openReads`; every global
  read followed is a place of a node, renamed along a walk to it;
- justified, in the order the Rust meets them (`time`, `etime`): each place of a node is the entry
  place of node 0, a read of an earlier place of its node, the entry of the node, or a global read of
  an earlier place, along every walk to its node; each edge into a node with an entry comes from an
  earlier place of the node it leaves, whose read, renamed, is that entry; each place is met after
  some walk to its node is made;
- the `given`s are exactly those of the places met that no argument binds.

A node stands for every root that a walk from node 0 to it spells (`Corr`: a root of the class of
its root): the places it holds, renamed to such a root (`unfoldP`), are exactly the places the
closure reaches (`sound`, `complete`), by the renaming of the world (`mayRead_iff`,
`mayBePresent_iff`, `openRead_swap`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Closure

open Ren Demand FramesSitedProof

/-! ## Renamings composed, equal on the keys of a place, and the identity -/

section Rename

variable {f g : Key → Key} {K : Key → Prop}

mutual

theorem rV_comp (f g : Key → Key) : ∀ v : Value, rV f (rV g v) = rV (fun k => f (g k)) v
  | .bool _ => rfl
  | .num _ => rfl
  | .amt _ _ => rfl
  | .radical _ _ => rfl
  | .text _ => rfl
  | .range a b => by simp only [rV]; rw [rV_comp f g a, rV_comp f g b]
  | .list ts => by simp only [rV]; rw [rTs_comp f g ts]
  | .inst i => by simp only [rV]; rw [rI_comp f g i]
  | .keyed rows => by simp only [rV]; rw [rRows_comp f g rows]

theorem rT_comp (f g : Key → Key) : ∀ t : Thunk, rT f (rT g t) = rT (fun k => f (g k)) t
  | .ready v => by simp only [rT]; rw [rV_comp f g v]
  | .pending _ Φ => by simp only [rT]; rw [rF_comp f g Φ]

theorem rI_comp (f g : Key → Key) : ∀ i : Instance, rI f (rI g i) = rI (fun k => f (g k)) i
  | .mk _ _ args => by simp only [rI]; rw [rArgs_comp f g args]

theorem rF_comp (f g : Key → Key) : ∀ Φ : Frame, rF f (rF g Φ) = rF (fun k => f (g k)) Φ
  | .mk i bs _ => by simp only [rF]; rw [rI_comp f g i, rBs_comp f g bs]

theorem rTs_comp (f g : Key → Key) : ∀ ts : List Thunk,
    rTs f (rTs g ts) = rTs (fun k => f (g k)) ts
  | [] => rfl
  | t :: ts => by simp only [rTs]; rw [rT_comp f g t, rTs_comp f g ts]

theorem rArgs_comp (f g : Key → Key) : ∀ xs : List (Nat × Thunk),
    rArgs f (rArgs g xs) = rArgs (fun k => f (g k)) xs
  | [] => rfl
  | x :: xs => by simp only [rArgs]; rw [rT_comp f g x.2, rArgs_comp f g xs]

theorem rBs_comp (f g : Key → Key) : ∀ bs : List ((Thunk × Nat) × Expr),
    rBs f (rBs g bs) = rBs (fun k => f (g k)) bs
  | [] => rfl
  | b :: bs => by simp only [rBs]; rw [rT_comp f g b.1.1, rBs_comp f g bs]

theorem rRows_comp (f g : Key → Key) : ∀ rows : List (Instance × List Value),
    rRows f (rRows g rows) = rRows (fun k => f (g k)) rows
  | [] => rfl
  | r :: rs => by simp only [rRows]; rw [rI_comp f g r.1, rVs_comp f g r.2, rRows_comp f g rs]

theorem rVs_comp (f g : Key → Key) : ∀ vs : List Value,
    rVs f (rVs g vs) = rVs (fun k => f (g k)) vs
  | [] => rfl
  | v :: vs => by simp only [rVs]; rw [rV_comp f g v, rVs_comp f g vs]

end

theorem rP_comp (f g : Key → Key) (π : Place) : rP f (rP g π) = rP (fun k => f (g k)) π := by
  cases π with
  | mk Φ e => simp only [rP]; rw [rF_comp]

mutual

theorem oV_congr (h : ∀ k, K k → f k = g k) : ∀ {v : Value}, oV K v → rV f v = rV g v
  | .bool _, _ => rfl
  | .num _, _ => rfl
  | .amt _ _, _ => rfl
  | .radical _ _, _ => rfl
  | .text _, _ => rfl
  | .range _ _, hv => by simp only [rV]; rw [oV_congr h hv.1, oV_congr h hv.2]
  | .list _, hv => by simp only [rV]; rw [oTs_congr h hv]
  | .inst _, hv => by simp only [rV]; rw [oI_congr h hv]
  | .keyed _, hv => by simp only [rV]; rw [oRows_congr h hv.1]

theorem oT_congr (h : ∀ k, K k → f k = g k) : ∀ {t : Thunk}, oT K t → rT f t = rT g t
  | .ready _, ht => by simp only [rT]; rw [oV_congr h ht]
  | .pending _ _, ht => by simp only [rT]; rw [oF_congr h ht]

theorem oI_congr (h : ∀ k, K k → f k = g k) : ∀ {i : Instance}, oI K i → rI f i = rI g i
  | .mk _ p _, hi => by simp only [rI]; rw [h p hi.1, oArgs_congr h hi.2]

theorem oF_congr (h : ∀ k, K k → f k = g k) : ∀ {Φ : Frame}, oF K Φ → rF f Φ = rF g Φ
  | .mk _ _ _, hΦ => by simp only [rF]; rw [oI_congr h hΦ.1, oBs_congr h hΦ.2]

theorem oTs_congr (h : ∀ k, K k → f k = g k) : ∀ {ts : List Thunk}, oTs K ts →
    rTs f ts = rTs g ts
  | [], _ => rfl
  | _ :: _, ht => by simp only [rTs]; rw [oT_congr h ht.1, oTs_congr h ht.2]

theorem oArgs_congr (h : ∀ k, K k → f k = g k) : ∀ {xs : List (Nat × Thunk)}, oArgs K xs →
    rArgs f xs = rArgs g xs
  | [], _ => rfl
  | _ :: _, hx => by simp only [rArgs]; rw [oT_congr h hx.1, oArgs_congr h hx.2]

theorem oBs_congr (h : ∀ k, K k → f k = g k) : ∀ {bs : List ((Thunk × Nat) × Expr)}, oBs K bs →
    rBs f bs = rBs g bs
  | [], _ => rfl
  | _ :: _, hb => by simp only [rBs]; rw [oT_congr h hb.1, oBs_congr h hb.2]

theorem oRows_congr (h : ∀ k, K k → f k = g k) : ∀ {rows : List (Instance × List Value)},
    oRows K rows → rRows f rows = rRows g rows
  | [], _ => rfl
  | _ :: _, hr => by
    simp only [rRows]; rw [oI_congr h hr.1.1, oVs_congr h hr.1.2, oRows_congr h hr.2]

theorem oVs_congr (h : ∀ k, K k → f k = g k) : ∀ {vs : List Value}, oVs K vs →
    rVs f vs = rVs g vs
  | [], _ => rfl
  | _ :: _, hv => by simp only [rVs]; rw [oV_congr h hv.1, oVs_congr h hv.2]

end

theorem oP_congr (h : ∀ k, K k → f k = g k) {π : Place} (hπ : oP K π) : rP f π = rP g π := by
  cases π with
  | mk Φ e => simp only [rP]; rw [oF_congr h hπ]

mutual

theorem rV_id : ∀ v : Value, rV (fun k => k) v = v
  | .bool _ => rfl
  | .num _ => rfl
  | .amt _ _ => rfl
  | .radical _ _ => rfl
  | .text _ => rfl
  | .range a b => by simp only [rV]; rw [rV_id a, rV_id b]
  | .list ts => by simp only [rV]; rw [rTs_id ts]
  | .inst i => by simp only [rV]; rw [rI_id i]
  | .keyed rows => by simp only [rV]; rw [rRows_id rows]

theorem rT_id : ∀ t : Thunk, rT (fun k => k) t = t
  | .ready v => by simp only [rT]; rw [rV_id v]
  | .pending _ Φ => by simp only [rT]; rw [rF_id Φ]

theorem rI_id : ∀ i : Instance, rI (fun k => k) i = i
  | .mk _ _ args => by simp only [rI]; rw [rArgs_id args]

theorem rF_id : ∀ Φ : Frame, rF (fun k => k) Φ = Φ
  | .mk i bs _ => by simp only [rF]; rw [rI_id i, rBs_id bs]

theorem rTs_id : ∀ ts : List Thunk, rTs (fun k => k) ts = ts
  | [] => rfl
  | t :: ts => by simp only [rTs]; rw [rT_id t, rTs_id ts]

theorem rArgs_id : ∀ xs : List (Nat × Thunk), rArgs (fun k => k) xs = xs
  | [] => rfl
  | x :: xs => by simp only [rArgs]; rw [rT_id x.2, rArgs_id xs]

theorem rBs_id : ∀ bs : List ((Thunk × Nat) × Expr), rBs (fun k => k) bs = bs
  | [] => rfl
  | b :: bs => by simp only [rBs]; rw [rT_id b.1.1, rBs_id bs]

theorem rRows_id : ∀ rows : List (Instance × List Value), rRows (fun k => k) rows = rows
  | [] => rfl
  | r :: rs => by simp only [rRows]; rw [rI_id r.1, rVs_id r.2, rRows_id rs]

theorem rVs_id : ∀ vs : List Value, rVs (fun k => k) vs = vs
  | [] => rfl
  | v :: vs => by simp only [rVs]; rw [rV_id v, rVs_id vs]

end

theorem rP_id (π : Place) : rP (fun k => k) π = π := by
  cases π with
  | mk Φ e => simp only [rP]; rw [rF_id]

end Rename

/-! ## The closures -/

/-- The closure follows a place: every place for `Reaches`, a place that may be `present` for
`Pending` (`follows` of `machine.rs`). -/
def Follows (w : World) : ClosureKind → Place → Prop
  | .reaches, _ => True
  | .pending, ρ => MayBePresent w ρ

/-- The places of a closure from `π₀`: the entry when it is followed, and every read followed of a
place of it. -/
inductive Closes (w : World) (kind : ClosureKind) (π₀ : Place) : Place → Prop where
  | here (h : Follows w kind π₀) : Closes w kind π₀ π₀
  | read {ρ ρ' : Place} (h : Closes w kind π₀ ρ) (hr : MayRead' w ρ ρ')
      (hf : Follows w kind ρ') : Closes w kind π₀ ρ'

theorem closes_pending {w : World} {π₀ ρ : Place} : Closes w .pending π₀ ρ ↔ Pending w π₀ ρ := by
  constructor
  · intro h
    induction h with
    | here h => exact .here h
    | read _ hr hf ih => exact .read ih hr hf
  · intro h
    induction h with
    | here h => exact .here h
    | read _ hr hp ih => exact .read ih hr hp

theorem closes_reaches {w : World} {π₀ ρ : Place} : Closes w .reaches π₀ ρ ↔ Reaches w π₀ ρ := by
  constructor
  · intro h
    induction h with
    | here => exact .here
    | read _ hr _ ih => exact .read ih hr
  · intro h
    induction h with
    | here => exact .here trivial
    | read _ hr ih => exact .read ih hr trivial

/-! ## What a node stands for -/

/-- A root that a node stands for: the empty root for a node with the empty root, or a root of the
class of the root of the node. -/
def Corr (w : World) (cl : AClosed) (n : Nat) (P : Key) : Prop :=
  (cl.base n = [] ∧ P = []) ∨ ∃ dd, OneClass w (cl.base n) P dd

/-- A place of a node, renamed to a root that the node stands for. -/
noncomputable def unfoldP (cl : AClosed) (n : Nat) (P : Key) (p : Place) : Place :=
  rP (swapK (cl.base n) P) p

/-- A read of a place of a node: in the node, or into a deeper region along an edge, the read
renamed to the root of the node of the edge being its entry. -/
def Routed (cl : AClosed) (n : Nat) (q : Place) : Prop :=
  q ∈ cl.places n ∨ ∃ path m c, (n, path, m) ∈ cl.edges ∧ cl.entry m = some c ∧
    c ∈ cl.places m ∧ oP (Below (cl.base n ++ path) (cl.base n ++ path)) q ∧
    c = rP (swapK (cl.base n ++ path) (cl.base m)) q

/-- Why a place of a node is met, in the order of meeting. -/
inductive Why (w : World) (cl : AClosed) (π₀ : Place) (kind : ClosureKind)
    (time : Nat → Place → Nat) (n : Nat) (p : Place) : Prop where
  | start (h0 : n = 0) (hp : p = π₀) (hf : Follows w kind π₀)
  | local {p' : Place} (hp' : p' ∈ cl.places n) (ht : time n p' < time n p)
      (hr : MayRead' w p' p) (hf : Follows w kind p)
  | entry (he : cl.entry n = some p)
  | global {k : Nat} {q : Place} (hq : q ∈ cl.places k) (ht : time k q < time n p)
      (hg : ∀ es P, CWalk cl 0 es n P →
        OpenRead w q (unfoldP cl n P p) ∧ Follows w kind (unfoldP cl n P p))

/-- Why an edge into a node with the entry `c` is made: an earlier place of the node it leaves reads
a place followed, below the root of the region, which renamed to the root of the node entered is
`c`. -/
def EdgeWhy (w : World) (cl : AClosed) (kind : ClosureKind) (time : Nat → Place → Nat)
    (etime : Nat × Key × Nat → Nat) (e : Nat × Key × Nat) (c : Place) : Prop :=
  ∃ p q, p ∈ cl.places e.1 ∧ time e.1 p < etime e ∧ MayRead' w p q ∧ Follows w kind q ∧
    oP (Below (cl.base e.1 ++ e.2.1) (cl.base e.1 ++ e.2.1)) q ∧
    c = rP (swapK (cl.base e.1 ++ e.2.1) (cl.base e.2.2)) q

/-- A `given` that no argument binds, of a place met, with the fields of `GivenAt`. -/
def GivenOf (w : World) (cl : AClosed) (g : AGiven) : Prop :=
  ∃ Φ l fb, g.place = ⟨Φ, .given l fb⟩ ∧ g.place ∈ cl.places g.node ∧
    Φ.instance.argument l = none ∧ g.label = l ∧ g.fallback = fb.isSome ∧
    g.definition = Φ.instance.definition ∧ Φ.instance.path = cl.base g.node ++ g.inst ∧
    g.supplied = (if g.node = 0 then w.ctx.req (Φ.keyOf l) else none) ∧
    (g.opens = true ↔ w.Supplies Φ l)

/-- The closure, with the order in which the Rust meets its places and makes its edges. -/
structure ClosedCore (w : World) (cl : AClosed) (π₀ : Place) (kind : ClosureKind)
    (time : Nat → Place → Nat) (etime : Nat × Key × Nat → Nat) : Prop where
  kindEq : cl.kind = kind
  graph : cl.GraphOK
  base0 : cl.base 0 = []
  entry0 : cl.entry 0 = none
  edgeRoot : ∀ e ∈ cl.edges, ∃ dd, IsRoot w (cl.base e.1 ++ e.2.1) dd ∧
    OneClass w (cl.base e.1 ++ e.2.1) (cl.base e.2.2) dd
  below : ∀ n, ∀ p ∈ cl.places n, oP (Below (cl.base n) (cl.base n)) p
  start : Follows w kind π₀ → π₀ ∈ cl.places 0
  routed : ∀ n, ∀ p ∈ cl.places n, ∀ q, MayRead' w p q → Follows w kind q →
    Routed cl n q ∨ OpenRead w p q
  globals : ∀ n, ∀ p ∈ cl.places n, ∀ ρ, OpenRead w p ρ → Follows w kind ρ →
    ∃ es m P c, CWalk cl 0 es m P ∧ c ∈ cl.places m ∧ ρ = unfoldP cl m P c
  why : ∀ n, ∀ p ∈ cl.places n, Why w cl π₀ kind time n p
  edgeWhy : ∀ e ∈ cl.edges, ∀ c, cl.entry e.2.2 = some c → EdgeWhy w cl kind time etime e c
  reach : ∀ n, ∀ p ∈ cl.places n, ∃ es P, CWalk cl 0 es n P ∧ ∀ x ∈ es, etime x ≤ time n p
  givens : ∀ g, g ∈ cl.givens ↔ GivenOf w cl g
  noZero : ∀ g ∈ cl.givens, Segment.position 0 ∉ g.inst

/-- **What `close` establishes**: the closure of the kind `kind` from the entry
`π₀` over canonical places, closed and justified in some order of meeting. -/
def ClosedSem (w : World) (cl : AClosed) (π₀ : Place) (kind : ClosureKind) : Prop :=
  ∃ time etime, ClosedCore w cl π₀ kind time etime

/-! ## Renaming a place of a node -/

section Unfold

variable {w : World} {A : Annotations} {L : Limits} {cl : AClosed} {n : Nat} {P : Key}

theorem swapK_nil (k : Key) : swapK [] [] k = k := by simp [swapK]

theorem unfold_nil (h : cl.base n = []) (p : Place) : unfoldP cl n [] p = p := by
  unfold unfoldP
  rw [h]
  have : swapK ([] : Key) [] = fun k => k := funext swapK_nil
  rw [this]
  exact rP_id p

theorem below_mono {B P : Key} {p : Place} (h : oP (Below B B) p) : oP (Below B P) p :=
  oF_mono (fun _ hk => hk.elim Or.inl Or.inl) h

theorem follows_iff (E : Env w A L) (hc : Corr w cl n P) {p : Place}
    (hp : oP (Below (cl.base n) (cl.base n)) p) (kind : ClosureKind) :
    Follows w kind p ↔ Follows w kind (unfoldP cl n P p) := by
  rcases hc with ⟨h0, rfl⟩ | ⟨dd, hc⟩
  · rw [unfold_nil h0]
  · cases kind with
    | reaches => exact Iff.rfl
    | pending => exact mayBePresent_iff (E.wlaws hc) (below_mono hp)

theorem mayRead_unfold (E : Env w A L) (hc : Corr w cl n P) {p : Place}
    (hp : oP (Below (cl.base n) (cl.base n)) p) (q : Place) :
    MayRead' w p q ↔ MayRead' w (unfoldP cl n P p) (unfoldP cl n P q) := by
  rcases hc with ⟨h0, rfl⟩ | ⟨dd, hc⟩
  · rw [unfold_nil h0, unfold_nil h0]
  · exact mayRead_iff E.hyp (E.wlaws hc) hc E.openKey (below_mono hp) q

theorem openRead_unfold (E : Env w A L) (hc : Corr w cl n P) {p q : Place}
    (hp : oP (Below (cl.base n) (cl.base n)) p) (h : OpenRead w p q) :
    OpenRead w (unfoldP cl n P p) (unfoldP cl n P q) := by
  rcases hc with ⟨h0, rfl⟩ | ⟨dd, hc⟩
  · rw [unfold_nil h0, unfold_nil h0]; exact h
  · exact openRead_swap E.hyp (E.wlaws hc) hc E.openKey h (below_mono hp)

/-- A global read is of a `given` that no argument binds and that a request of the world may yet
supply. -/
theorem openRead_given {Φ : Frame} {e : Expr} {ρ : Place} (h : OpenRead w ⟨Φ, e⟩ ρ) :
    ∃ l fb, e = .given l fb ∧ Φ.instance.argument l = none ∧ w.Supplies Φ l := by
  obtain ⟨Φ0, l, fb, D, m, rv, f, us, heq, hb, -, -, hs, -⟩ := h
  simp only [Place.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨l, fb, rfl, hb, hs⟩

/-- The global reads of a `given` are those of every `given` of the member of the same definition
that no argument binds and that a request of the world may yet supply. -/
theorem openRead_transfer {Φ Φ' : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    (h : OpenRead w ⟨Φ, .given l fb⟩ ρ) (hd : Φ'.instance.definition = Φ.instance.definition)
    (hb : Φ'.instance.argument l = none) (hs : w.Supplies Φ' l) :
    OpenRead w ⟨Φ', .given l fb⟩ ρ := by
  obtain ⟨Φ0, l0, fb0, D, m, rv, f, us, heq, -, hD, hm, -, hsh, hf, hu, hρ⟩ := h
  simp only [Place.mk.injEq, Expr.given.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  exact ⟨Φ', _, _, D, m, rv, f, us, rfl, hb, by rw [hd]; exact hD, hm, hs,
    by rw [hd]; exact hsh, hf, hu, hρ⟩

theorem openRead_unfold_iff (E : Env w A L) (hc : Corr w cl n P) {p : Place}
    (hp : oP (Below (cl.base n) (cl.base n)) p) (ρ : Place) :
    OpenRead w (unfoldP cl n P p) ρ ↔ OpenRead w p ρ := by
  rcases hc with ⟨h0, rfl⟩ | ⟨dd, hc⟩
  · rw [unfold_nil h0]
  have hW := E.wlaws hc
  have hK := below_mono (P := P) hp
  obtain ⟨Φ, e⟩ := p
  have hΦ : oF (Below (cl.base n) P) Φ := hK
  have hd : (rF (swapK (cl.base n) P) Φ).instance.definition = Φ.instance.definition := by simp
  constructor
  · intro h
    obtain ⟨l, fb, rfl, hb, hs⟩ := openRead_given (Φ := rF (swapK (cl.base n) P) Φ) h
    have hb' : Φ.instance.argument l = none := by
      rw [rF_instance, rI_argument, Option.map_eq_none_iff] at hb; exact hb
    have hs' : w.Supplies Φ l := by
      have := hW.sup _ l (oF_rF hW.laws.keep hΦ) hs
      rwa [rF_rF hW.laws.inv] at this
    exact openRead_transfer h hd.symm hb' hs'
  · intro h
    obtain ⟨l, fb, rfl, hb, hs⟩ := openRead_given h
    have hb' : (rF (swapK (cl.base n) P) Φ).instance.argument l = none := by
      rw [rF_instance, rI_argument, hb]; rfl
    exact openRead_transfer h hd hb' (hW.sup Φ l hΦ hs)

/-- A read of a place of a node renamed: the renamed read of a read of the place, or a global
read. -/
theorem read_back (E : Env w A L) (hc : Corr w cl n P) {p ρ' : Place} {kind : ClosureKind}
    (hp : oP (Below (cl.base n) (cl.base n)) p) (h : MayRead' w (unfoldP cl n P p) ρ')
    (hf : Follows w kind ρ') :
    (MayRead' w p (unfoldP cl n P ρ') ∧ unfoldP cl n P (unfoldP cl n P ρ') = ρ' ∧
      Follows w kind (unfoldP cl n P ρ')) ∨ OpenRead w (unfoldP cl n P p) ρ' := by
  rcases hc with ⟨h0, rfl⟩ | ⟨dd, hc⟩
  · rw [unfold_nil h0] at h ⊢
    rw [unfold_nil h0]
    exact Or.inl ⟨h, rfl, hf⟩
  have hW := E.wlaws hc
  have hK := below_mono (P := P) hp
  rcases mayRead_ren hW h (oP_rP hW.laws.keep hK) with ⟨hρ, h'⟩ | ⟨hop, -⟩
  · have hpp : rP (swapK (cl.base n) P) (rP (swapK (cl.base n) P) p) = p := rP_rP hW.laws.inv p
    refine Or.inl ⟨by unfold unfoldP; rw [← hpp]; exact h', rP_rP hW.laws.inv ρ', ?_⟩
    cases kind with
    | reaches => trivial
    | pending => exact mayBePresent_ren hW hρ hf
  · exact Or.inr hop

/-- A read below the root of a region entered from a node, renamed to a root the node stands for,
is the read renamed to the root of the region's node and then to the root the edge spells. -/
theorem unfold_deeper {B B' P path : Key} {q : Place}
    (hq : oP (Below (B ++ path) (B ++ path)) q) :
    rP (swapK B P) q = rP (swapK B' (P ++ path)) (rP (swapK (B ++ path) B') q) := by
  rw [rP_comp]
  refine oP_congr (fun k hk => ?_) hq
  obtain ⟨x, rfl⟩ : (B ++ path) <+: k := hk.elim id id
  rw [swap_below, swap_below, List.append_assoc, swap_below, List.append_assoc]

end Unfold

/-! ## Walks -/

section Walks

variable {w : World} {A : Annotations} {L : Limits} {cl : AClosed} {π₀ : Place}
  {kind : ClosureKind} {time : Nat → Place → Nat} {etime : Nat × Key × Nat → Nat}

theorem isRoot_ne_nil {R : Key} {dd : Nat} (h : IsRoot w R dd) : R ≠ [] := by
  obtain ⟨q, l, rfl⟩ := h.shape
  simp

/-- No edge enters node 0, so the only walk to it is empty. -/
theorem walk_zero (hcl : ClosedCore w cl π₀ kind time etime) {es : List (Nat × Key × Nat)}
    {P : Key} (h : CWalk cl 0 es 0 P) : es = [] ∧ P = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc _ he =>
    obtain ⟨dd, -, hO⟩ := hcl.edgeRoot _ he
    have := isRoot_ne_nil hO.root2
    simp only [hcl.base0] at this
    exact absurd rfl this

/-- A node other than 0 that a walk reaches has a root. -/
theorem walk_root (hcl : ClosedCore w cl π₀ kind time etime) {es : List (Nat × Key × Nat)}
    {n : Nat} {P : Key} (h : CWalk cl 0 es n P) (hn : n ≠ 0) : ∃ dd, IsRoot w (cl.base n) dd := by
  cases h with
  | nil => exact absurd rfl hn
  | snoc _ he =>
    obtain ⟨dd, -, hO⟩ := hcl.edgeRoot _ he
    exact ⟨dd, hO.root2⟩

/-- **A walk to a node spells a root that the node stands for.** -/
theorem walk_corr (E : Env w A L) (hcl : ClosedCore w cl π₀ kind time etime)
    {es : List (Nat × Key × Nat)} {n : Nat} {P : Key} (h : CWalk cl 0 es n P) : Corr w cl n P := by
  induction h with
  | nil => exact Or.inl ⟨hcl.base0, rfl⟩
  | @snoc m n es P path _ he ih =>
    obtain ⟨dd, hR, hO⟩ := hcl.edgeRoot _ he
    simp only at hR hO
    refine Or.inr ⟨dd, ?_⟩
    rcases ih with ⟨h0, rfl⟩ | ⟨dd0, hc0⟩
    · rw [h0, List.nil_append] at hO
      rw [List.nil_append]
      exact hO.symm
    · have hs : OneClass w (cl.base m ++ path) (P ++ path) dd :=
        ⟨hR, isRoot_shift E hc0 hR,
          by rw [rows_append hc0.root1.last, rows_append hc0.root2.last, hc0.rows],
          ⟨fun h => reached_swap E hc0 h, fun h => reached_swap E hc0.symm h⟩⟩
      exact oneClass_trans E hO.symm hs

end Walks

/-! ## Soundness: every place of a node, renamed along a walk to it, is a place of the closure -/

/-- The latest edge of a walk. -/
def tmax (etime : Nat × Key × Nat → Nat) (es : List (Nat × Key × Nat)) : Nat :=
  es.foldr (fun x t => max (etime x) t) 0

theorem le_tmax {etime : Nat × Key × Nat → Nat} {es : List (Nat × Key × Nat)}
    {x : Nat × Key × Nat} (h : x ∈ es) : etime x ≤ tmax etime es := by
  induction es with
  | nil => simp at h
  | cons y es ih =>
    simp only [tmax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem tmax_le {etime : Nat × Key × Nat → Nat} {es : List (Nat × Key × Nat)} {t : Nat}
    (h : ∀ x ∈ es, etime x ≤ t) : tmax etime es ≤ t := by
  induction es with
  | nil => simp [tmax]
  | cons y es ih =>
    simp only [tmax, List.foldr_cons] at ih ⊢
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

section Sound

variable {w : World} {A : Annotations} {L : Limits} {cl : AClosed} {π₀ : Place}
  {kind : ClosureKind} {time : Nat → Place → Nat} {etime : Nat × Key × Nat → Nat}

theorem sound_aux (E : Env w A L) (hcl : ClosedCore w cl π₀ kind time etime) :
    ∀ a b c n p es P, max (time n p) (tmax etime es) ≤ a → es.length ≤ b → time n p ≤ c →
      p ∈ cl.places n → CWalk cl 0 es n P → Closes w kind π₀ (unfoldP cl n P p) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro n p es P ha hb hc hp hw
  have hcorr := walk_corr E hcl hw
  have hbp := hcl.below n p hp
  cases hcl.why n p hp with
  | start h0 hp0 hf =>
    subst h0 hp0
    obtain ⟨rfl, rfl⟩ := walk_zero hcl hw
    rw [unfold_nil hcl.base0]
    exact .here hf
  | @«local» p' hp' ht hr hf =>
    have ih := ihc (time n p') (by omega) n p' es P
      (le_trans (max_le_max ht.le (le_refl _)) ha) hb (le_refl _) hp' hw
    exact .read ih ((mayRead_unfold E hcorr (hcl.below n p' hp') p).mp hr)
      ((follows_iff E hcorr hbp kind).mp hf)
  | entry he =>
    cases hw with
    | nil => rw [hcl.entry0] at he; cases he
    | @snoc m _ es' P' path hw' hedge =>
      obtain ⟨p', q, hp', ht, hr, hfq, hq, rfl⟩ := hcl.edgeWhy _ hedge _ he
      simp only at hp' ht hq
      have hel : etime (m, path, n) ≤ tmax etime (es' ++ [(m, path, n)]) :=
        le_tmax (by simp)
      have hsub : tmax etime es' ≤ tmax etime (es' ++ [(m, path, n)]) :=
        tmax_le fun x hx => le_tmax (List.mem_append_left _ hx)
      have ha' : max (time m p') (tmax etime es') ≤ a := by
        have := le_max_right (time n (rP (swapK (cl.base m ++ path) (cl.base n)) q))
          (tmax etime (es' ++ [(m, path, n)]))
        omega
      have hlen : es'.length < b := by simp at hb; omega
      have ih := ihb es'.length hlen (time m p') m p' es' P' ha' (le_refl _) (le_refl _) hp' hw'
      have hcm := walk_corr E hcl hw'
      have hbm := hcl.below m p' hp'
      have hqm : oP (Below (cl.base m) (cl.base m)) q :=
        oF_mono (fun k hk => by
          obtain ⟨x, rfl⟩ : (cl.base m ++ path) <+: k := hk.elim id id
          exact Or.inl (List.prefix_append_of_prefix (List.prefix_append _ _))) hq
      have hread := (mayRead_unfold E hcm hbm q).mp hr
      have hfol := (follows_iff E hcm hqm kind).mp hfq
      have hcl' := Closes.read ih hread hfol
      unfold unfoldP at hcl' ⊢
      rw [unfold_deeper (B' := cl.base n) hq] at hcl'
      exact hcl'
  | global hq ht hg =>
    rename_i k q
    obtain ⟨esk, Pk, hwk, hle⟩ := hcl.reach k q hq
    have hk := tmax_le hle
    have ih := iha (time k q) (by omega) esk.length (time k q) k q esk Pk
      (max_le (le_refl _) hk) (le_refl _) (le_refl _) hq hwk
    obtain ⟨hop, hf⟩ := hg es P hw
    have hck := walk_corr E hcl hwk
    have hop' := (openRead_unfold_iff E hck (hcl.below k q hq) _).mpr hop
    exact .read ih (openRead_mayRead hop') hf

/-- **Soundness**: a place of a node, renamed along a walk to its node, is a place of the
closure. -/
theorem sound (E : Env w A L) (hcl : ClosedCore w cl π₀ kind time etime) {n : Nat} {p : Place}
    {es : List (Nat × Key × Nat)} {P : Key} (hp : p ∈ cl.places n) (hw : CWalk cl 0 es n P) :
    Closes w kind π₀ (unfoldP cl n P p) :=
  sound_aux E hcl _ _ _ n p es P (le_refl _) (le_refl _) (le_refl _) hp hw

/-! ## Completeness: every place of the closure is a place of a node renamed along a walk -/

/-- **Completeness**: every place of the closure is a place of a node, renamed along a walk to its
node. -/
theorem complete (E : Env w A L) (hcl : ClosedCore w cl π₀ kind time etime) {ρ : Place}
    (h : Closes w kind π₀ ρ) :
    ∃ es n P p, CWalk cl 0 es n P ∧ p ∈ cl.places n ∧ ρ = unfoldP cl n P p := by
  induction h with
  | here hf => exact ⟨[], 0, [], π₀, CWalk.nil 0, hcl.start hf, (unfold_nil hcl.base0 π₀).symm⟩
  | @read ρ ρ' _ hr hf ih =>
    obtain ⟨es, n, P, p, hw, hp, rfl⟩ := ih
    have hc := walk_corr E hcl hw
    have hb := hcl.below n p hp
    have hglob : OpenRead w p ρ' → ∃ es n P p, CWalk cl 0 es n P ∧ p ∈ cl.places n ∧
        ρ' = unfoldP cl n P p := fun hop => by
      obtain ⟨es, m, P, c, hw, hc, rfl⟩ := hcl.globals n p hp ρ' hop hf
      exact ⟨es, m, P, c, hw, hc, rfl⟩
    rcases read_back E hc hb hr hf with ⟨hr', hinv, hf'⟩ | hop
    · rcases hcl.routed n p hp _ hr' hf' with
        (hin | ⟨path, m, c, he, -, hcm, hq, rfl⟩) | hop'
      · exact ⟨es, n, P, _, hw, hin, hinv.symm⟩
      · exact ⟨es ++ [(n, path, m)], m, P ++ path, _, CWalk.snoc hw he, hcm,
          hinv.symm.trans (unfold_deeper (B' := cl.base m) (P := P) hq)⟩
      · have h2 := openRead_unfold E hc hb hop'
        rw [hinv] at h2
        exact hglob ((openRead_unfold_iff E hc hb _).mp h2)
    · exact hglob ((openRead_unfold_iff E hc hb _).mp hop)

end Sound

/-! ## Graph correctness for `needed` -/

section Needed

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry} {cl : AClosed}

/-- The places that `Pending` reaches from the place of an entry of an answer are good and satisfy
the check of the reached roots. -/
theorem pending_hold (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {ρ : Place} (h : Pending (c.widening A L) e.place ρ) :
    GoodP (c.widening A L) A ρ ∧ HoldF (Demand.Reach (c.widening A L)) ρ.frame := by
  have hR := (env_widening hS).ranked
  induction h with
  | here => exact ⟨QueryDepthW.Rank.answer_good_widening hS _ hT e he, entry_reach hS hT he⟩
  | read _ hr _ ih =>
    exact ⟨(hR.read ih.1 hr).1, hold_mayRead (worldCheck_reach hS) hR hr ih.1 ih.2⟩

/-- A key below a root on the path of the instance of a frame that satisfies the check of the
reached roots is not supplied. -/
theorem req_below_root (hS : Setup c A L) {Φ : Frame}
    (hF : HoldF (Demand.Reach (c.widening A L)) Φ) {R : Key} {dd : Nat}
    (hR : IsRoot (c.widening A L) R dd) (hpre : R <+: Φ.instance.path) {rest k : Key}
    (hm : Key.Matches (R ++ rest) k) : c.req k = none := by
  obtain ⟨hn, ht⟩ := rootAt_of_prefix hR hpre
  obtain ⟨dd', hR', hre⟩ := hF.instance'.holds.2.2 _ hn
  rw [ht] at hR' hre
  obtain ⟨a, b, rfl, ha, -⟩ := matches_append hm
  exact free_of_reached hS hR' hre a b ha

/-- **Graph correctness for `needed`**: the graph that `needed_graph` builds from the closure
`Pending` of the place of an entry of an answer spells exactly the keys of `Needed`. -/
theorem closed_needed (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hcl : ClosedSem (c.widening A L) cl e.place .pending) :
    ∀ k, Needed c A L e.place k ↔ (closedGraph cl neededSel).Spells k := by
  obtain ⟨time, etime, hcl⟩ := hcl
  have E := env_widening hS
  intro k
  rw [closedGraph_spells hcl.graph]
  constructor
  · rintro ⟨Φ, l, hpend, hb, hm, hr⟩
    obtain ⟨es', n, P, ⟨Φ0, e0⟩, hw, hp, heq⟩ := complete E hcl (closes_pending.mpr hpend)
    simp only [unfoldP, rP, Place.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hb0 : Φ0.instance.argument l = none := by
      rw [rF_instance, rI_argument, Option.map_eq_none_iff] at hb; exact hb
    have hbase : cl.base n <+: Φ0.instance.path :=
      (oI_path _ (oF_instance _ (hcl.below n _ hp))).elim id id
    have hpath : cl.base n ++ Φ0.instance.path.drop (cl.base n).length = Φ0.instance.path :=
      List.prefix_iff_eq_append.mp hbase
    let g : AGiven := ⟨n, ⟨Φ0, .given l none⟩, Φ0.instance.path.drop (cl.base n).length,
      Φ0.instance.definition, l, false, if n = 0 then c.req (Φ0.keyOf l) else none,
      decide ((c.widening A L).Supplies Φ0 l)⟩
    have hg : g ∈ cl.givens :=
      (hcl.givens g).mpr ⟨Φ0, l, none, rfl, hp, hb0, rfl, rfl, rfl, hpath.symm, rfl,
        decide_eq_true_iff⟩
    have hkey : (rF (swapK (cl.base n) P) Φ0).keyOf l = P ++ (g.inst ++ [.label l]) := by
      simp only [Frame.keyOf, rF_instance, rI_path]
      rw [swap_one hbase, List.append_assoc]
    refine ⟨es', n, P, g, hw, hg, ?_, rfl, by rw [← hkey]; exact hm⟩
    simp only [neededSel, g, Bool.not_false, Bool.true_and, Option.isNone_iff_eq_none]
    split_ifs with hn
    · subst hn
      obtain ⟨rfl, rfl⟩ := walk_zero hcl hw
      have h0 : cl.base 0 = [] := hcl.base0
      have hnz := hcl.noZero g hg
      have hinst : g.inst = Φ0.instance.path := by
        show Φ0.instance.path.drop (cl.base 0).length = _
        rw [h0]; rfl
      rw [hinst] at hnz
      have hrf : rF (swapK ([] : Key) []) Φ0 = Φ0 := by
        have : swapK ([] : Key) [] = fun k => k := funext swapK_nil
        rw [this]; exact rF_id Φ0
      rw [h0, hrf] at hm
      have hk0 : Segment.position 0 ∉ Φ0.keyOf l := by
        simp only [Frame.keyOf, List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
        exact hnz
      rw [← Key.eq_of_matches hk0 hm]
      exact hr
    · rfl
  · rintro ⟨es', n, P, g, hw, hg, hsel, rfl, hm⟩
    obtain ⟨Φ0, l, fb, hpl, hmem, hb0, hl, hfb, -, hpath, hsup, -⟩ := (hcl.givens g).mp hg
    simp only [neededSel, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hsel
    obtain ⟨hf, hs⟩ := hsel
    have hfb0 : fb = none := by
      rw [hf] at hfb
      cases fb with
      | none => rfl
      | some _ => cases hfb
    subst hfb0 hl
    rw [hpl] at hmem
    have hsnd := closes_pending.mp (sound E hcl hmem hw)
    simp only [unfoldP, rP] at hsnd
    have hkey : (rF (swapK (cl.base g.node) P) Φ0).keyOf g.label =
        P ++ (g.inst ++ [.label g.label]) := by
      simp only [Frame.keyOf, rF_instance, rI_path]
      rw [hpath, swap_below, List.append_assoc]
    refine ⟨rF (swapK (cl.base g.node) P) Φ0, g.label, hsnd, ?_, by rw [hkey]; exact hm, ?_⟩
    · rw [rF_instance, rI_argument, hb0]; rfl
    · by_cases hn : g.node = 0
      · rw [hn] at hw hpath
        obtain ⟨rfl, rfl⟩ := walk_zero hcl hw
        rw [hn] at hsup
        simp only [↓reduceIte] at hsup
        rw [hs] at hsup
        have hnz := hcl.noZero g hg
        rw [hcl.base0, List.nil_append] at hpath
        have hk0 : Segment.position 0 ∉ Φ0.keyOf g.label := by
          simp only [Frame.keyOf, hpath, List.mem_append, List.mem_singleton, reduceCtorEq,
            or_false]
          exact hnz
        rw [List.nil_append] at hm
        have hk : k = Φ0.keyOf g.label := by
          apply Key.eq_of_matches hk0
          simpa [Frame.keyOf, hpath] using hm
        rw [hk]
        exact hsup.symm
      · obtain ⟨dd0, hR0⟩ := walk_root hcl hw hn
        rcases walk_corr E hcl hw with ⟨h0, -⟩ | ⟨dd, hc⟩
        · exact absurd h0 (isRoot_ne_nil hR0)
        have hF := (pending_hold hS hT he hsnd).2
        have hpre : P <+: (rF (swapK (cl.base g.node) P) Φ0).instance.path := by
          simp only [rF_instance, rI_path]
          rw [hpath, swap_below]
          exact List.prefix_append _ _
        exact req_below_root hS hF hc.root2 hpre hm

end Needed

end Closure

end Lemma.Ir
