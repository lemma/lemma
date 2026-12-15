module
public import Proofs.Query.RustGraphKnownSplit

/-! Part C6b of goal 5: the keys that the runs of the site walk (`graph::site_walk`) spell. The walk
gives a node to each (definition, rows) it meets (`Mk`) and to each label of a list of rows of such
a node (`Nk`, the node after the label); from the node of `(d, r)` it gives, for every edge of `d`
into a definition that leads to the units (`Ed`): an application to the node of `(f, r)`; a label to
the end node `en` when the ends take the label (`sel`); and while `r < Lr`, the label to its node
after it and any position of at least 1 from there to the node of `(f, r + 1)` (`WRun`). When the
runs given are exactly these, every node met has its successors, and the nodes are apart, the keys
spelled from the node of `(d, r)` are the paths of edges from `(d, r)` (`WPath`) followed by a label
that the ends take (`walk_from`). -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Link

section Walk

variable (Ed : Nat → eval.heap.Seg → Nat → Prop) (Lr : Nat) (sel : Nat → Nat → Prop)
  (Mk : Nat → Nat → Nat → Prop) (Nk : Nat → Nat → Nat → Prop) (en : Nat → Prop)

/-- The runs of the walk. -/
inductive WRun : BRun → Prop where
  | app {d r x f y : Nat} {n : Usize} (hx : Mk d r x) (he : Ed d (.Application n) f) (hy : Mk f r y) :
      WRun (x, [.application n.val], y)
  | fin {d r x f e : Nat} {l : Usize} (hx : Mk d r x) (he : Ed d (.Label l) f) (hs : sel d l.val)
      (he' : en e) : WRun (x, [.label l.val], e)
  | lab {d r x f a : Nat} {l : Usize} (hx : Mk d r x) (he : Ed d (.Label l) f) (hr : r < Lr)
      (ha : Nk x l.val a) : WRun (x, [.label l.val], a)
  | pos {d r x f a y : Nat} {l : Usize} (hx : Mk d r x) (he : Ed d (.Label l) f) (hr : r < Lr)
      (ha : Nk x l.val a) (hy : Mk f (r + 1) y) : WRun (a, [.anyPosition], y)

/-- A path of edges from `(d, r)` to `(d', r')`: an application keeps the rows, a label and a
position of at least 1 add a row while fewer than `Lr` are passed. -/
inductive WPath : Nat → Nat → Key → Nat → Nat → Prop where
  | nil (d r : Nat) : WPath d r [] d r
  | app {d r f d' r' : Nat} {n : Usize} {q : Key} (he : Ed d (.Application n) f)
      (h : WPath f r q d' r') : WPath d r (.application n.val :: q) d' r'
  | row {d r f d' r' j : Nat} {l : Usize} {q : Key} (he : Ed d (.Label l) f) (hr : r < Lr)
      (hj : 1 ≤ j) (h : WPath f (r + 1) q d' r') :
      WPath d r (.label l.val :: .position j :: q) d' r'

/-- The keys spelled from `(d, r)`: a path, then a label that the ends take. -/
def WSem (d r : Nat) (k : Key) : Prop :=
  ∃ q d' r' f, ∃ l : Usize, WPath Ed Lr d r q d' r' ∧ Ed d' (.Label l) f ∧ sel d' l.val ∧
    k = q ++ [.label l.val]

/-- The nodes of the walk are apart: one key per node of `(d, r)` and one node per key, one per
node after a label and one such node per node and label, never a node of `(d, r)` nor an end; the
end node is one, and no node of the walk. -/
structure WApart (Es : List Nat) : Prop where
  mk_fun : ∀ d r x x', Mk d r x → Mk d r x' → x = x'
  mk_inj : ∀ d r d' r' x, Mk d r x → Mk d' r' x → d = d' ∧ r = r'
  nk_fun : ∀ x l a a', Nk x l a → Nk x l a' → a = a'
  nk_inj : ∀ x l x' l' a, Nk x l a → Nk x' l' a → x = x' ∧ l = l'
  nk_mk : ∀ x l a d r, Nk x l a → ¬ Mk d r a
  en_mk : ∀ e d r, en e → ¬ Mk d r e
  en_nk : ∀ e x l, en e → ¬ Nk x l e
  en_end : ∀ e, en e → e ∈ Es
  mk_end : ∀ d r x, Mk d r x → x ∉ Es
  nk_end : ∀ x l a, Nk x l a → a ∉ Es

/-- Every node met has its successors: the nodes of the applications and of the rows, the nodes
after the labels, and the end node when the ends take a label. -/
structure WClosed : Prop where
  app : ∀ d r x n f, Mk d r x → Ed d (.Application n) f → ∃ y, Mk f r y
  row : ∀ d r x (l : Usize) f, Mk d r x → Ed d (.Label l) f → r < Lr →
    (∃ a, Nk x l.val a) ∧ ∃ y, Mk f (r + 1) y
  fin : ∀ d r x (l : Usize) f, Mk d r x → Ed d (.Label l) f → sel d l.val → ∃ e, en e

end Walk

section Sem

variable {Ed : Nat → eval.heap.Seg → Nat → Prop} {Lr : Nat} {sel : Nat → Nat → Prop}
  {Mk : Nat → Nat → Nat → Prop} {Nk : Nat → Nat → Nat → Prop} {en : Nat → Prop}

/-- A path then an application. -/
theorem wpath_app_snoc {d r d' r' f : Nat} {q : Key} {n : Usize} (h : WPath Ed Lr d r q d' r')
    (he : Ed d' (.Application n) f) : WPath Ed Lr d r (q ++ [.application n.val]) f r' := by
  induction h with
  | nil d r => exact .app he (.nil _ _)
  | app he' _ ih => exact .app he' (ih he)
  | row he' hr hj _ ih => exact .row he' hr hj (ih he)

/-- A path then a row. -/
theorem wpath_row_snoc {d r d' r' f j : Nat} {q : Key} {l : Usize} (h : WPath Ed Lr d r q d' r')
    (he : Ed d' (.Label l) f) (hr : r' < Lr) (hj : 1 ≤ j) :
    WPath Ed Lr d r (q ++ [.label l.val, .position j]) f (r' + 1) := by
  induction h with
  | nil d r => exact .row he hr hj (.nil _ _)
  | app he' _ ih => exact .app he' (ih he hr)
  | row he' hr' hj' _ ih => exact .row he' hr' hj' (ih he hr)

/-- From a node of no run and no end nothing is spelled; from the end node only the empty key. -/
theorem from_sink {B : Built} {n : Nat} (hno : ∀ r ∈ B.runs, r.1 ≠ n) {k : Key} (h : B.From n k) :
    k = [] ∧ n ∈ B.ends := by
  cases h with
  | stop he => exact ⟨rfl, he⟩
  | run hr _ _ => exact absurd rfl (hno _ hr)

/-- No run of the walk begins at the end node. -/
theorem wrun_src_end (hA : WApart Mk Nk en Es) {e : Nat} (he : en e) {r : BRun}
    (h : WRun Ed Lr sel Mk Nk en r) : r.1 ≠ e := by
  cases h with
  | app hx => intro h; dsimp only at h; subst h; exact hA.en_mk _ _ _ he hx
  | fin hx => intro h; dsimp only at h; subst h; exact hA.en_mk _ _ _ he hx
  | lab hx => intro h; dsimp only at h; subst h; exact hA.en_mk _ _ _ he hx
  | pos _ _ _ ha => intro h; dsimp only at h; subst h; exact hA.en_nk _ _ _ he ha

/-- **The keys spelled from a node of the walk.** With the runs given exactly the runs of the walk,
the nodes apart and every node met with its successors, from the node of `(d, r)` exactly the keys
of `WSem` are spelled. -/
theorem walk_from {B : Built} (hR : ∀ r, r ∈ B.runs ↔ WRun Ed Lr sel Mk Nk en r)
    (hA : WApart Mk Nk en B.ends) (hC : WClosed Ed Lr sel Mk Nk en) {d r x : Nat}
    (hx : Mk d r x) (k : Key) : B.From x k ↔ WSem Ed Lr sel d r k := by
  constructor
  · intro h
    suffices H : ∀ n k, B.From n k → (∀ d r, Mk d r n → WSem Ed Lr sel d r k) ∧
        (∀ x l d r, Nk x l n → Mk d r x → ∃ j f k', k = .position j :: k' ∧ 1 ≤ j ∧
          ∃ lu : Usize, lu.val = l ∧ Ed d (.Label lu) f ∧ r < Lr ∧ WSem Ed Lr sel f (r + 1) k') from
      (H x k h).1 d r hx
    intro n k h
    induction h with
    | stop he =>
      exact ⟨fun d r hm => absurd he (hA.mk_end _ _ _ hm),
        fun x l d r hn _ => absurd he (hA.nk_end _ _ _ hn)⟩
    | @run n m ps a k hr ha hk ih =>
      have hw := (hR _).mp hr
      constructor
      · intro d0 r0 hm0
        cases hw with
        | @app d1 r1 x1 f y nn hx1 he hy =>
          obtain ⟨rfl, rfl⟩ := hA.mk_inj _ _ _ _ _ hx1 hm0
          cases ha with
          | cons hs hn =>
            cases hn
            simp only [SegPat.Spells] at hs
            subst hs
            obtain ⟨q, d', r', f', l, hp, he', hsel, rfl⟩ := ih.1 _ _ hy
            exact ⟨_, d', r', f', l, .app he hp, he', hsel, rfl⟩
        | @fin d1 r1 x1 f e l hx1 he hs he' =>
          obtain ⟨rfl, rfl⟩ := hA.mk_inj _ _ _ _ _ hx1 hm0
          have hno : ∀ r ∈ B.runs, r.1 ≠ m := fun r hr =>
            wrun_src_end hA he' ((hR r).mp hr)
          obtain ⟨hk0, -⟩ := from_sink hno hk
          subst hk0
          cases ha with
          | cons hs' hn =>
            cases hn
            simp only [SegPat.Spells] at hs'
            subst hs'
            exact ⟨[], d1, r1, f, l, .nil _ _, he, hs, rfl⟩
        | @lab d1 r1 x1 f a1 l hx1 he hr1 hna =>
          obtain ⟨rfl, rfl⟩ := hA.mk_inj _ _ _ _ _ hx1 hm0
          obtain ⟨j, f', k', rfl, hj, lu, hlu, he', hr', hsem⟩ := ih.2 _ _ _ _ hna hx1
          obtain ⟨q, d', r', f'', l', hp, he'', hsel, rfl⟩ := hsem
          cases ha with
          | cons hs hn =>
            cases hn
            simp only [SegPat.Spells] at hs
            subst hs
            have hlu' : lu = l := UScalar.eq_of_val_eq hlu
            subst hlu'
            exact ⟨.label lu.val :: .position j :: q, d', r', f'', l', .row he' hr' hj hp, he'',
              hsel, by simp⟩
        | pos _ _ _ hna =>
          exact absurd hm0 (hA.nk_mk _ _ _ _ _ hna)
      · intro x0 l0 d0 r0 hn0 hm0
        cases hw with
        | app hx1 => exact absurd hx1 (hA.nk_mk _ _ _ _ _ hn0)
        | fin hx1 => exact absurd hx1 (hA.nk_mk _ _ _ _ _ hn0)
        | lab hx1 => exact absurd hx1 (hA.nk_mk _ _ _ _ _ hn0)
        | @pos d1 r1 x1 f a1 y l hx1 he hr1 hna hy =>
          obtain ⟨rfl, rfl⟩ := hA.nk_inj _ _ _ _ _ hn0 hna
          obtain ⟨rfl, rfl⟩ := hA.mk_inj _ _ _ _ _ hm0 hx1
          cases ha with
          | cons hs hn =>
            cases hn
            obtain ⟨j, rfl, hj⟩ := hs
            exact ⟨j, f, k, rfl, hj, l, rfl, he, hr1, ih.1 _ _ hy⟩
  · rintro ⟨q, d', r', f, l, hp, he, hs, rfl⟩
    induction hp generalizing x with
    | nil d r =>
      obtain ⟨e, hen⟩ := hC.fin _ _ _ _ _ hx he hs
      have hr := (hR _).mpr (WRun.fin hx he hs hen)
      have := Built.From.run (a := [.label l.val]) hr (.cons rfl .nil) (.stop (hA.en_end _ hen))
      simpa using this
    | @app d r f0 d' r' n q he0 hp ih =>
      obtain ⟨y, hy⟩ := hC.app _ _ _ _ _ hx he0
      have hr := (hR _).mpr (WRun.app hx he0 hy)
      have := Built.From.run (a := [.application n.val]) hr (.cons rfl .nil) (ih hy he hs)
      simpa using this
    | @row d r f0 d' r' j l0 q he0 hr0 hj hp ih =>
      obtain ⟨⟨a, ha⟩, y, hy⟩ := hC.row _ _ _ _ _ hx he0 hr0
      have hr1 := (hR _).mpr (WRun.lab hx he0 hr0 ha)
      have hr2 := (hR _).mpr (WRun.pos hx he0 hr0 ha hy)
      have h2 := Built.From.run (a := [.position j]) hr2 (.cons ⟨j, rfl, hj⟩ .nil) (ih hy he hs)
      have h1 := Built.From.run (a := [.label l0.val]) hr1 (.cons rfl .nil) h2
      simpa using h1

end Sem

end Lemma.Link.QueryGraphKnown
