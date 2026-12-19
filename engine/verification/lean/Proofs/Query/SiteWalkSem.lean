module
public import Proofs.QueryClosureWalk
public import Proofs.Query.GraphTrie

/-! What the graph of `site_walk` (`engine/src/core/eval/query/graph.rs`) spells, from the shape of
its edges. The walk adds to a builder that stands for a trie (`TrieRep`) the edges of a walk from
the start `0`: they leave the start or nodes of the walk and lead to nodes of the walk or to the
end node, and no edge of the trie leaves a node of the walk. So the graph spells what the trie
spells and what the walk alone spells from the start to the end node (`spells_split`).

The walk has a node of the root (the start) and of each definition met (`At`), and a node after
each label from a node (`Af`). Its edges (`WEdge`) are those of `SiteWalk::walk`: from the node of
a definition, an application to the node of the definition applied, a label to the end node when
the ends take it, and a label to the node after it, from which any position leads to the node of
the definition of the rows. When every node of a definition has all of its edges (`DoneE`), the
walk alone spells exactly `WalkSpells` (`walk_spells_iff`). -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Ir.Closure

/-! ## The split of the walk from the trie -/

/-- A walk along edges of `In` that `WE` takes. -/
inductive WWalk (In WE : Nat × SegPat × Nat → Prop) : Nat → Key → Nat → Prop where
  | nil (x : Nat) : WWalk In WE x [] x
  | snoc {x y z : Nat} {w : Key} {p : SegPat} {s : Segment} (h : WWalk In WE x w y)
      (he : In (y, p, z)) (hw : WE (y, p, z)) (hs : p.Spells s) : WWalk In WE x (w ++ [s]) z

section Split

variable {g g0 : KeyGraph} {WE : Nat × SegPat × Nat → Prop} {H Wn En : Nat → Prop}

/-- A walk from the start of a graph whose edges are those of `g0` and of the walk `WE`: it stays
in `g0`, or it is a walk of `WE` to a node of the walk or the end. -/
theorem walk_split
    (hsub : ∀ e ∈ g.edges, e ∈ g0.edges ∨ WE e)
    (h0src : ∀ e ∈ g0.edges, H e.1)
    (h0tgt : ∀ e ∈ g0.edges, H e.2.2 ∨ En e.2.2)
    (h0start : ∀ e ∈ g0.edges, e.2.2 ≠ 0)
    (hWsrc : ∀ e, WE e → e.1 = 0 ∨ Wn e.1)
    (hWtgt : ∀ e, WE e → Wn e.2.2 ∨ En e.2.2)
    (hWH : ∀ y, Wn y → ¬ H y) (hEnH : ∀ y, En y → ¬ H y) (hEnW : ∀ y, En y → ¬ Wn y)
    (hW0 : ¬ Wn 0)
    {w : Key} {z : Nat} (h : Walk g 0 w z) :
    (Walk g0 0 w z ∧ (z = 0 ∨ H z ∨ En z)) ∨
      (WWalk (· ∈ g.edges) WE 0 w z ∧ (Wn z ∨ En z)) := by
  induction h with
  | nil => exact Or.inl ⟨.nil 0, Or.inl rfl⟩
  | @snoc y z' w p s hw he hs ih =>
    rcases hsub _ he with he0 | hwe
    · -- an edge of `g0` leaves a node that is held
      have hy : H y := h0src _ he0
      rcases ih with ⟨hw0, -⟩ | ⟨-, hy' | hy'⟩
      · exact Or.inl ⟨.snoc hw0 he0 hs, Or.inr (h0tgt _ he0)⟩
      · exact absurd hy (hWH _ hy')
      · exact absurd hy (hEnH _ hy')
    · rcases ih with ⟨hw0, hy⟩ | ⟨hww, hy⟩
      · rcases hWsrc _ hwe with h0 | hwn
        · simp only at h0
          subst h0
          -- a walk of `g0` back to the start is empty
          have hnil : w = [] := by
            cases hw0 with
            | nil => rfl
            | snoc _ he' _ => exact absurd rfl (h0start _ he')
          subst hnil
          exact Or.inr ⟨.snoc (.nil 0) he hwe hs, hWtgt _ hwe⟩
        · simp only at hwn
          rcases hy with rfl | hy | hy
          · exact absurd hwn hW0
          · exact absurd hy (hWH _ hwn)
          · exact absurd hwn (hEnW _ hy)
      · exact Or.inr ⟨.snoc hww he hwe hs, hWtgt _ hwe⟩

theorem wwalk_walk {In WE : Nat × SegPat × Nat → Prop} (hin : ∀ e, In e → e ∈ g.edges)
    {x z : Nat} {w : Key} (h : WWalk In WE x w z) : Walk g x w z := by
  induction h with
  | nil => exact .nil _
  | snoc _ he _ hs ih => exact .snoc ih (hin _ he) hs

theorem walk_mono (hsub : ∀ e ∈ g0.edges, e ∈ g.edges) {x z : Nat} {w : Key}
    (h : Walk g0 x w z) : Walk g x w z := by
  induction h with
  | nil => exact .nil _
  | snoc _ he hs ih => exact .snoc ih (hsub _ he) hs

end Split

/-! ## The walk -/

section Walk

variable (c : Ctx) (U : Nat → Prop) (sel : Nat → Nat → Prop)
  (Ed : Nat → Segment → Nat → Prop) (Ld : Nat → Prop) (r : Nat)
  (At : Nat → Nat → Prop) (Af : Nat → Nat → Nat → Prop) (En : Nat → Prop)

/-- The node `x` stands for the definition `d`: the start for the root, or the node of `d`. -/
def NodeOf (d x : Nat) : Prop := (d = r ∧ x = 0) ∨ At d x

/-- An edge of the walk. -/
def WEdge : Nat × SegPat × Nat → Prop
  | (x, p, y) =>
    (∃ d, NodeOf r At d x ∧
      ((∃ n f, Ed d (.application n) f ∧ Ld f ∧ p = .application n ∧ At f y) ∨
        (∃ l f, Ed d (.label l) f ∧ Ld f ∧ p = .label l ∧ ((sel d l ∧ En y) ∨ Af x l y)))) ∨
    (∃ x0 l d f, Af x0 l x ∧ p = .anyPosition ∧ NodeOf r At d x0 ∧ Ed d (.label l) f ∧ Ld f ∧
      At f y)

/-- Every site edge of `d` that leads to a target has its edges from the node `x` of `d`. -/
def DoneE (In : Nat × SegPat × Nat → Prop) (d x : Nat) : Prop :=
  ∀ s f, Ed d s f → Ld f →
    (∀ n, s = .application n → ∃ y, At f y ∧ In (x, .application n, y)) ∧
    (∀ l, s = .label l → (sel d l → ∃ y, En y ∧ In (x, .label l, y)) ∧
      ∃ a y, Af x l a ∧ At f y ∧ In (x, .label l, a) ∧ In (a, .anyPosition, y))

/-- What the walk keeps: the nodes are apart and the root leads to the targets. -/
structure WShape : Prop where
  root : r = c.prog.root
  lead_root : Ld r
  ed : ∀ d s f, Ed d s f → SiteEdge c d s f
  ld : ∀ f, Ld f → Leads c U f
  ld_edge : ∀ d s f, SiteEdge c d s f → Leads c U f → Ld f
  at0 : ∀ d, ¬ At d 0
  at_fun : ∀ d d' y, At d y → At d' y → d = d'
  af_fun : ∀ x x' l l' a, Af x l a → Af x' l' a → x = x' ∧ l = l'
  at_af : ∀ d x l y, At d y → ¬ Af x l y
  af0 : ∀ x l, ¬ Af x l 0
  en_at : ∀ d y, En y → ¬ At d y
  en_af : ∀ x l y, En y → ¬ Af x l y
  en0 : ¬ En 0

variable {c U sel Ed Ld r At Af En}

theorem nodeOf_at (hs : WShape c U Ed Ld r At Af En) {d f y : Nat} (hf : At f y)
    (hd : NodeOf r At d y) : d = f := by
  rcases hd with ⟨-, rfl⟩ | hd
  · exact absurd hf (hs.at0 f)
  · exact hs.at_fun _ _ _ hd hf

/-- **Soundness**: a walk of the walk edges from the start to the end node spells a key of
`WalkSpells`; to the node of a definition, a path of `WalkTo` to it. -/
theorem wwalk_sound (hs : WShape c U Ed Ld r At Af En) {In : Nat × SegPat × Nat → Prop}
    {w : Key} {z : Nat} (h : WWalk In (WEdge sel Ed Ld r At Af En) 0 w z) :
    (∀ d, NodeOf r At d z → WalkTo c U w d) ∧
      (∀ x l, Af x l z → ∃ w0, w = w0 ++ [.label l] ∧ ∀ d, NodeOf r At d x → WalkTo c U w0 d) ∧
      (En z → WalkSpells c U sel w) := by
  induction h with
  | nil =>
    refine ⟨fun d hd => ?_, fun x l h => absurd h (hs.af0 x l), fun h => absurd h hs.en0⟩
    rcases hd with ⟨rfl, -⟩ | hd
    · rw [hs.root]
      exact .root (hs.ld _ (hs.root ▸ hs.lead_root))
    · exact absurd hd (hs.at0 d)
  | @snoc y z w p s hw he hwe hsp ih =>
    obtain ⟨ihN, ihA, -⟩ := ih
    rcases hwe with ⟨d, hd, ⟨n, f, hed, hlf, rfl, haf⟩ | ⟨l, f, hed, hlf, rfl, ⟨hsel, hen⟩ | haf⟩⟩ |
      ⟨x0, l, d, f, hax, rfl, hd0, hed, hlf, haf⟩
    · -- an application
      simp only [SegPat.Spells] at hsp
      subst hsp
      refine ⟨fun d' hd' => ?_, fun x' l' h => absurd h (hs.at_af _ _ _ _ haf),
        fun h => absurd haf (hs.en_at _ _ h)⟩
      obtain rfl := nodeOf_at hs haf hd'
      rcases hs.ed _ _ _ hed with ⟨n', l0, args, hn, hev⟩ | ⟨l', D, m, hl, -⟩
      · cases hn
        exact .app (ihN d hd) hev (hs.ld _ hlf)
      · cases hl
    · -- a label to the end node
      simp only [SegPat.Spells] at hsp
      subst hsp
      refine ⟨fun d' hd' => ?_, fun x' l' h => absurd h (hs.en_af _ _ _ hen),
        fun _ => ⟨w, d, l, f, ihN d hd, hs.ed _ _ _ hed, hs.ld _ hlf, hsel, rfl⟩⟩
      rcases hd' with ⟨-, rfl⟩ | hd'
      · exact absurd hen hs.en0
      · exact absurd hd' (hs.en_at _ _ hen)
    · -- a label to the node after it
      simp only [SegPat.Spells] at hsp
      subst hsp
      refine ⟨fun d' hd' => ?_, fun x' l' h => ?_, fun h => absurd haf (hs.en_af _ _ _ h)⟩
      · rcases hd' with ⟨-, rfl⟩ | hd'
        · exact absurd haf (hs.af0 _ _)
        · exact absurd haf (hs.at_af _ _ _ _ hd')
      · obtain ⟨rfl, rfl⟩ := hs.af_fun _ _ _ _ _ h haf
        exact ⟨w, rfl, ihN⟩
    · -- any position after a label, to the node of the definition of the rows
      obtain ⟨j, rfl, hj⟩ := hsp
      obtain ⟨w0, rfl, hw0⟩ := ihA x0 l hax
      refine ⟨fun d' hd' => ?_, fun x' l' h => absurd h (hs.at_af _ _ _ _ haf),
        fun h => absurd haf (hs.en_at _ _ h)⟩
      obtain rfl := nodeOf_at hs haf hd'
      have := WalkTo.row (hw0 d hd0) (hs.ed _ _ _ hed) (hs.ld _ hlf) hj
      simpa using this

/-- **Completeness**: when every node of a definition has its edges, a path of `WalkTo` reaches
a node of its definition along the walk edges. -/
theorem wwalk_complete (hs : WShape c U Ed Ld r At Af En) {In : Nat × SegPat × Nat → Prop}
    (hed : ∀ d s f, SiteEdge c d s f → Ed d s f)
    (hdone : ∀ d x, NodeOf r At d x → DoneE sel Ed Ld At Af En In d x)
    {q : Key} {d : Nat} (h : WalkTo c U q d) :
    ∃ x, NodeOf r At d x ∧ WWalk In (WEdge sel Ed Ld r At Af En) 0 q x := by
  induction h with
  | root _ => exact ⟨0, Or.inl ⟨hs.root.symm, rfl⟩, .nil 0⟩
  | @app q d n f l args _ hev hf ih =>
    obtain ⟨x, hx, hw⟩ := ih
    have hE := hed _ _ _ (Or.inl ⟨n, l, args, rfl, hev⟩)
    have hL := hs.ld_edge _ _ _ (Or.inl ⟨n, l, args, rfl, hev⟩) hf
    obtain ⟨y, hy, hin⟩ := (hdone d x hx _ _ hE hL).1 n rfl
    exact ⟨y, Or.inr hy, .snoc hw hin (Or.inl ⟨d, hx, Or.inl ⟨n, f, hE, hL, rfl, hy⟩⟩) rfl⟩
  | @row q d l f j _ he hf hj ih =>
    obtain ⟨x, hx, hw⟩ := ih
    have hE := hed _ _ _ he
    have hL := hs.ld_edge _ _ _ he hf
    obtain ⟨-, a, y, ha, hy, hin1, hin2⟩ := (hdone d x hx _ _ hE hL).2 l rfl
    have h1 := WWalk.snoc hw hin1 (Or.inl ⟨d, hx, Or.inr ⟨l, f, hE, hL, rfl, Or.inr ha⟩⟩)
      (s := .label l) rfl
    have h2 := WWalk.snoc h1 hin2 (Or.inr ⟨x, l, d, f, ha, rfl, hx, hE, hL, hy⟩)
      (s := .position j) ⟨j, rfl, hj⟩
    exact ⟨y, Or.inr hy, by simpa using h2⟩

/-- **What the walk alone spells**: from the start to the end node, exactly `WalkSpells`. -/
theorem walk_spells_iff (hs : WShape c U Ed Ld r At Af En) {In : Nat × SegPat × Nat → Prop}
    (hed : ∀ d s f, SiteEdge c d s f → Ed d s f)
    (hdone : ∀ d x, NodeOf r At d x → DoneE sel Ed Ld At Af En In d x) (k : Key) :
    (∃ z, WWalk In (WEdge sel Ed Ld r At Af En) 0 k z ∧ En z) ↔ WalkSpells c U sel k := by
  constructor
  · rintro ⟨z, hw, hz⟩
    exact (wwalk_sound hs hw).2.2 hz
  · rintro ⟨q, d, l, f, hq, he, hf, hsel, rfl⟩
    obtain ⟨x, hx, hw⟩ := wwalk_complete hs hed hdone hq
    have hE := hed _ _ _ he
    have hL := hs.ld_edge _ _ _ he hf
    obtain ⟨y, hy, hin⟩ := ((hdone d x hx _ _ hE hL).2 l rfl).1 hsel
    exact ⟨y, .snoc hw hin (Or.inl ⟨d, hx, Or.inr ⟨l, f, hE, hL, rfl, Or.inl ⟨hsel, hy⟩⟩⟩) rfl, hy⟩

end Walk

section Mono

variable {sel : Nat → Nat → Prop} {Ed : Nat → Segment → Nat → Prop} {Ld : Nat → Prop} {r : Nat}
  {At At' : Nat → Nat → Prop} {Af Af' : Nat → Nat → Nat → Prop} {En En' : Nat → Prop}
  {In In' : Nat × SegPat × Nat → Prop}

theorem nodeOf_mono (hA : ∀ d y, At d y → At' d y) {d x : Nat} (h : NodeOf r At d x) :
    NodeOf r At' d x :=
  h.imp id (hA d x)

theorem wEdge_mono (hA : ∀ d y, At d y → At' d y) (hF : ∀ x l a, Af x l a → Af' x l a)
    (hE : ∀ y, En y → En' y) {e : Nat × SegPat × Nat} (h : WEdge sel Ed Ld r At Af En e) :
    WEdge sel Ed Ld r At' Af' En' e := by
  obtain ⟨x, p, y⟩ := e
  rcases h with ⟨d, hd, ⟨n, f, h1, h2, h3, h4⟩ | ⟨l, f, h1, h2, h3, ⟨h4, h5⟩ | h4⟩⟩ |
    ⟨x0, l, d, f, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨d, nodeOf_mono hA hd, Or.inl ⟨n, f, h1, h2, h3, hA _ _ h4⟩⟩
  · exact Or.inl ⟨d, nodeOf_mono hA hd, Or.inr ⟨l, f, h1, h2, h3, Or.inl ⟨h4, hE _ h5⟩⟩⟩
  · exact Or.inl ⟨d, nodeOf_mono hA hd, Or.inr ⟨l, f, h1, h2, h3, Or.inr (hF _ _ _ h4)⟩⟩
  · exact Or.inr ⟨x0, l, d, f, hF _ _ _ h1, h2, nodeOf_mono hA h3, h4, h5, hA _ _ h6⟩

theorem doneE_mono (hA : ∀ d y, At d y → At' d y) (hF : ∀ x l a, Af x l a → Af' x l a)
    (hE : ∀ y, En y → En' y) (hI : ∀ e, In e → In' e) {d x : Nat}
    (h : DoneE sel Ed Ld At Af En In d x) : DoneE sel Ed Ld At' Af' En' In' d x := by
  intro s f hs hf
  obtain ⟨h1, h2⟩ := h s f hs hf
  refine ⟨fun n hn => ?_, fun l hl => ?_⟩
  · obtain ⟨y, hy, hin⟩ := h1 n hn
    exact ⟨y, hA _ _ hy, hI _ hin⟩
  · obtain ⟨h3, a, y, ha, hy, hin1, hin2⟩ := h2 l hl
    exact ⟨fun hs' => (h3 hs').imp fun y hy => ⟨hE _ hy.1, hI _ hy.2⟩, a, y, hF _ _ _ ha,
      hA _ _ hy, hI _ hin1, hI _ hin2⟩

end Mono

end Lemma.Link.QueryGraph
