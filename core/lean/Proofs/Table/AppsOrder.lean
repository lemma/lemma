module
public import Proofs.Table.AppsSeen

/-! The order of the search for the applications (`ApplicationSearch::walk`): a walk from a root
marks the nodes that the root reaches in the order of `outsideOrder`, each once, and skips the nodes
that the earlier walks marked (`run_root`). The walk is the relation `Run`, a step of the loop for
each step of it: a node that is marked is popped, and a node that is not is marked and its parts
are pushed. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.Encode

/-! ## The order of the nodes that a node reaches -/

/-- A part of a node has a lower number than the node. -/
def PartsBelow (nodes : List ir.program.Node) : Prop :=
  ∀ (i : Nat) (n : ir.program.Node), nodes[i]? = some n → ∀ j ∈ partsOutside n, j < i

/-- The parts outside bodies of the node `x`. -/
def partsAt (nodes : List ir.program.Node) (x : Nat) : List Nat :=
  match nodes[x]? with
  | some n => partsOutside n
  | none => []

theorem outsideOrderF_succ (nodes : List ir.program.Node) (f x : Nat) :
    outsideOrderF nodes (f + 1) x = x :: (partsAt nodes x).flatMap (outsideOrderF nodes f) := by
  simp only [outsideOrderF, partsAt]
  split <;> simp_all

theorem reach_of_mem_order {nodes : List ir.program.Node} :
    ∀ (f x z : Nat), z ∈ outsideOrderF nodes f x → ReachesOutside nodes x z
  | 0, x, z, h => by simp [outsideOrderF] at h
  | f + 1, x, z, h => by
    rw [outsideOrderF_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact .refl _
    · obtain ⟨p, hp, hz⟩ := List.mem_flatMap.mp h
      unfold partsAt at hp
      split at hp
      · next n hn => exact .step hn hp (reach_of_mem_order f p z hz)
      · simp at hp

theorem reach_trans {nodes : List ir.program.Node} {x y z : Nat} (h1 : ReachesOutside nodes x y)
    (h2 : ReachesOutside nodes y z) : ReachesOutside nodes x z := by
  induction h1 with
  | refl => exact h2
  | step hn hj _ ih => exact .step hn hj (ih h2)

theorem reach_le {nodes : List ir.program.Node} (hb : PartsBelow nodes) {x z : Nat}
    (h : ReachesOutside nodes x z) : z ≤ x := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hn hj _ ih => have := hb _ _ hn _ hj; omega

theorem mem_order_of_reach {nodes : List ir.program.Node} (hb : PartsBelow nodes) {x z : Nat}
    (h : ReachesOutside nodes x z) : ∀ f, x < f → z ∈ outsideOrderF nodes f x := by
  induction h with
  | refl i =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [outsideOrderF_succ]
    exact List.mem_cons_self
  | @step i j k n hn hj _ ih =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [outsideOrderF_succ]
    have hji := hb _ _ hn _ hj
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, ?_, ih f' (by omega)⟩)
    simp [partsAt, hn, hj]

theorem order_fuel {nodes : List ir.program.Node} (hb : PartsBelow nodes) :
    ∀ (f g x : Nat), x < f → x < g → outsideOrderF nodes f x = outsideOrderF nodes g x
  | 0, _, _, h, _ => by omega
  | _, 0, _, _, h => by omega
  | f + 1, g + 1, x, hf, hg => by
    rw [outsideOrderF_succ, outsideOrderF_succ]
    congr 1
    apply List.flatMap_congr
    intro p hp
    unfold partsAt at hp
    split at hp
    · next n hn =>
      have := hb _ _ hn _ hp
      exact order_fuel hb f g p (by omega) (by omega)
    · simp at hp

/-! ## The nodes of a list that a list of marked nodes does not hold -/

/-- The nodes of `l` that `V` does not hold, each once, in the order of their first place. -/
def dedupEx : List Nat → List Nat → List Nat
  | _, [] => []
  | V, a :: l => if a ∈ V then dedupEx V l else a :: dedupEx (V ++ [a]) l

theorem dedupEx_append : ∀ (V a b : List Nat),
    dedupEx V (a ++ b) = dedupEx V a ++ dedupEx (V ++ dedupEx V a) b
  | V, [], b => by simp [dedupEx]
  | V, x :: a, b => by
    simp only [List.cons_append, dedupEx]
    split
    · exact dedupEx_append V a b
    · rw [dedupEx_append (V ++ [x]) a b]
      simp

theorem dedupEx_nil_of_sub : ∀ (V l : List Nat), (∀ z ∈ l, z ∈ V) → dedupEx V l = []
  | V, [], _ => rfl
  | V, a :: l, h => by
    simp only [dedupEx, h a List.mem_cons_self, ↓reduceIte]
    exact dedupEx_nil_of_sub V l fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem mem_dedupEx_or : ∀ (V l : List Nat) (z : Nat), z ∈ l → z ∈ V ∨ z ∈ dedupEx V l
  | V, [], z, h => by simp at h
  | V, a :: l, z, h => by
    simp only [dedupEx]
    split
    · next ha =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl ha
      · exact mem_dedupEx_or V l z h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr List.mem_cons_self
      · rcases mem_dedupEx_or (V ++ [a]) l z h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · simp only [List.mem_singleton] at h
            subst h
            exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_of_mem_dedupEx : ∀ (V l : List Nat) (z : Nat), z ∈ dedupEx V l → z ∈ l
  | V, [], z, h => by simp [dedupEx] at h
  | V, a :: l, z, h => by
    simp only [dedupEx] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedupEx V l z h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupEx _ l z h)

/-- When no node of `V` meets `p`, the first node of `l` that meets it is the first of the nodes
of `l` that `V` does not hold. -/
theorem find_dedupEx (p : Nat → Bool) : ∀ (V l : List Nat), (∀ z ∈ V, p z = false) →
    (dedupEx V l).find? p = l.find? p
  | V, [], _ => rfl
  | V, a :: l, h => by
    simp only [dedupEx]
    split
    · next ha =>
      rw [find_dedupEx p V l h, List.find?_cons, h a ha]
    · rw [List.find?_cons, List.find?_cons]
      cases hpa : p a with
      | true => rfl
      | false =>
        dsimp only
        refine find_dedupEx p (V ++ [a]) l fun z hz => ?_
        rcases List.mem_append.mp hz with hz | hz
        · exact h z hz
        · simp only [List.mem_singleton] at hz
          subst hz
          exact hpa

/-! ## The walk -/

/-- A walk with the marked nodes `V` (in the order they were marked) and the stack `S` (its top
first) ends with the marked nodes `W`. -/
inductive Run (nodes : List ir.program.Node) : List Nat → List Nat → List Nat → Prop where
  | nil (V : List Nat) : Run nodes V [] V
  | seen {V S W : List Nat} {x : Nat} (hx : x ∈ V) (h : Run nodes V S W) : Run nodes V (x :: S) W
  | visit {V S W : List Nat} {x : Nat} (hx : x ∉ V) (h : Run nodes (V ++ [x]) (partsAt nodes x ++ S) W) :
      Run nodes V (x :: S) W

theorem run_prefix {nodes : List ir.program.Node} {V S W : List Nat} (h : Run nodes V S W) :
    V <+: W := by
  induction h with
  | nil => exact List.prefix_refl _
  | seen _ _ ih => exact ih
  | visit _ _ ih => exact (List.prefix_append _ _).trans ih

theorem run_seen_inv {nodes : List ir.program.Node} {V S W : List Nat} {x : Nat}
    (h : Run nodes V (x :: S) W) (hx : x ∈ V) : Run nodes V S W := by
  cases h with
  | seen _ h => exact h
  | visit hx' _ => exact absurd hx hx'

theorem run_visit_inv {nodes : List ir.program.Node} {V S W : List Nat} {x : Nat}
    (h : Run nodes V (x :: S) W) (hx : x ∉ V) : Run nodes (V ++ [x]) (partsAt nodes x ++ S) W := by
  cases h with
  | seen hx' _ => exact absurd hx' hx
  | visit _ h => exact h

/-- Every marked node that the node `x` reaches has its reached nodes marked. -/
def Closed (nodes : List ir.program.Node) (V : List Nat) (x : Nat) : Prop :=
  ∀ y ∈ V, ReachesOutside nodes x y → ∀ z, ReachesOutside nodes y z → z ∈ V

/-- The walk from a node `x`, with marked nodes closed as `Closed` says, marks the nodes that `x`
reaches and `V` does not hold, in the order of the search (`outsideOrderF`), and leaves the rest of
the stack. -/
theorem run_single {nodes : List ir.program.Node} (hb : PartsBelow nodes) :
    ∀ (f x : Nat) (V S W : List Nat), x < f → Closed nodes V x →
      Run nodes (V ++ dedupEx V (outsideOrderF nodes f x)) S W → Run nodes V (x :: S) W
  | 0, _, _, _, _, h, _, _ => by omega
  | f + 1, x, V, S, W, hf, hc, h => by
    rw [outsideOrderF_succ] at h
    by_cases hx : x ∈ V
    · refine Run.seen hx ?_
      have hsub : ∀ z ∈ x :: (partsAt nodes x).flatMap (outsideOrderF nodes f), z ∈ V := by
        intro z hz
        have hr : ReachesOutside nodes x z := by
          rw [← outsideOrderF_succ] at hz
          exact reach_of_mem_order _ _ _ hz
        exact hc x hx (.refl x) z hr
      rw [dedupEx_nil_of_sub V _ hsub, List.append_nil] at h
      exact h
    · refine Run.visit hx ?_
      simp only [dedupEx, hx, ↓reduceIte] at h
      have h' : Run nodes ((V ++ [x]) ++ dedupEx (V ++ [x])
          ((partsAt nodes x).flatMap (outsideOrderF nodes f))) S W := by
        simpa using h
      -- the walks from the parts, one after the other
      have hmany : ∀ (ps : List Nat) (U : List Nat), (∀ p ∈ ps, p < f) →
          (∀ y ∈ U, (∃ p ∈ ps, ReachesOutside nodes p y) →
            ∀ z, ReachesOutside nodes y z → z ∈ U) →
          Run nodes (U ++ dedupEx U (ps.flatMap (outsideOrderF nodes f))) S W →
          Run nodes U (ps ++ S) W := by
        intro ps
        induction ps with
        | nil => intro U _ _ h; simpa [dedupEx] using h
        | cons p qs ih =>
          intro U hlt hcl h
          rw [List.flatMap_cons, dedupEx_append, ← List.append_assoc] at h
          set U1 := U ++ dedupEx U (outsideOrderF nodes f p) with hU1
          have hpf : p < f := hlt p List.mem_cons_self
          have hq := ih U1 (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) (by
            intro y hy hrq z hz
            rcases List.mem_append.mp hy with hy | hy
            · obtain ⟨q, hq, hr⟩ := hrq
              rcases List.mem_append.mp (show z ∈ U ++ dedupEx U (outsideOrderF nodes f p) from
                List.mem_append_left _ (hcl y hy ⟨q, List.mem_cons_of_mem _ hq, hr⟩ z hz)) with
                h | h
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ h
            · have hpy := reach_of_mem_order f p y (mem_of_mem_dedupEx _ _ _ hy)
              have hpz : ReachesOutside nodes p z := reach_trans hpy hz
              rcases mem_dedupEx_or U _ z (mem_order_of_reach hb hpz f hpf) with h | h
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ h) h
          have hcp : Closed nodes U p := fun y hy hr z hz => hcl y hy ⟨p, List.mem_cons_self, hr⟩ z hz
          exact run_single hb f p U (qs ++ S) W hpf hcp hq
      refine hmany (partsAt nodes x) (V ++ [x]) (fun p hp => ?_) (fun y hy hrp z hz => ?_) h'
      · unfold partsAt at hp
        split at hp
        · next n hn => have := hb _ _ hn _ hp; omega
        · simp at hp
      · obtain ⟨p, hp, hr⟩ := hrp
        unfold partsAt at hp
        split at hp
        · next n hn =>
          have hpx := hb _ _ hn _ hp
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ (hc y hy (.step hn hp hr) z hz)
          · simp only [List.mem_singleton] at hy
            subst hy
            have := reach_le hb hr
            omega
        · simp at hp

/-- The walk from a root: with the marked nodes `V`, closed under reaching, the walk from `x` ends
with the nodes that `x` reaches and `V` does not hold added in the order of `outsideOrder`. -/
theorem run_root {nodes : List ir.program.Node} (hb : PartsBelow nodes) (V : List Nat) (x : Nat)
    (hc : ∀ y ∈ V, ∀ z, ReachesOutside nodes y z → z ∈ V) :
    Run nodes V [x] (V ++ dedupEx V (outsideOrder nodes x)) :=
  run_single hb (x + 1) x V [] _ (by omega) (fun y hy _ z hz => hc y hy z hz) (.nil _)

/-- The node that the walk marks after the marked nodes `V`, which hold the marks `V0` from before
the walk from `ρ`, is the first node in the order of the search from `ρ` that meets `p`, when no
node of `V` meets `p`. -/
theorem find_of_run {nodes : List ir.program.Node} (p : Nat → Bool) {V0 V : List Nat} {ρ x : Nat}
    (h0 : V0 <+: V) (hpre : V ++ [x] <+: V0 ++ dedupEx V0 (outsideOrder nodes ρ))
    (hV : ∀ z ∈ V, p z = false) (hx : p x = true) :
    (outsideOrder nodes ρ).find? p = some x := by
  obtain ⟨M, rfl⟩ := h0
  have hV0 : ∀ z ∈ V0, p z = false := fun z hz => hV z (List.mem_append_left _ hz)
  rw [← find_dedupEx p V0 _ hV0]
  obtain ⟨rest, hrest⟩ := hpre
  rw [List.append_assoc, List.append_assoc] at hrest
  have hT := List.append_cancel_left hrest
  rw [← hT, List.find?_append]
  have hM : M.find? p = none := List.find?_eq_none.mpr fun z hz => by
    simp [hV z (List.mem_append_right _ hz)]
  rw [hM, Option.none_or, List.find?_append, List.find?_singleton, hx]
  rfl

theorem isAppNamed_iff_bool {nodes : List ir.program.Node} {n e : Nat} :
    IsAppNamed nodes n e ↔ isApplicationNamed nodes n e = true := by
  unfold IsAppNamed isApplicationNamed
  constructor
  · rintro ⟨f, n', args, h, rfl⟩
    rw [h]; simp
  · intro h
    split at h
    · next f n' args hn => exact ⟨f, n', args, hn, by simpa using h⟩
    · cases h

end Lemma.Link.TableSpec
