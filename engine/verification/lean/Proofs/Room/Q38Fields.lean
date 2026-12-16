module
public import Proofs.Room.Q37MemMax
public import Proofs.Room.Q28Members

/-! `plan::room` (`query_room`), the fields of the folds of a walk: sums and greatest values over
the folded occurrences, and the occurrences of every root as `Room.allOcc` lists them. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

variable (P : Program) [policy : ReadPolicy P] (A : Annotations) (N : Nat) (n : Nat) (M : Nat → Nat → Nat) (e1 mm : Nat)

/-- A sum field of the folds. -/
theorem stepL_sum (reg : Bool) (L : List Occ) (X : FoldsN) (f : FoldsN → Nat) (g : Occ → Nat)
    (hf : ∀ Y o, f (Y.step P A N reg n M e1 mm o) = f Y + g o) :
    f (stepL P A N reg n M e1 mm X L) = f X + (L.map g).sum := by
  induction L generalizing X with
  | nil => simp [stepL]
  | cons o L ih =>
    have : stepL P A N reg n M e1 mm X (o :: L) =
        stepL P A N reg n M e1 mm (X.step P A N reg n M e1 mm o) L := rfl
    rw [this, ih, hf]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A greatest field of the folds. -/
theorem stepL_max (reg : Bool) (L : List Occ) (X : FoldsN) (f : FoldsN → Nat) (g : Occ → Nat)
    (hf : ∀ Y o, f (Y.step P A N reg n M e1 mm o) = max (f Y) (g o)) :
    f (stepL P A N reg n M e1 mm X L) = max (f X) ((L.map g).foldr max 0) := by
  induction L generalizing X with
  | nil => simp [stepL]
  | cons o L ih =>
    have : stepL P A N reg n M e1 mm X (o :: L) =
        stepL P A N reg n M e1 mm (X.step P A N reg n M e1 mm o) L := rfl
    rw [this, ih, hf]
    simp only [List.map_cons, List.foldr_cons]
    omega

/-- The fields of the folds of the walk without regions, from the zero record. -/
structure WalkFields (L : List Occ) (X : FoldsN) : Prop where
  vmax : X.vmax = (L.map fun o => (cnt P A N o.W o.e o.a).v).foldr max 0
  elmax : X.elmax = (L.map fun o => (cnt P A N o.W o.e o.a).el).foldr max 0
  famax : X.famax = (L.map fun o => (cnt P A N o.W o.e o.a).fa).foldr max 0
  lmax : X.lmax = (L.map fun o => len o.a).foldr max 0
  partsmax : X.partsmax = (L.map fun o => o.e.parts.length).foldr max 0
  binmax : X.binmax = (L.map appBinders).foldr max 0
  rdmax : X.rdmax = (L.map (Occ.rdW P A N)).foldr max 0
  rrmax : X.rrmax = (L.map (Occ.rrOne P A N)).foldr max 0
  cells : X.cells = (L.map (Occ.cells P A N false)).sum
  rr : X.rr = (L.map (Occ.rr P A N)).sum
  mat : X.mat = (L.map (matG P A N M e1 mm)).sum
  rrfa : X.rrfa = (L.map fun o => if o.prod then o.rrOne P A N + (cnt P A N o.W o.e o.a).fa
    else 0).foldr max 0
  cellsRuns : X.cellsRuns = (L.map fun o => o.runs P A N * o.cells P A N false).sum

theorem walkFields_of (L : List Occ) :
    WalkFields P A N M e1 mm L (stepL P A N false n M e1 mm FoldsN.zero L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stepL_max P A N n M e1 mm false L _ (·.vmax) (fun o => (cnt P A N o.W o.e o.a).v) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.elmax) (fun o => (cnt P A N o.W o.e o.a).el) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.famax) (fun o => (cnt P A N o.W o.e o.a).fa) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.lmax) (fun o => len o.a) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.partsmax) (fun o => o.e.parts.length) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.binmax) appBinders (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.rdmax) (Occ.rdW P A N) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.rrmax) (Occ.rrOne P A N) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_sum P A N n M e1 mm false L _ (·.cells) (Occ.cells P A N false) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_sum P A N n M e1 mm false L _ (·.rr) (Occ.rr P A N) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_sum P A N n M e1 mm false L _ (·.mat) (matG P A N M e1 mm) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_max P A N n M e1 mm false L _ (·.rrfa)
      (fun o => if o.prod then o.rrOne P A N + (cnt P A N o.W o.e o.a).fa else 0)
      (fun Y o => by by_cases h : o.prod <;> simp [FoldsN.step, h])]
    simp [FoldsN.zero]
  · rw [stepL_sum P A N n M e1 mm false L _ (·.cellsRuns) (fun o => o.runs P A N * o.cells P A N false) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]

/-- The fields of the folds of a region walk: its cells and its places. -/
theorem regFields_of (L : List Occ) :
    (stepL P A N true n M e1 mm FoldsN.zero L).cells = (L.map (Occ.cells P A N true)).sum ∧
    (stepL P A N true n M e1 mm FoldsN.zero L).places = (L.map (·.F)).sum := by
  constructor
  · rw [stepL_sum P A N n M e1 mm true L _ (·.cells) (Occ.cells P A N true) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]
  · rw [stepL_sum P A N n M e1 mm true L _ (·.places) (·.F) (fun Y o => by simp [FoldsN.step])]; simp [FoldsN.zero]

end Lemma.Link.RoomQ
