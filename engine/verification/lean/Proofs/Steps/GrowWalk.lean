module
public import Proofs.Steps.GrowApply
public import Proofs.Steps.GivenObjects

/-! sl-run-16: the objects that the walk of `instance_at` to the instance at a key interns
(`walkObjs`, the part of `factorObjs` before the instance at the key), the premise that the
instance `InstanceAt` finds at a prefix of the key is the one `instPath` walks to (`IOk`), and the
growth of a heap by a frame with no binder (`make_frame`, `member_place`), relative to a list of
objects. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (instPath segObj factorObjs)

/-- **The objects of the walk to the instance at `k`** (`instance_at`): the prefixes of `k`, the
root instance, and the frame made at each segment (`segObj`). -/
noncomputable def walkObjs (c : Ctx) (k : Key) : List SObj :=
  k.inits.map SObj.key ++ [SObj.inst (.mk c.prog.root [] [])] ++
    (List.range k.length).filterMap (fun j => segObj c (k.take j) k[j]?)

/-- **The instance `InstanceAt` finds at a prefix of `k` is the one `instPath` walks to.** -/
def IOk (c : Ctx) (M : Memo) (k : Key) : Prop :=
  ∀ p rest i rs, k = p ++ rest → InstanceAt c M p i rs → instPath c p = some i

/-- `IOk` of a key holds at its prefixes. -/
theorem IOk.prefix {c : Ctx} {M : Memo} {k p rest : Key} (h : IOk c M k) (hk : k = p ++ rest) :
    IOk c M p := by
  intro p' rest' i rs hp hi
  exact h p' (rest' ++ rest) i rs (by rw [hk, hp, List.append_assoc]) hi

/-- **What the walk to `k` adds**: no cell besides the objects of the walk, when the instances it
finds are those `instPath` walks to. -/
def AtGrow (nodes : List ir.program.Node) (c : Ctx) (M : Memo) (k : Key)
    (heap heap' : eval.heap.Heap) : Prop :=
  IOk c M k → ∀ S : List SObj, (∀ x ∈ walkObjs c k, x ∈ S) → Grow nodes S 0 heap heap'

theorem AtGrow.trans {nodes : List ir.program.Node} {c : Ctx} {M : Memo} {k : Key}
    {h1 h2 h3 : eval.heap.Heap} (a : AtGrow nodes c M k h1 h2)
    (b : AtGrow nodes c M k h2 h3) : AtGrow nodes c M k h1 h3 :=
  fun hk S hS => grow_trans (a hk S hS) (b hk S hS)

theorem AtGrow.refl (nodes : List ir.program.Node) (c : Ctx) (M : Memo) (k : Key)
    (heap : eval.heap.Heap) : AtGrow nodes c M k heap heap :=
  fun _ S _ => grow_refl nodes S heap

/-- The prefixes of `k` are objects of the walk. -/
theorem key_mem_walkObjs (c : Ctx) {k p rest : Key} (hk : k = p ++ rest) :
    SObj.key p ∈ walkObjs c k := by
  unfold walkObjs
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, ?_, rfl⟩))
  rw [List.mem_inits, hk]
  exact List.prefix_append p rest

theorem root_mem_walkObjs (c : Ctx) (k : Key) :
    SObj.inst (.mk c.prog.root [] []) ∈ walkObjs c k := by
  unfold walkObjs
  simp

/-- The frame made at the segment after the prefix `p` is an object of the walk. -/
theorem seg_mem_walkObjs (c : Ctx) {k p rest : Key} {g : Segment} {x : SObj}
    (hk : k = p ++ g :: rest) (hx : segObj c p (some g) = some x) : x ∈ walkObjs c k := by
  unfold walkObjs
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨p.length, ?_, ?_⟩)
  · rw [List.mem_range, hk]; simp
  · have h1 : k.take p.length = p := by rw [hk]; simp
    have h2 : k[p.length]? = some g := by rw [hk]; simp
    rw [h1, h2]; exact hx

/-- The frame of the application `n` of the instance `i` at the prefix `p`. -/
theorem segObj_app {c : Ctx} {p : Key} {i : Instance} {n : Nat} {ol : Option Nat} {e : Expr}
    (hp : instPath c p = some i) (ha : c.evidence.application i.definition n = some (ol, e)) :
    segObj c p (some (.application n)) = some (.frame (i.frameOf ol)) := by
  simp [segObj, hp, ha]

/-- The frame of the member `l` of the instance `i` at the prefix `p`. -/
theorem segObj_label {c : Ctx} {p : Key} {i : Instance} {l : Nat}
    (hp : instPath c p = some i) : segObj c p (some (.label l)) = some (.frame (i.frame l)) := by
  simp [segObj, hp]

/-- The objects of a factor are those of the walk and the instance at its path, as a value, with its
size frame. -/
theorem factorObjs_eq (c : Ctx) (q : Key) :
    factorObjs c q = walkObjs c q ++ match instPath c q with
      | some j => [SObj.val (.inst j), SObj.frame j.sizeFrame]
      | none => [] := rfl

theorem walkObjs_sub_factorObjs (c : Ctx) (q : Key) : ∀ x ∈ walkObjs c q, x ∈ factorObjs c q :=
  fun x hx => by rw [factorObjs_eq]; exact List.mem_append_left _ hx

theorem inst_mem_factorObjs {c : Ctx} {q : Key} {j : Instance} (h : instPath c q = some j) :
    SObj.val (.inst j) ∈ factorObjs c q := by
  rw [factorObjs_eq, h]; simp

theorem sizeFrame_mem_factorObjs {c : Ctx} {q : Key} {j : Instance} (h : instPath c q = some j) :
    SObj.frame j.sizeFrame ∈ factorObjs c q := by
  rw [factorObjs_eq, h]; simp

/-- The objects of the walk to a prefix are objects of the walk to the key. -/
theorem walkObjs_prefix (c : Ctx) {k p rest : Key} (hk : k = p ++ rest) :
    ∀ x ∈ walkObjs c p, x ∈ walkObjs c k := by
  intro x hx
  unfold walkObjs at hx ⊢
  simp only [List.mem_append, List.mem_map, List.mem_filterMap, List.mem_range,
    List.mem_singleton] at hx ⊢
  rcases hx with (⟨a, ha, rfl⟩ | h) | ⟨j, hj, hs⟩
  · left; left
    refine ⟨a, ?_, rfl⟩
    rw [List.mem_inits] at ha ⊢
    rw [hk]
    exact ha.trans (List.prefix_append p rest)
  · left; right; exact h
  · right
    refine ⟨j, by rw [hk, List.length_append]; omega, ?_⟩
    have h1 : k.take j = p.take j := by rw [hk, List.take_append_of_le_length (by omega)]
    have h2 : k[j]? = p[j]? := by rw [hk, List.getElem?_append_left hj]
    rw [h1, h2]; exact hs

/-- What a run gives, from a post that holds of it. -/
theorem spec_at {α : Type} {x : Result α} {P : α → Prop} {r : α} (h : x ⦃ P ⦄) (hx : x = ok r) :
    P r := by
  rw [hx] at h
  exact (spec_ok r).mp h

/-- `make_frame` of a frame of `S`: no cell relative to `S`. -/
theorem make_frame_grow {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Usize}
    {o : Option Usize} {I : Instance} {ol : Option Nat} {S : List SObj}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol)
    (hS : SObj.frame (.mk I [] ol) ∈ S) :
    eval.cells.make_frame heap i o ⦃ r => FrameRep nodes r.2 r.1.val (.mk I [] ol) ∧
      Grow nodes S 0 heap r.2 ⦄ := by
  unfold eval.cells.make_frame
  apply spec_mono (Apply.intern_grew_case heap (.FrameRoot i o) hw (fun h => False.elim h) hr
    (by simpa [HeapSpec.draftParts] using Lists.instance_lt hi) (by simp [HeapSpec.DraftValid])
    (by simp [HeapSpec.DraftInRange]) (by simp [HeapSpec.KeysFit]) (by simp [HeapSpec.DraftSmall]))
  rintro r ⟨hg, ⟨c, hc, hv⟩, hcase⟩
  have hrep : FrameRep nodes r.2 r.1.val (.mk I [] ol) :=
    (HeapSpec.frameRep_iff_view hc hv).mpr ⟨Lists.instanceMono hg.1 hi, ho⟩
  exact ⟨hrep, grow_of_one hg.2.1 hg.1 hcase (o := .frame (.mk I [] ol)) hrep hS⟩

/-- The growth of a run whose post bounds it, at its result. -/
theorem grow_at {α : Type} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {x : Result (α × eval.heap.Heap)} {P : α × eval.heap.Heap → Prop} {S : List SObj}
    {r : α} {heap' : eval.heap.Heap}
    (h : x ⦃ r => P r ∧ Grow nodes S 0 heap r.2 ⦄) (hx : x = ok (r, heap')) :
    Grow nodes S 0 heap heap' :=
  (spec_at h hx).2

end Lemma.Link

namespace Lemma.Link.QuerySearch

open Lemma.Ir Classical
open Lemma.Link.RoomCount (rowDef)

/-- **The definition of the rows of a member is the one of its type** (`rowDef`, `rdOf`). -/
theorem rowDef_eq {c : Ctx} {d l dd : Nat} {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[d]? = some D) (hm : D.member l = some m)
    (ht : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) : rowDef c d l = some dd := by
  have hex : ∃ D m dd, c.prog.definitions[d]? = some D ∧ D.member l = some m ∧
      (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) := ⟨D, m, dd, hD, hm, ht⟩
  have key : ∀ (D0 : Definition) (m0 : MemberDecl) (dd0 : Nat), c.prog.definitions[d]? = some D0 →
      D0.member l = some m0 → (m0.ty = .list (.inst {dd0}) ∨ m0.ty = .list (.row dd0)) → dd0 = dd := by
    intro D0 m0 dd0 h1 h2 h3
    obtain rfl := Option.some.inj (h1.symm.trans hD)
    obtain rfl := Option.some.inj (h2.symm.trans hm)
    rcases ht with h | h <;> rcases h3 with h' | h' <;> rw [h] at h' <;> simp_all
  unfold rowDef
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec.choose_spec.choose_spec
  exact congrArg some (key _ _ _ h1 h2 h3)

end Lemma.Link.QuerySearch
