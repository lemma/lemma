module
public import Proofs.Query.RoomCountRenCount
public import Proofs.Query.RustCanonBelow
public import Proofs.Query.RoomLedgerWorld

/-! **The objects a swap renames, as sub-objects of
the model**, and the premise `hOb` of `memoU_card_le_Hren` from two counts of them.

`Renamer::cell` (canon.rs) walks every cell that the cell it renames reaches through `kids`
(`Reach`, RustCanonCell) and adds one memo entry per cell. A cell of a well formed heap stands for
an object of the model (`ObjRep`), and the cells it holds stand for the parts of that object
(`SObj.kids`: the ends of a range, the thunks of a list, the instance of an instance value, the
instance, the instance value and the key values of each row of a table, the value of a ready thunk,
the frame of a pending one, the key and the argument thunks of an instance, the instance, the
nearest binder thunk and the frame of the other binders of a frame). So every cell a cell of `x`
reaches stands for a sub-object of `x` (`SubStar`, the closure of `SObj.kids`): `reach_sub`. A key
holds no cell (`PathPush` is a leaf of `kids`).

Hence the renamer's memo entries of a swap of `R` for `R'` are pairs of `s(R, R')` with
sub-objects of what the swap renames: the frames of the places that `canonicalize` renames and the
objects of the records that `materialize` renames back (`SwapCover`). A finite set of objects has
finitely many sub-objects (`sub_finite`, `subClo`), and the cover the ledger asks of the renamer
(`ObjCover`, `RecCover`) holds for every object whose sub-objects are in the memo universe with
keys of at most `Kp` parts (`objCover_of_sub`, `recCover_of_sub`).

The memo universe per root met `R` is `renOb Fr Rs R`: the sub-objects of the frames `Fr R` and of
the objects of the records `Rs R` (`recObjs`). `memoU_card_le_Hren_of` gives `memoU ≤ Hren` from
the two counts left: the sub-objects of the frames renamed at a root of `dd` (`hFr`) and of the
records renamed back (`hRec`) at most `regC dd` each. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomLedger
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld

/-! ## The sub-objects of the model -/

/-- **The parts of an object that its cell holds** (`cellKids` of its cell, `kids` of canon.rs):
the ends of a range, the thunks of a list, the instance of an instance value; for each row of a
table its instance, the instance value of the row (the `Inst` cell the values of a table hold,
`KeyedLayout`) and its key values; the value of a ready thunk, the frame of a pending one; the key
and the argument thunks of an instance; the instance of a frame, and with a binder the binder's
thunk and the frame of the other binders. A key, a leaf value, a subject, a source and a violation
have none that a swap renames (a key is a leaf of `kids`). -/
def SObj.kids : SObj → List SObj
  | .val (.range a b) => [.val a, .val b]
  | .val (.list ts) => ts.map .thunk
  | .val (.inst I) => [.inst I]
  | .val (.keyed rl) => rl.flatMap fun r => .inst r.1 :: .val (.inst r.1) :: r.2.map .val
  | .thunk (.ready v) => [.val v]
  | .thunk (.pending _ Φ) => [.frame Φ]
  | .inst (.mk _ k al) => .key k :: al.map fun a => .thunk a.2
  | .frame (.mk I [] _) => [.inst I]
  | .frame (.mk I (((t, _), _) :: bl) o) => [.inst I, .thunk t, .frame (.mk I bl o)]
  | _ => []

/-- `o` is a sub-object of `x`: `x` or, at any depth, a part of a part. -/
def SubStar (x o : SObj) : Prop := Relation.ReflTransGen (fun a b => b ∈ SObj.kids a) x o

theorem subStar_refl (x : SObj) : SubStar x x := Relation.ReflTransGen.refl

theorem subStar_head {x y o : SObj} (hy : y ∈ SObj.kids x) (h : SubStar y o) : SubStar x o :=
  Relation.ReflTransGen.head hy h

theorem subStar_trans {x y o : SObj} (h1 : SubStar x y) (h2 : SubStar y o) : SubStar x o :=
  Relation.ReflTransGen.trans h1 h2

/-- The objects a swap renames: keys, values, thunks, instances and frames (no subject, source or
violation: `kids` of canon.rs panics on them). -/
def Renamable : SObj → Prop
  | .key _ | .val _ | .thunk _ | .inst _ | .frame _ => True
  | _ => False

theorem renamable_kids {x y : SObj} (hy : y ∈ SObj.kids x) : Renamable y := by
  revert y
  unfold SObj.kids
  split <;> simp [Renamable] <;> aesop

/-- The parts of a table that a row gives. -/
theorem kids_keyed {rl : List (Instance × List Value)} {q : Instance × List Value} (hq : q ∈ rl) :
    SObj.inst q.1 ∈ SObj.kids (.val (.keyed rl)) ∧ SObj.val (.inst q.1) ∈ SObj.kids (.val (.keyed rl)) ∧
      ∀ v ∈ q.2, SObj.val v ∈ SObj.kids (.val (.keyed rl)) := by
  refine ⟨?_, ?_, fun v hv => ?_⟩ <;> unfold SObj.kids <;>
    refine List.mem_flatMap.mpr ⟨q, hq, ?_⟩
  · simp
  · simp
  · simp [hv]

/-- A sub-object of a renamable object is renamable. -/
theorem subStar_renamable {x o : SObj} (hx : Renamable x) (h : SubStar x o) : Renamable o := by
  induction h with
  | refl => exact hx
  | tail _ hk _ => exact renamable_kids hk

/-! ## Every cell a cell reaches stands for a sub-object -/

section Reach

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- A cell reaches itself or, through one of its kids, what the kid reaches. -/
theorem reach_inv {i j : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[i]? = some c)
    (h : Reach heap i j) : j = i ∨ ∃ k ∈ cellKids heap c, Reach heap k j := by
  cases h with
  | refl => exact Or.inl rfl
  | step hc' hk hr =>
    cases Lists.cell_eq hc hc'
    exact Or.inr ⟨_, hk, hr⟩

/-- A cell of a key reaches only itself. -/
theorem reach_path {p j : Nat} {k : Key} (hp : PathRep heap p k) (h : Reach heap p j) : j = p := by
  cases h with
  | refl => rfl
  | step hc hk _ =>
    cases hp with
    | nil h0 => cases Lists.cell_eq hc h0; simp [cellKids, cellParts] at hk
    | push h0 _ _ => cases Lists.cell_eq hc h0; simp [cellKids] at hk

set_option hygiene false in
/-- The cases of the induction of `reach_sub_*` over the mutual representation (the recursors of
the mutual types share their minor premises). Not hygienic: it reads `heap`, `nodes` and `hw`. -/
local macro "reach_sub_cases" : tactic => `(tactic| (
    case k_bool =>
      intro i b h j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, -⟩
      · exact ⟨SObj.val _, ValueRep.bool h, subStar_refl _⟩
      · simp [cellKids, cellParts] at hk
    case k_num =>
      intro i x r q h hr hv hq j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, -⟩
      · exact ⟨SObj.val _, ValueRep.num h hr hv hq, subStar_refl _⟩
      · simp [cellKids, cellParts] at hk
    case k_amt =>
      intro i x r m q n h hr hv hq hm j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, -⟩
      · exact ⟨SObj.val _, ValueRep.amt h hr hv hq hm, subStar_refl _⟩
      · simp [cellKids, cellParts] at hk
    case k_radical =>
      intro i id s d a D h hm hd c k r _ _ _ j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, -⟩
      · exact ⟨SObj.val _, ValueRep.radical h hm hd c k r, subStar_refl _⟩
      · simp [cellKids] at hk
    case k_pair =>
      intro i id s d e a D h hm hd he c k r z t u _ _ _ _ _ _ j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, -⟩
      · exact ⟨SObj.val _, ValueRep.pair h hm hd he c k r z t u, subStar_refl _⟩
      · simp [cellKids] at hk
    case k_text =>
      intro i s ps h hs hp j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, -⟩
      · exact ⟨SObj.val _, ValueRep.text h hs hp, subStar_refl _⟩
      · simp [cellKids, cellParts] at hk
    case k_range =>
      intro i a b x y h hx hy ihx ihy j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hr⟩
      · exact ⟨SObj.val _, ValueRep.range h hx hy, subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · obtain ⟨o, ho, hs⟩ := ihx j hr
          exact ⟨o, ho, subStar_head (by simp [SObj.kids]) hs⟩
        · obtain ⟨o, ho, hs⟩ := ihy j hr
          exact ⟨o, ho, subStar_head (by simp [SObj.kids]) hs⟩
    case k_list =>
      intro i s ts h hs ht ih j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hr⟩
      · exact ⟨SObj.val _, ValueRep.list h hs ht, subStar_refl _⟩
      · simp only [cellKids, cellParts] at hk
        obtain ⟨o, ho, t, htm, hs'⟩ := ih k hk j hr
        exact ⟨o, ho, subStar_head (by simp [SObj.kids]; exact htm) hs'⟩
    case k_inst =>
      intro i j' I h hj' ih j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hr⟩
      · exact ⟨SObj.val _, ValueRep.inst h hj', subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        obtain ⟨o, ho, hs'⟩ := ih j hr
        exact ⟨o, ho, subStar_head (by simp [SObj.kids]) hs'⟩
    case k_keyed =>
      intro i s v rl h hs hv hr ih j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hrk⟩
      · exact ⟨SObj.val _, ValueRep.keyed h hs hv hr, subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_append, List.mem_map] at hk
        rcases hk with ⟨r, hrm, rfl⟩ | hk
        · obtain ⟨q, hq, -, hreach⟩ := ih.1 r hrm
          obtain ⟨o, ho, hs'⟩ := hreach j hrk
          exact ⟨o, ho, subStar_head (kids_keyed hq).1 hs'⟩
        · have hl : KeyedLayout heap 0 (spanOf heap.rows.val s) (spanIds heap v) :=
            hw.inv.valid i _ h
          have hcov := layout_cover (VS := spanIds heap v) _ 0 (by simpa using hl)
          simp only [List.drop_zero] at hcov
          obtain ⟨r, hrm, hx | hx⟩ := hcov k hk
          · obtain ⟨q, hq, hqi, hreach⟩ := ih.1 r hrm
            rcases reach_inv hx hrk with rfl | ⟨k', hk', hr'⟩
            · exact ⟨SObj.val _, ValueRep.inst hx hqi,
                subStar_head (kids_keyed hq).2.1
                  (subStar_refl _)⟩
            · simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false] at hk'
              subst hk'
              obtain ⟨o, ho, hs'⟩ := hreach j hr'
              exact ⟨o, ho, subStar_head (kids_keyed hq).1 hs'⟩
          · obtain ⟨o, ho, q, hq, w, hw', hs'⟩ := ih.2 r hrm k hx j hrk
            exact ⟨o, ho, subStar_head ((kids_keyed hq).2.2 w hw') hs'⟩
    case k_ready =>
      intro i v x h hv ih j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hr⟩
      · exact ⟨SObj.thunk _, ThunkRep.ready h hv, subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        obtain ⟨o, ho, hs'⟩ := ih j hr
        exact ⟨o, ho, subStar_head (by simp [SObj.kids]) hs'⟩
    case k_pending =>
      intro i e f x Φ h he hf ih j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hr⟩
      · exact ⟨SObj.thunk _, ThunkRep.pending h he hf, subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        obtain ⟨o, ho, hs'⟩ := ih j hr
        exact ⟨o, ho, subStar_head (by simp [SObj.kids]) hs'⟩
    case k_mk =>
      intro i d p s dl k al h hd hp hs ha ih j hj
      rcases reach_inv h hj with rfl | ⟨k', hk, hr⟩
      · exact ⟨SObj.inst _, InstanceRep.mk h hd hp hs ha, subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_cons, List.mem_map] at hk
        rcases hk with rfl | ⟨a, ham, rfl⟩
        · cases reach_path hp hr
          exact ⟨SObj.key _, hp, subStar_head (by simp [SObj.kids])
            (subStar_refl _)⟩
        · obtain ⟨o, ho, q, hq, hs'⟩ := ih a ham j hr
          exact ⟨o, ho, subStar_head (by simp only [SObj.kids]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) hs'⟩
    case k_root =>
      intro i j' o I ol h hj' ho ih j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hr⟩
      · exact ⟨SObj.frame _, FrameRep.root h hj' ho, subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        obtain ⟨o', ho', hs'⟩ := ih j hr
        exact ⟨o', ho', subStar_head (by simp [SObj.kids]) hs'⟩
    case k_cons =>
      intro i j' p o b I bl ol t n e h hj' ho ht hn he hp ihj iht ihp j hj
      rcases reach_inv h hj with rfl | ⟨k, hk, hr⟩
      · exact ⟨SObj.frame _, FrameRep.cons h hj' ho ht hn he hp,
          subStar_refl _⟩
      · simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · obtain ⟨o', ho', hs'⟩ := ihj j hr
          exact ⟨o', ho', subStar_head (by simp [SObj.kids]) hs'⟩
        · obtain ⟨o', ho', hs'⟩ := iht j hr
          exact ⟨o', ho', subStar_head (by simp [SObj.kids]) hs'⟩
        · obtain ⟨o', ho', hs'⟩ := ihp j hr
          exact ⟨o', ho', subStar_head (by simp [SObj.kids]) hs'⟩
    case k_argsNil =>
      intro a ha
      cases ha
    case k_argsCons =>
      intro a xs l t rest hl ht hr iht ihr x hx j hj
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨o, ho, hs'⟩ := iht j hj
        exact ⟨o, ho, (l, t), List.mem_cons_self, hs'⟩
      · obtain ⟨o, ho, q, hq, hs'⟩ := ihr x hx j hj
        exact ⟨o, ho, q, List.mem_cons_of_mem _ hq, hs'⟩
    case k_rowsNil =>
      intro vs
      refine ⟨?_, ?_⟩ <;> intro r hr <;> cases hr
    case k_rowsCons =>
      intro vs r xs I ks rest hi hs hk hr ihi ihk ihr
      refine ⟨fun r' hr' => ?_, fun r' hr' x hx j hj => ?_⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨(I, ks), List.mem_cons_self, hi, ihi⟩
        · obtain ⟨q, hq, h1, h2⟩ := ihr.1 r' hr'
          exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · obtain ⟨o, ho, v, hv, hs'⟩ := ihk x hx j hj
          exact ⟨o, ho, (I, ks), List.mem_cons_self, v, hv, hs'⟩
        · obtain ⟨o, ho, q, hq, v, hv, hs'⟩ := ihr.2 r' hr' x hx j hj
          exact ⟨o, ho, q, List.mem_cons_of_mem _ hq, v, hv, hs'⟩
    case k_thNil =>
      intro x hx
      cases hx
    case k_thCons =>
      intro a b l1 l2 _ _ ih1 ih2 x hx j hj
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨o, ho, hs'⟩ := ih1 j hj
        exact ⟨o, ho, b, List.mem_cons_self, hs'⟩
      · obtain ⟨o, ho, t, ht, hs'⟩ := ih2 x hx j hj
        exact ⟨o, ho, t, List.mem_cons_of_mem _ ht, hs'⟩
    case k_vNil =>
      intro x hx
      cases hx
    case k_vCons =>
      intro a b l1 l2 _ _ ih1 ih2 x hx j hj
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨o, ho, hs'⟩ := ih1 j hj
        exact ⟨o, ho, b, List.mem_cons_self, hs'⟩
      · obtain ⟨o, ho, t, ht, hs'⟩ := ih2 x hx j hj
        exact ⟨o, ho, t, List.mem_cons_of_mem _ ht, hs'⟩))

set_option hygiene false in
/-- The motives of `reach_sub_*`: every cell the cell of the object reaches stands for a
sub-object of it. Not hygienic: it reads `heap` and `nodes`. -/
local macro "reach_sub_rec" rec:ident h:term : tactic => `(tactic| (
  refine $rec
    (motive_1 := fun i v _ => ∀ j, Reach heap i j →
      ∃ o, ObjRep nodes heap j o ∧ SubStar (.val v) o)
    (motive_2 := fun i t _ => ∀ j, Reach heap i j →
      ∃ o, ObjRep nodes heap j o ∧ SubStar (.thunk t) o)
    (motive_3 := fun i I _ => ∀ j, Reach heap i j →
      ∃ o, ObjRep nodes heap j o ∧ SubStar (.inst I) o)
    (motive_4 := fun i Φ _ => ∀ j, Reach heap i j →
      ∃ o, ObjRep nodes heap j o ∧ SubStar (.frame Φ) o)
    (motive_5 := fun xs al _ => ∀ a ∈ xs, ∀ j, Reach heap a.thunk.val j →
      ∃ o, ObjRep nodes heap j o ∧ ∃ q ∈ al, SubStar (.thunk q.2) o)
    (motive_6 := fun vs rs rl _ =>
      (∀ r ∈ rs, ∃ q ∈ rl, InstanceRep nodes heap r.instance.val q.1 ∧
        ∀ j, Reach heap r.instance.val j → ∃ o, ObjRep nodes heap j o ∧ SubStar (.inst q.1) o) ∧
      ∀ r ∈ rs, ∀ x ∈ (vs.drop r.key_start.val).take r.key_len.val, ∀ j, Reach heap x j →
        ∃ o, ObjRep nodes heap j o ∧ ∃ q ∈ rl, ∃ v ∈ q.2, SubStar (.val v) o)
    (motive_7 := fun a b _ => ∀ x ∈ a, ∀ j, Reach heap x j →
      ∃ o, ObjRep nodes heap j o ∧ ∃ t ∈ b, SubStar (.thunk t) o)
    (motive_8 := fun a b _ => ∀ x ∈ a, ∀ j, Reach heap x j →
      ∃ o, ObjRep nodes heap j o ∧ ∃ v ∈ b, SubStar (.val v) o)
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons $h
  reach_sub_cases))

theorem reach_sub_val (hw : WfHeap nodes heap) {i : Nat} {v : Value} (h : ValueRep nodes heap i v) :
    ∀ j, Reach heap i j → ∃ o, ObjRep nodes heap j o ∧ SubStar (.val v) o := by
  reach_sub_rec ValueRep.rec h

theorem reach_sub_thunk (hw : WfHeap nodes heap) {i : Nat} {t : Thunk}
    (h : ThunkRep nodes heap i t) :
    ∀ j, Reach heap i j → ∃ o, ObjRep nodes heap j o ∧ SubStar (.thunk t) o := by
  reach_sub_rec ThunkRep.rec h

theorem reach_sub_inst (hw : WfHeap nodes heap) {i : Nat} {I : Instance}
    (h : InstanceRep nodes heap i I) :
    ∀ j, Reach heap i j → ∃ o, ObjRep nodes heap j o ∧ SubStar (.inst I) o := by
  reach_sub_rec InstanceRep.rec h

theorem reach_sub_frame (hw : WfHeap nodes heap) {i : Nat} {Φ : Frame}
    (h : FrameRep nodes heap i Φ) :
    ∀ j, Reach heap i j → ∃ o, ObjRep nodes heap j o ∧ SubStar (.frame Φ) o := by
  reach_sub_rec FrameRep.rec h

/-- **Every cell that the cell of a renamable object reaches stands for a sub-object of it.** -/
theorem reach_sub (hw : WfHeap nodes heap) {x : SObj} (hx : Renamable x) {i : Nat}
    (h : ObjRep nodes heap i x) :
    ∀ j, Reach heap i j → ∃ o, ObjRep nodes heap j o ∧ SubStar x o := by
  cases x with
  | key k =>
    intro j hj
    cases reach_path (k := k) h hj
    exact ⟨_, h, subStar_refl _⟩
  | val v => exact reach_sub_val hw h
  | thunk t => exact reach_sub_thunk hw h
  | inst I => exact reach_sub_inst hw h
  | frame Φ => exact reach_sub_frame hw h
  | subj => exact hx.elim
  | src => exact hx.elim
  | srcs => exact hx.elim

/-- A cell of a key that stands for a renamable object stands for that key. -/
theorem objRep_key {j : Nat} {k : Key} (hp : PathRep heap j k) {o : SObj} (ho : Renamable o)
    (h : ObjRep nodes heap j o) : o = .key k := by
  cases o with
  | key k' => exact congrArg SObj.key (Lists.pathFun h k hp)
  | val v => exact (kind_ne hp.kind (ValueRep.kind (nodes := nodes) h) (by decide)).elim
  | thunk t => exact (kind_ne hp.kind (ThunkRep.kind (nodes := nodes) h) (by decide)).elim
  | inst I => exact (kind_ne hp.kind (InstanceRep.kind (nodes := nodes) h) (by decide)).elim
  | frame Φ => exact (kind_ne hp.kind (FrameRep.kind (nodes := nodes) h) (by decide)).elim
  | subj => exact ho.elim
  | src => exact ho.elim
  | srcs => exact ho.elim

end Reach

/-! ## The cover the ledger asks of the renamer, from sub-objects -/

section Cover

variable {nodes : List ir.program.Node}

/-- **An object whose sub-objects are in the memo universe with the pair of the swap, and whose
sub-keys have at most `Kp` parts, is covered** (`ObjCover`, RoomLedgerWorld): in every well formed
heap, the cells its cell reaches are in the universe (`RenCover`) with keys at most `Kp` long
(`PathsLe`). -/
theorem objCover_of_sub {U : Univ} {Kp : Nat} {Ra Rb : Key} {x : SObj} (hx : Renamable x)
    (hU : ∀ o, SubStar x o → (s(Ra, Rb), o) ∈ U.memo)
    (hK : ∀ k, SubStar x (.key k) → k.length ≤ Kp) : ObjCover nodes U Kp Ra Rb x := by
  intro heap i hw hi
  refine ⟨fun j hj => ?_, fun j hj k hk => ?_⟩
  · obtain ⟨o, ho, hs⟩ := reach_sub hw hx hi j hj
    exact ⟨o, ho, hU o hs⟩
  · obtain ⟨o, ho, hs⟩ := reach_sub hw hx hi j hj
    have := objRep_key hk (subStar_renamable hx hs) ho
    subst this
    exact hK k hs

/-- The objects of a record that the swap renames (`RecCover`): those of its rep, its element
thunks, and the frames of its families and reads. -/
def recObjs (a : ARec) : List SObj :=
  ARep.objs a.rep ++ a.elems.map .thunk ++ (a.families ++ a.reads).map fun π => .frame π.frame

theorem renamable_recObjs {a : ARec} {x : SObj} (hx : x ∈ recObjs a) : Renamable x := by
  unfold recObjs at hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with (hx | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · unfold ARep.objs at hx
    split at hx
    · unfold AParts.objs at hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial
    · cases hx
    · unfold AParts.objs at hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> trivial
  · trivial
  · trivial

/-- **A record whose objects have their sub-objects in the memo universe with the pair of the
swap, with sub-keys of at most `Kp` parts, is covered** (`RecCover`). -/
theorem recCover_of_sub {U : Univ} {Kp : Nat} {Ra Rb : Key} {a : ARec}
    (hU : ∀ x ∈ recObjs a, ∀ o, SubStar x o → (s(Ra, Rb), o) ∈ U.memo)
    (hK : ∀ x ∈ recObjs a, ∀ k, SubStar x (.key k) → k.length ≤ Kp) :
    RecCover nodes U Kp Ra Rb a := by
  have hmem : ∀ x, x ∈ recObjs a → ObjCover nodes U Kp Ra Rb x := fun x hx =>
    objCover_of_sub (renamable_recObjs hx) (hU x hx) (hK x hx)
  refine ⟨fun x hx => hmem x ?_, fun t ht => hmem _ ?_, fun π hπ => hmem _ ?_⟩
  · unfold recObjs; simp [hx]
  · unfold recObjs; simp only [List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
  · unfold recObjs; simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨π, List.mem_append.mp hπ, rfl⟩

end Cover

/-! ## Finitely many sub-objects -/

/-- A part of an object is smaller. -/
theorem sizeOf_kids {x y : SObj} (hy : y ∈ SObj.kids x) : sizeOf y < sizeOf x := by
  unfold SObj.kids at hy
  split at hy <;> simp at hy
  · rcases hy with rfl | rfl
    · simp; omega
    · simp
  · obtain ⟨t, ht, rfl⟩ := hy
    have := List.sizeOf_lt_of_mem ht
    simp; omega
  · subst hy; simp
  · rename_i rl
    obtain ⟨I, ks, hq, hy⟩ := hy
    have h1 := List.sizeOf_lt_of_mem hq
    simp at h1
    rcases hy with rfl | rfl | ⟨v, hv, rfl⟩
    · simp; omega
    · simp; omega
    · have := List.sizeOf_lt_of_mem hv
      simp; omega
  · subst hy; simp
  · subst hy; simp
  · rcases hy with rfl | ⟨l, t, ha, rfl⟩
    · simp; omega
    · have := List.sizeOf_lt_of_mem ha
      simp at this ⊢; omega
  · subst hy; simp; omega
  · rcases hy with rfl | rfl | rfl <;> simp <;> omega

/-- **An object has finitely many sub-objects.** -/
theorem sub_finite (x : SObj) : {o | SubStar x o}.Finite := by
  induction h : sizeOf x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hsub : {o | SubStar x o} ⊆ {x} ∪ ⋃ y ∈ (SObj.kids x).toFinset, {o | SubStar y o} := by
      intro o ho
      rcases Relation.ReflTransGen.cases_head ho with rfl | ⟨y, hy, hyo⟩
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_biUnion (List.mem_toFinset.mpr hy) hyo)
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton x) ?_) hsub
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun y hy => ?_
    exact ih (sizeOf y) (h ▸ sizeOf_kids (List.mem_toFinset.mp hy)) y rfl

/-- The sub-objects of a finite set of objects. -/
noncomputable def subClo (S : Finset SObj) : Finset SObj :=
  S.biUnion fun x => (sub_finite x).toFinset

theorem mem_subClo {S : Finset SObj} {o : SObj} : o ∈ subClo S ↔ ∃ x ∈ S, SubStar x o := by
  unfold subClo
  simp

theorem subClo_closed {S : Finset SObj} {x o : SObj} (hx : x ∈ subClo S) (h : SubStar x o) :
    o ∈ subClo S := by
  obtain ⟨y, hy, hyx⟩ := mem_subClo.mp hx
  exact mem_subClo.mpr ⟨y, hy, subStar_trans hyx h⟩

/-! ## The memo universe of a root met and its count -/

/-- **The objects renamed under the swap of a root met `R`**: the sub-objects of the frames `Fr R`
of the places `canonicalize` renames at `R`, and of the objects of the records `Rs R` that
`materialize` renames back (`SwapCover`: `ObjCover` of the frame, `RecCover` of every exact record
of the canonical place). -/
noncomputable def renOb (Fr : Key → Finset Place) (Rs : Key → Finset ARec) (R : Key) :
    Finset SObj :=
  subClo ((Fr R).image fun π => SObj.frame π.frame) ∪
    subClo ((Rs R).biUnion fun a => (recObjs a).toFinset)

/-- **The frame of a place renamed at a root met is covered** by the memo universe `memoU` of
`renOb`, given that its sub-keys have at most `Kp` parts. -/
theorem objCover_renOb {nodes : List ir.program.Node} {U : Univ} {Kp : Nat} {X : Finset Key}
    {ch : Key → Key} {Fr : Key → Finset Place} {Rs : Key → Finset ARec}
    (hU : memoU X ch (renOb Fr Rs) ⊆ U.memo) {R : Key} (hR : R ∈ X) {π : Place} (hπ : π ∈ Fr R)
    (hK : ∀ k, SObj.key k ∈ renOb Fr Rs R → k.length ≤ Kp) :
    ObjCover nodes U Kp R (ch R) (.frame π.frame) := by
  have hx : SObj.frame π.frame ∈ subClo ((Fr R).image fun π => SObj.frame π.frame) :=
    mem_subClo.mpr ⟨_, Finset.mem_image.mpr ⟨π, hπ, rfl⟩, subStar_refl _⟩
  refine objCover_of_sub trivial (fun o ho => hU (mem_memoU hR ?_)) fun k hk => hK k ?_
  · exact Finset.mem_union_left _ (subClo_closed hx ho)
  · exact Finset.mem_union_left _ (subClo_closed hx hk)

/-- **A record renamed back at a root met is covered** by the memo universe `memoU` of `renOb`,
given that its sub-keys have at most `Kp` parts. -/
theorem recCover_renOb {nodes : List ir.program.Node} {U : Univ} {Kp : Nat} {X : Finset Key}
    {ch : Key → Key} {Fr : Key → Finset Place} {Rs : Key → Finset ARec}
    (hU : memoU X ch (renOb Fr Rs) ⊆ U.memo) {R : Key} (hR : R ∈ X) {a : ARec} (ha : a ∈ Rs R)
    (hK : ∀ k, SObj.key k ∈ renOb Fr Rs R → k.length ≤ Kp) :
    RecCover nodes U Kp R (ch R) a := by
  have hx : ∀ x ∈ recObjs a, x ∈ subClo ((Rs R).biUnion fun a => (recObjs a).toFinset) :=
    fun x hx => mem_subClo.mpr ⟨x, Finset.mem_biUnion.mpr ⟨a, ha, List.mem_toFinset.mpr hx⟩,
      subStar_refl _⟩
  refine recCover_of_sub (fun x hxa o ho => hU (mem_memoU hR ?_)) fun x hxa k hk => hK k ?_
  · exact Finset.mem_union_right _ (subClo_closed (hx x hxa) ho)
  · exact Finset.mem_union_right _ (subClo_closed (hx x hxa) hk)

/-- **The objects renamed under the swap of a root met are at most `3 regC dd`**, given the two
counts left: the sub-objects of the frames renamed at the root (`hFr`) and of the records renamed
back (`hRec`), at most `regC dd` each (`2 regC dd ≤ 3 regC dd`). -/
theorem renOb_card_le {Fr : Key → Finset Place} {Rs : Key → Finset ARec} {R : Key} {g : Nat}
    (hFr : (subClo ((Fr R).image fun π => SObj.frame π.frame)).card ≤ g)
    (hRec : (subClo ((Rs R).biUnion fun a => (recObjs a).toFinset)).card ≤ g) :
    (renOb Fr Rs R).card ≤ 3 * g :=
  (Finset.card_union_le _ _).trans (by omega)

/-- **The memo universe of the renamer is at most `Hren`** (`memoU_card_le_Hren` with `hOb`
discharged by `renOb_card_le`), from the two counts of the objects renamed below a root met of
`dd`: the sub-objects of the frames renamed (`hFr`) and of the records renamed back (`hRec`), at
most `regC dd` each. -/
theorem memoU_card_le_Hren_of {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}
    {r : Key → Option ReqVal} (E : Demand.Env w A L) (hch : ClassChoice w ch)
    (hreq : ReqRowsIn r L.rows) {X : Finset Key} (hX : RootsWay w A r ch X)
    (hs : ∀ R ∈ X, Sited w R) (Fr : Key → Finset Place) (Rs : Key → Finset ARec)
    (hFr : ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      (subClo ((Fr R).image fun π => SObj.frame π.frame)).card ≤ regC w.ctx.prog A L.rows dd)
    (hRec : ∀ R ∈ X, ∀ dd, w.ctx.evidence.site (zeroToOne R) = some dd →
      (subClo ((Rs R).biUnion fun a => (recObjs a).toFinset)).card ≤
        regC w.ctx.prog A L.rows dd) :
    (memoU X ch (renOb Fr Rs)).card ≤ Hren w.ctx.prog A L.rows :=
  memoU_card_le_Hren E hch hreq hX hs (renOb Fr Rs) fun R hR dd hdd =>
    renOb_card_le (hFr R hR dd hdd) (hRec R hR dd hdd)

end Lemma.Link.RoomCount
