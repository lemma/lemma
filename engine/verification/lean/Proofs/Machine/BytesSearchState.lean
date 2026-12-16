module
public import Proofs.Machine.BytesComputeReads

/-! Storage of a search, including nonuniform charges and backtracking.
The cumulative charge bounds heaps. The real tree, rather than its exponential
completion, bounds the pool, including all the siblings still to be visited. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep
open Lemma.Link.QuerySearch Lemma.Link.RoomLedger Lemma.Link.QueryWorld Lemma.Link.QueryAStep

namespace Lemma.Machine

theorem pool_le_tree {L : LoopEnv} {fs : List LFrame}
    (reach : Reach L.K fs) (len : fs.length ≤ L.D) :
    (fs.map (·.ws.length)).sum ≤ L.T := by
  rcases List.eq_nil_or_concat fs with empty | ⟨pre,f,last⟩
  · simp [empty]
  rw [List.concat_eq_append] at last
  subst fs
  obtain ⟨hr,branch,-⟩ := reachFrom_snoc_inv reach
  simp only [List.length_append,List.length_singleton] at len
  have := path_ws_le_tsize hr (h := L.D) (by omega) branch
  simp only [LoopEnv.T,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil]
  exact (Nat.le_succ _).trans this

structure ChoiceBuffers (c : eval.query.astep.Choices) : Prop where
  places : VecFits c.places.val.length placeBytes
  starts : VecFits c.starts.val.length idBytes
  ends : VecFits c.ends.val.length idBytes
  taken : VecFits c.taken.val.length idBytes
  pool : VecFits c.pool.val.length outcomeBytes

/-- The two marks survive pops. The accumulator, the memo and the heap
are bounded even at the last, non-searching iteration. -/
structure SearchBuffers (L : LoopEnv) (st : LState) : Prop where
  heap : PrefixBytes st.1
  cells : st.1.cells.val.length ≤ 2^55
  cellBudget : 96 * st.1.cells.val.length ≤ 2^61
  entries : VecFits st.2.2.1.entries.val.length entryBytes
  slots : VecFits st.2.2.1.slots.val.length slotBytes
  entryMark : VecFits (L.fixedR.length + L.D) entryBytes
  slotMark : VecFits (max 16 (4 * (L.fixedR.length + L.D))) slotBytes
  frameMark : VecFits L.D placeBytes
  poolMark : VecFits L.T outcomeBytes
  choices : st.2.2.2.2.2.2.2 = true → ChoiceBuffers st.2.2.2.1
  gathered : RepRoom st.2.2.2.2.1.rep
  reads : SeenRoom st.2.2.2.2.1.reads st.2.2.2.2.1.seen
  missing : SeenRoom st.2.2.2.2.2.1 st.2.2.2.2.2.2.1

theorem searchAccBytes {L : LoopEnv} {heap n V g missing seen}
    (h : AccAt L.nodes heap L.K L.lim L.Cr n V g missing seen)
    (reach : ∀ fs, V fs → Reach L.K fs) (dom : DoneDom L)
    (fixed : L.fixedL.length + L.D ≤ 2 ^ 56)
    (cells : heap.cells.val.length ≤ 2 ^ 56) (visits : n ≤ 2 ^ 56) :
    RepRoom g.rep ∧ SeenRoom g.reads g.seen ∧ SeenRoom missing seen := by
  obtain ⟨a,rs,any,ms,hg,-,read,-,hm,-,-,-,count⟩ := h
  have sub : rs ⊆ L.fixedL.map (·.place) ++ L.ps := by
    intro ρ mem
    obtain ⟨fs,qs,o,hv,hk,-,hq⟩ := (read ρ).mp mem
    exact dom fs qs o (reach fs hv) hk ρ hq
  have len := hg.2.1.2.1.length_le_of_subset sub
  simp only [List.length_append,List.length_map] at len
  exact ⟨repRoom_of_rep hg.1 cells,seenRoom hg.2.1 (len.trans fixed),seenRoom hm (count.trans visits)⟩

/-- Uniform, deferred root and unary charges all pay for every visit.
The caller can use the tighter cumulative cost even if the temporary
uniform limit in LoopHyp would be too large for a physical allocation. -/
def SearchSchedule (L : LoopEnv) (paid : Nat → Nat) : Prop :=
  paid = uniformCharge L ∨ paid = afterRootCharge L ∨ ∃ extra, paid = unaryPaid L.T extra

theorem SearchSchedule.bounds {L : LoopEnv} {paid : Nat → Nat} (schedule : SearchSchedule L paid) :
    Monotone paid ∧ L.T ≤ paid L.T := by
  rcases schedule with rfl | rfl | ⟨k,rfl⟩
  · exact ⟨fun _ _ h => Nat.mul_le_mul_right _ h, Nat.le_mul_of_pos_right _ (by omega)⟩
  · unfold afterRootCharge
    exact ⟨fun i j h => Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_le_mul_right _ h),by omega⟩
  · unfold unaryPaid
    exact ⟨fun i j h => by dsimp only; split_ifs <;> omega,by omega⟩

variable {P : Program} {A : Annotations} {N : Nat} {L : LoopEnv} {paid : Nat → Nat}

theorem searchBuffersAt {cap : Nat} (hc : cap * bCell ≤ roomCap)
    (fits : VecFits cap keyedIndexBytes)
    (state : LState) (inv : LoopInvAt L paid state) (mono : Monotone paid)
    (tree : L.T ≤ 2 ^ 56)
    (wit : WitBound L) (dom : DoneDom L)
    (fixed : L.fixedR.length ≤ 1) (fixed' : L.fixedL.length ≤ 1)
    (places : L.ps.length ≤ 2^55)
    (budget : L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤ cap) :
    SearchBuffers L state := by
  obtain ⟨heap,depths,memo,choices,g,missing,seen,searching⟩ := state
  obtain ⟨-,wf,small,-,live,final,mark⟩ := inv
  have limit (i : Nat) (hi : i ≤ L.T) (grow : Grow L.nodes L.Ob (paid i) L.heap0 heap) :
      heap.cells.val.length ≤ cap :=
    (grow_len_unheld (grow_mono_c grow (mono hi))).trans budget
  have size : heap.cells.val.length ≤ cap := by
    cases searching with
    | false => exact limit _ le_rfl (final rfl).2
    | true =>
      obtain ⟨fs,gs,h,-,grow⟩ := live rfl
      exact limit _ (live_facts wit h).2.2.2.2.1.2.1.le grow
  have bytes := prefixBytes wf small (VecFits.mono fits size le_rfl)
  have hd : L.D = L.ps.length := rfl
  unfold bCell roomCap at hc
  have count : L.fixedR.length + L.D ≤ 2 ^ 56 := by omega
  have count' : L.fixedL.length + L.D ≤ 2 ^ 56 := by omega
  have acc : RepRoom g.rep ∧ SeenRoom g.reads g.seen ∧ SeenRoom missing seen := by
    cases searching with
    | false =>
      exact searchAccBytes (L := L) (final rfl).1 (fun _ h => h.1) dom count'
        (cells_le_of_bytes bytes.heap) tree
    | true =>
      obtain ⟨fs,gs,h,acc,-⟩ := live rfl
      exact searchAccBytes (L := L) acc (fun _ h => h.1) dom count' (cells_le_of_bytes bytes.heap)
        ((live_facts wit h).2.2.2.2.1.2.1.le.trans tree)
  obtain ⟨high,entries,slots⟩ := mark.bytes count
  have frames : VecFits L.D placeBytes := VecFits.mono high (by omega) (by decide)
  have pool : VecFits L.T outcomeBytes := by unfold VecFits outcomeBytes isizeMax; omega
  refine ⟨bytes,by dsimp only; omega,by dsimp only; omega,entries,slots,high,Lemma.Bytes.vecFits_slots le_rfl count,frames,pool,?_,
    acc.1,acc.2.1,acc.2.2⟩
  intro running
  obtain ⟨fs,gs,h,-,-⟩ := live running
  have len := (live_facts wit h).1.1
  obtain ⟨⟨pl,cf,s,e,t,-⟩,-,fr,reach,-⟩ := h
  refine ⟨VecFits.mono frames (by rw [pl,List.length_map]; exact len) le_rfl,
    VecFits.mono frames (s.le.trans len) (by decide),VecFits.mono frames (e.le.trans len) (by decide),
    VecFits.mono frames (t.le.trans len) (by decide),VecFits.mono pool ?_ le_rfl⟩
  rw [cf,flatten_len_eq fr]
  exact pool_le_tree reach (fr.length_eq.symm.le.trans len)

theorem searchBuffersBound (plan : P.queryRoom A N ≤ roomCap)
    (state : LState) (inv : LoopInvAt L paid state) (mono : Monotone paid)
    (tree : L.T ≤ 2 ^ 56)
    (wit : WitBound L) (dom : DoneDom L)
    (fixed : L.fixedR.length ≤ 1) (fixed' : L.fixedL.length ≤ 1)
    (places : L.ps.length ≤ Pid P A N)
    (budget : L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤ Hcells P A N) :
    SearchBuffers L state := by
  obtain ⟨hc,-,hp,-⟩ := RoomCount.queryRoom_terms P A N
  refine searchBuffersAt (hc.trans plan) (ledgerIndexFits plan) state inv mono tree wit dom
    fixed fixed' ?_ budget
  simp only [bRecord,roomCap] at hp plan
  omega

theorem searchBuffers (plan : P.queryRoom A N ≤ roomCap)
    (state : LState) (inv : LoopInvAt L paid state) (schedule : SearchSchedule L paid)
    (wit : WitBound L) (dom : DoneDom L)
    (fixed : L.fixedR.length ≤ 1) (fixed' : L.fixedL.length ≤ 1)
    (places : L.ps.length ≤ Pid P A N)
    (budget : L.heap0.cells.val.length + paid L.T + unheld L.nodes L.heap0 L.Ob ≤ Hcells P A N) :
    SearchBuffers L state := by
  obtain ⟨mono,visits⟩ := schedule.bounds
  have := (RoomCount.queryRoom_terms P A N).1
  simp only [bCell,roomCap] at this plan
  exact searchBuffersBound plan state inv mono (by omega) wit dom fixed fixed' places budget

end Lemma.Machine
