module
public import Proofs.Query.JunctionLoop
public import Proofs.Query.RustLists1Junction

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place word entry : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {g : Gathered}
    {a : ARep} {rs : List Place} {any : Bool}

theorem StrictHost.junction_results {state : M} {prior : List Event} {g : Gathered}
    (b : StrictHost host m live) (merge : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h)
    {ps : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) ps.val paths)
    {reps : Slice query.table.Rep} {sc : List Place} {R : Place → ARec}
    (hr : List.Forall₂ (RepRep nodes h) reps.val (sc.map fun ρ => (R ρ).rep))
    {w : Late.World} (he : ∀ ρ ∈ sc, Late.ARec.Rep w ρ (R ρ))
    {n : Usize} (hm : n.val ≤ sc.length) (hl : sc.length ≤ paths.length)
    (hg : GatheredRep nodes h g a rs any)
    {T : Outcome → Prop} (ha : Exact (Clo T) a)
    (room : h.cells.val.length + 3 ≤ Usize.max) (space : a.size ≤ bound)
    (few : rs.length + paths.length ≤ bound)
    (enough : bound + 2 ≤ Usize.max) (items : 65536 * 4 < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 2) * 96 < 2 ^ (m.bits - 1))
    (copies : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (absorb : Bool) :
    JunctionRun m live prior
      (lists.junction_results (Lemma.eval.cells.OperandBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket outcome.Place host)
        h ps reps n absorb g state)
      (lists.junction_results directBool directIds directJPlace h ps reps n absorb g ()) := by
  have length : (Slice.len ps).val = paths.length := (Slice.len_val ps).trans positions.length_eq
  have eq : decide (n = Slice.len ps) = decide (n.val = paths.length) := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,← length]
    constructor <;> intro hx <;> scalar_tac
  unfold lists.junction_results
  dsimp only
  rw [eq]
  refine b.junction_loop (any := any) merge slots width here paid hn hw positions hr he (Nat.zero_le _)
    hm hl ?_ ha room space few enough items cells copies bytes (JunctionFlags.start _ _ _ _ _ _)
  simpa [readsAdd] using hg

open QueryDecide WorldEnsure

variable {stride : Usize} {look : Look} {seen : List Place} {R : Place → ARec}

theorem StrictHost.checked_junction (b : StrictHost host m live)
    (merge : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (reps : SlotsAt query.table.Rep host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    {w : Late.World} (he : ∀ ρ ∈ seen, Late.ARec.Rep w ρ (R ρ))
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    {list : Option outcome.Place} {lam : Option Place} (hl : OptPlaceRep nodes h list lam)
    {ps : Slice outcome.Place} {paths : List Place}
    (positions : List.Forall₂ (PlaceRep nodes h) ps.val paths)
    (hg : GatheredRep nodes h g a rs any)
    {T : Outcome → Prop} (ha : Exact (Clo T) a)
    (room : h.cells.val.length + paths.length + 3 ≤ Usize.max) (space : a.size ≤ bound)
    (few : rs.length + paths.length + 1 ≤ bound)
    (enough : bound + 2 ≤ Usize.max) (items : 65536 * 4 < 2 ^ (m.bits - 1))
    (cells : (h.cells.val.length + 2) * 96 < 2 ^ (m.bits - 1))
    (copies : (bound + 1) * 96 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (payload : ps.val.length * stride.val < 2 ^ (m.bits - 1)) (absorb : Bool) :
    lists.try_junction (Lemma.eval.cells.OperandBuffer.Blanket host)
        (table.IndexBuffer.Blanket host) (plan.typing.Slot.Blanket query.table.Rep host)
        (plan.typing.Slot.Blanket outcome.Place host) h look list ps absorb g state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          Lemma.Link.QueryLists.directJunction h look list ps absorb g = ok (r.1,r.2.1,r.2.2.1) ∧
          (∀ e, r.1 = .Err e → r.2.1 = h ∧ r.2.2.1 = g ∧ ∃ q k π, e = .Need q ∧
            (jScan absorb R paths)[k]? = some π ∧ π ∉ seen ∧
            (∀ ρ ∈ (jScan absorb R paths).take k, ρ ∈ seen) ∧ ps.val[k]? = some q) ∧
          ∀ u, r.1 = .Ok u → (∀ ρ ∈ jScan absorb R paths, ρ ∈ seen) ∧
            JTail nodes h w absorb R paths lam a rs any T r.2.1 r.2.2.1) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  have size := fun ρ hp => Nat.le_trans (Nat.add_le_add_right (count ρ hp) 2) enough
  have spec := junction_spec (look := look) hn hw given he size hl positions absorb hg ha
    room (by omega) (by omega)
  obtain ⟨xs,ax,s,run⟩ := merge.predicate_prefix reps width here paid hn hw given count enough
    copies (by omega) positions payload (alloc.vec.Vec.new query.table.Rep) true (some absorb)
  simp only [predicatePrefix] at run
  unfold Lemma.Link.QueryLists.directJunction at spec ⊢
  unfold lists.try_junction lists.junction_operands at spec ⊢
  rcases run with ⟨dst,write,active,granted,ordinary⟩ | ⟨reason,write,stop⟩
  case inr =>
    obtain ⟨refused,witness⟩ := stop.denied paid ax
    simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact ⟨_,ax,.inr ⟨reason,rfl,stop,refused,witness⟩⟩
  have operands := junction_operands_spec (look := look) hn hw given size positions absorb (by omega)
  unfold lists.junction_operands at operands
  rw [ordinary,spec_ok] at operands
  cases dst with
  | Err reason =>
    simp only [write,ordinary,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,
      spec_ok] at spec ⊢
    exact ⟨_,ax,.inl ⟨active,granted,trivial,spec⟩⟩
  | Ok out =>
    obtain ⟨available,hr⟩ := operands.2 out rfl
    have hrs : List.Forall₂ (RepRep nodes h) (alloc.vec.Vec.deref out).val
        ((jScan absorb R paths).map fun ρ => (R ρ).rep) := by rw [deref_val]; exact hr
    obtain ⟨n,read,reads⟩ := spec_imp_exists (junction_reads_spec absorb _ hrs)
    have len := positions.length_eq
    have full : core.slice.Slice.is_empty ps = ok (decide (paths.length = 0)) := by
      simp [core.slice.Slice.is_empty,← len]
    simp only [write,ordinary,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      read,full] at spec ⊢
    by_cases zero : 0 < paths.length ∧ n.val = 0
    · have ne : paths.length ≠ 0 := by omega
      have empty : n = 0#usize := by scalar_tac
      simp only [ne,decide_false,Bool.false_eq_true,empty,↓reduceIte,uncurry,bind_ok,spec_ok] at spec ⊢
      exact ⟨_,ax,.inl ⟨active,granted,trivial,spec⟩⟩
    have skip : paths.length ≠ 0 → n ≠ 0#usize := by
      rintro ne rfl
      exact zero ⟨by omega,rfl⟩
    have endAt := junctionReads_le (b := absorb) ((jScan absorb R paths).map fun ρ => (R ρ).rep)
    rw [← reads,List.length_map] at endAt
    have tail := fun {state' : M} {prior' : List Event} {g' : Gathered} {rs' : List Place}
        (act : live state' prior') (pass : Passed m prior')
        (rep : GatheredRep nodes h g' a rs' any) (le : rs'.length + paths.length ≤ bound) =>
      b.junction_results merge slots width act pass hn hw positions hrs
        (fun ρ hx => he ρ (available ρ hx)) endAt (jScan_length_le absorb R paths)
        rep ha (by omega) space le enough items cells copies bytes absorb
    have proceed {α : Type} (x y : α) :
        (if decide (paths.length = 0) = true then x else if n = 0#usize then y else x) = x := by
      by_cases e : paths.length = 0
      · simp [e]
      · simp [e,skip e]
    simp only [proceed] at spec ⊢
    cases list <;> cases lam <;> simp only [OptPlaceRep] at hl
    · obtain ⟨ys,ay,t,result⟩ := tail active granted hg (by omega)
      rcases result with ⟨h1,g1,finish,still,allowed,direct⟩ | ⟨why,h1,g1,finish,stop⟩
      · simp only [finish,direct,uncurry,bind_ok,lists.allocated,spec_ok] at spec ⊢
        refine ⟨_,ax.append ay,.inl ?_⟩
        rw [← List.append_assoc]
        exact ⟨still,allowed,trivial,spec⟩
      · obtain ⟨refused,witness⟩ := (show GrowthStop m (prior ++ (xs ++ ys)) why by
          rwa [← List.append_assoc]).denied paid (ax.append ay)
        simp only [finish,uncurry,bind_ok,lists.allocated,spec_ok]
        refine ⟨_,ax.append ay,.inr ⟨why,rfl,?_,refused,witness⟩⟩
        rwa [← List.append_assoc]
    · obtain ⟨ys,ay,t,result⟩ := merge.gather_read slots width active granted hn hw hg hl
        (by omega) enough copies (by omega) bytes
      rcases result with ⟨dst,first,still,allowed,direct⟩ | ⟨why,dst,first,stop⟩
      case inr =>
        obtain ⟨refused,witness⟩ := (show GrowthStop m (prior ++ (xs ++ ys)) why by
          rwa [← List.append_assoc]).denied paid (ax.append ay)
        simp only [first,uncurry,bind_ok,lists.allocated,
          from_halt,spec_ok]
        refine ⟨_,ax.append ay,.inr ⟨why,rfl,?_,refused,witness⟩⟩
        rwa [← List.append_assoc]
      have readSpec := gathered_read_spec hn hw hg hl (by omega)
      rw [direct,spec_ok] at readSpec
      obtain ⟨zs,az,u,result⟩ := tail still allowed readSpec.1 (by
        split
        · omega
        · rw [List.length_append,List.length_singleton]; omega)
      simp only [first,direct_read,direct,uncurry,bind_ok,lists.allocated] at spec ⊢
      rcases result with ⟨h1,g1,finish,okNext,passNext,done⟩ | ⟨why,h1,g1,finish,stop⟩
      · simp only [finish,done,uncurry,bind_ok,spec_ok] at spec ⊢
        refine ⟨_,(ax.append ay).append az,.inl ?_⟩
        rw [← List.append_assoc,← List.append_assoc]
        exact ⟨okNext,passNext,trivial,spec⟩
      · obtain ⟨refused,witness⟩ := (show GrowthStop m (prior ++ ((xs ++ ys) ++ zs)) why by
          rwa [← List.append_assoc,← List.append_assoc]).denied paid ((ax.append ay).append az)
        simp only [finish,uncurry,bind_ok,spec_ok]
        refine ⟨_,(ax.append ay).append az,.inr ⟨why,rfl,?_,refused,witness⟩⟩
        rwa [← List.append_assoc,← List.append_assoc]

end Lemma.Ir.Execution
