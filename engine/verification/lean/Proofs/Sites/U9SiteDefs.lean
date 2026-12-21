module
public import Proofs.Sites.U8AppAgree
public import Proofs.Plan.Queue
import all Aeneas.Data.List.List

/-! `graph::site_definitions`: the walk with a queue from the root along the edges of `site_edges`
marks exactly the definitions that the root reaches along them (`site_definitions_spec`). With the
edges of `site_edges_spec` these are the site definitions (`Hnf.SiteDef`, `siteDef_iff_reach`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.TableSpec Lemma.Link.Encode Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-- An edge of the Rust from `d` to `f`. -/
def REdge (E : List (alloc.vec.Vec (eval.heap.Seg × Usize))) (d f : Nat) : Prop :=
  ∃ v, E[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f

abbrev SiteRows := List (alloc.vec.Vec (eval.heap.Seg × Usize))

/-- The scan cursor separates fully processed definitions from the ones
still queued. A target outside the program has no outgoing edges. -/
def SiteQueue (edges : SiteRows) (root : Nat) (marks : alloc.vec.Vec Bool)
    (queue : alloc.vec.Vec Usize) (next : Nat) : Prop :=
  AcInv edges.length marks queue ∧ next ≤ queue.val.length ∧
  (root < edges.length → root ∈ queue.val.map (·.val)) ∧
  (∀ x ∈ queue.val.map (·.val), Relation.ReflTransGen (REdge edges) root x) ∧
  ∀ i, i < next → ∀ x, (queue.val.map (·.val))[i]? = some x →
    ∀ y, REdge edges x y → y < edges.length → y ∈ queue.val.map (·.val)

theorem SiteQueue.finish {edges : SiteRows} {root next : Nat}
    {marks : alloc.vec.Vec Bool} {queue : alloc.vec.Vec Usize}
    (inv : SiteQueue edges root marks queue next) (done : queue.val.length ≤ next) :
    marks.val.length = edges.length ∧ ∀ x < edges.length,
      (marks.val[x]? = some true ↔ Relation.ReflTransGen (REdge edges) root x) := by
  obtain ⟨index,_,start,sound,closed⟩ := inv
  refine ⟨index.1,fun x valid => (index.2.2.2 x valid).trans ⟨sound x,?_⟩⟩
  intro path
  induction path with
  | refl => exact start valid
  | @tail y z _ edge ih =>
    have inside : y < edges.length := by
      obtain ⟨v,get,_⟩ := edge
      exact (List.getElem?_eq_some_iff.mp get).1
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp (ih inside)
    have lt := (List.getElem?_eq_some_iff.mp get).1
    rw [List.length_map] at lt
    exact closed i (by omega) y get z edge valid

theorem SiteQueue.advance {edges : SiteRows} {root next d : Nat}
    {marks updated : alloc.vec.Vec Bool} {queue after : alloc.vec.Vec Usize}
    (inv : SiteQueue edges root marks queue next)
    (current : (queue.val.map (·.val))[next]? = some d)
    (index : AcInv edges.length updated after)
    (kept : queue.val.map (·.val) <+: after.val.map (·.val))
    (complete : ∀ y, REdge edges d y → y < edges.length → y ∈ after.val.map (·.val))
    (added : ∀ y ∈ after.val.map (·.val), y ∈ queue.val.map (·.val) ∨ REdge edges d y) :
    SiteQueue edges root updated after (next+1) := by
  obtain ⟨_,_,start,sound,closed⟩ := inv
  have active := (List.getElem?_eq_some_iff.mp current).1
  have size := kept.length_le
  rw [List.length_map] at size
  refine ⟨index,by rw [List.length_map] at active size; omega,
    fun valid => kept.subset (start valid),?_,?_⟩
  · intro y hy
    rcases added y hy with h | h
    · exact sound y h
    · exact (sound d (List.mem_of_getElem? current)).tail h
  · intro i lt x get y edge valid
    have old : (queue.val.map (·.val))[i]? = some x := by
      obtain ⟨tail,eq⟩ := kept
      rwa [← eq,List.getElem?_append_left (by omega)] at get
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with earlier | eq
    · exact kept.subset (closed i earlier x old y edge valid)
    · rw [eq,current] at old
      cases old
      exact complete y edge valid

open eval.query.graph

theorem mark_empty (n : Usize) (marks : alloc.vec.Vec Bool)
    (initial : marks.val = List.replicate marks.val.length false)
    (small : marks.val.length ≤ n.val) :
    mark_sites_loop0 marks n ⦃ r => r.val = List.replicate n.val false ⦄ := by
  unfold mark_sites_loop0
  apply loop.spec_decr_nat (measure := fun m => n.val - m.val.length)
    (inv := fun m => m.val = List.replicate m.val.length false ∧ m.val.length ≤ n.val)
  · rintro m ⟨eq,le⟩
    unfold mark_sites_loop0.body
    by_cases active : alloc.vec.Vec.len m < n
    · simp only [active,↓reduceIte]
      step as ⟨v,push⟩
      have lt : m.val.length < n.val := by simpa only [UScalar.lt_equiv,alloc.vec.Vec.len_val] using active
      rw [push,List.length_append,List.length_singleton,List.replicate_succ']
      exact ⟨by rw [← eq],by omega,by omega⟩
    · have h : m.val.length = n.val := by
        simp only [UScalar.lt_equiv,alloc.vec.Vec.len_val,alloc.vec.Vec.length] at active
        omega
      simp only [active,↓reduceIte,spec_ok]
      rwa [← h]
  · exact ⟨initial,small⟩

theorem site_row {edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize))}
    {n d : Usize} (hn : edges.val.length = n.val)
    {row : alloc.vec.Vec (eval.heap.Seg × Usize)} (get : edges.val[d.val]? = some row)
    (queue : alloc.vec.Vec Usize) (marks : alloc.vec.Vec Bool)
    (inv : AcInv edges.val.length marks queue) :
    mark_sites_loop1_loop0 edges queue marks n d 0#usize ⦃ r =>
      AcInv edges.val.length r.2 r.1 ∧ queue.val.map (·.val) <+: r.1.val.map (·.val) ∧
      (∀ y, REdge edges.val d.val y → y < edges.val.length → y ∈ r.1.val.map (·.val)) ∧
      ∀ y ∈ r.1.val.map (·.val), y ∈ queue.val.map (·.val) ∨ REdge edges.val d.val y ⦄ := by
  unfold mark_sites_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun s => row.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ row.val.length ∧ AcInv edges.val.length s.2.1 s.1 ∧
      queue.val.map (·.val) <+: s.1.val.map (·.val) ∧
      (∀ edge ∈ row.val.take s.2.2.val, edge.2.val < edges.val.length →
        edge.2.val ∈ s.1.val.map (·.val)) ∧
      ∀ y ∈ s.1.val.map (·.val), y ∈ queue.val.map (·.val) ∨ REdge edges.val d.val y)
  · rintro ⟨q,m,i⟩ ⟨le,index,kept,seen,origin⟩
    dsimp only at le index kept seen origin ⊢
    unfold mark_sites_loop1_loop0.body
    rw [slice_at d get,bind_ok]
    by_cases active : i < alloc.vec.Vec.len row
    · have lt := (vec_len_lt row i).mp active
      obtain ⟨⟨seg,y⟩,atY⟩ : ∃ z, row.val[i.val]? = some z := ⟨_,List.getElem?_eq_getElem lt⟩
      simp only [active,↓reduceIte,vec_index_ok atY,bind_ok]
      have take : row.val.take (i.val+1) = row.val.take i.val ++ [(seg,y)] := by
        rw [List.take_add_one,atY]; rfl
      have reuse (present : y.val < edges.val.length → y.val ∈ q.val.map (·.val)) :
          ∀ edge ∈ row.val.take (i.val+1), edge.2.val < edges.val.length →
            edge.2.val ∈ q.val.map (·.val) := by
        rw [take]
        intro edge mem valid
        rcases List.mem_append.mp mem with old | new
        · exact seen edge old valid
        · cases List.mem_singleton.mp new
          exact present valid
      by_cases good : y < n
      · have valid : y.val < edges.val.length := by rw [hn]; exact good
        obtain ⟨b,hb⟩ : ∃ b, m.val[y.val]? = some b :=
          ⟨_,List.getElem?_eq_getElem (by rw [index.1]; exact valid)⟩
        simp only [good,↓reduceIte,vec_index_ok hb,bind_ok,uncurry]
        cases b with
        | true =>
          simp only [↓reduceIte,bind_ok,uncurry]
          step as ⟨j,hj⟩
          simp only [hj]
          exact ⟨by omega,index,kept,reuse (fun _ => (index.2.2.2 y.val valid).mp hb),origin,by omega⟩
        | false =>
          have room := lt_of_lt_of_le (index.room valid hb) edges.property
          simp only [Bool.false_eq_true,↓reduceIte,alloc.vec.Vec.index_mut_slice_index,
            vec_idx_mut y hb,bind_ok,uncurry]
          step as ⟨q',push⟩
          step as ⟨j,hj⟩
          simp only [hj]
          refine ⟨by omega,index.enqueue valid hb push,?_,?_,?_,by omega⟩
          · rw [push,List.map_append]
            exact kept.trans (List.prefix_append _ _)
          · rw [take,push,List.map_append]
            intro edge mem inside
            rcases List.mem_append.mp mem with old | new
            · exact List.mem_append_left _ (seen edge old inside)
            · cases List.mem_singleton.mp new
              simp
          · intro z hz
            rw [push,List.map_append] at hz
            rcases List.mem_append.mp hz with old | new
            · exact origin z old
            · simp only [List.map_singleton,List.mem_singleton] at new
              exact .inr ⟨row,get,(seg,y),List.mem_of_getElem? atY,new.symm⟩
      · simp only [good,↓reduceIte,bind_ok,uncurry]
        step as ⟨j,hj⟩
        simp only [hj]
        exact ⟨by omega,index,kept,reuse (fun h => False.elim (good (by rwa [hn] at h))),origin,by omega⟩
    · have eq : i.val = row.val.length := by
        have := mt (vec_len_lt row i).mpr active
        omega
      rw [eq,List.take_length] at seen
      simp only [active,↓reduceIte,spec_ok]
      refine ⟨index,kept,?_,origin⟩
      rintro y ⟨v,hv,edge,mem,rfl⟩ valid
      rw [get] at hv
      cases hv
      exact seen edge mem valid
  · exact ⟨by simp,inv,List.prefix_refl _,by simp,fun _ h => .inl h⟩

theorem site_queue_scan {edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize))}
    {n : Usize} (hn : edges.val.length = n.val) {root : Nat}
    (queue : alloc.vec.Vec Usize) (marks : alloc.vec.Vec Bool) (next : Usize)
    (inv : SiteQueue edges.val root marks queue next.val) :
    mark_sites_loop1 edges queue marks n next ⦃ r =>
      r.val.length = edges.val.length ∧ ∀ x < edges.val.length,
        (r.val[x]? = some true ↔ Relation.ReflTransGen (REdge edges.val) root x) ⦄ := by
  unfold mark_sites_loop1
  apply loop.spec_decr_nat (measure := fun s => edges.val.length - s.2.2.val)
    (inv := fun s => SiteQueue edges.val root s.2.1 s.1 s.2.2.val)
  · rintro ⟨q,m,i⟩ current
    dsimp only at current ⊢
    unfold mark_sites_loop1.body
    by_cases active : i < alloc.vec.Vec.len q
    · have lt := (vec_len_lt q i).mp active
      obtain ⟨d,get⟩ : ∃ d, q.val[i.val]? = some d := ⟨_,List.getElem?_eq_getElem lt⟩
      have valid := current.1.2.1 d (List.mem_of_getElem? get)
      have found := List.getElem?_eq_getElem valid
      simp only [active,↓reduceIte,vec_index_ok get,bind_ok]
      step with site_row hn found q m current.1 as ⟨q',m',index,kept,all,added⟩
      step as ⟨j,hj⟩
      have size := ac_stack_len current.1
      simp only [hj]
      exact ⟨current.advance (by simp [get]) index kept all added,by omega⟩
    · simp only [active,↓reduceIte,spec_ok]
      exact current.finish (Nat.le_of_not_gt (mt (vec_len_lt q i).mpr active))
  · exact inv

theorem mark_sites_spec (ctx : eval.context.Ctx)
    (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (length : edges.val.length = ctx.program.definitions.val.length) :
    mark_sites ctx edges (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ r =>
      r.val.length = edges.val.length ∧ ∀ x < edges.val.length,
        (r.val[x]? = some true ↔ Relation.ReflTransGen (REdge edges.val) ctx.program.root.val x) ⦄ := by
  unfold mark_sites
  let n := alloc.vec.Vec.len ctx.program.definitions
  have hn : edges.val.length = n.val := by rw [alloc.vec.Vec.len_val]; exact length
  step with mark_empty n (alloc.vec.Vec.new _) (by rfl) (by simp) as ⟨m,eq⟩
  have index : AcInv edges.val.length m (alloc.vec.Vec.new _) := by
    refine ⟨by simp [eq,length],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],?_⟩
    intro x hx
    simp [eq,alloc.vec.Vec.new,show x < ctx.program.definitions.val.length by omega]
  by_cases valid : ctx.program.root < alloc.vec.Vec.len ctx.program.definitions
  · have fit : ctx.program.root.val < edges.val.length := by rw [hn]; exact valid
    have old : m.val[ctx.program.root.val]? = some false := by
      simp [eq,show ctx.program.root.val < ctx.program.definitions.val.length by omega]
    simp only [valid,↓reduceIte,vec_idx_mut _ old,bind_ok,uncurry]
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) ctx.program.root (by simp; scalar_tac) as ⟨q,push⟩
    apply site_queue_scan hn
    refine ⟨index.enqueue fit old push,by simp,?_,?_,by simp⟩
    · simp [push,alloc.vec.Vec.new]
    · intro x hx
      simp [push,alloc.vec.Vec.new] at hx
      rw [hx]
  · have outside : ¬ ctx.program.root.val < edges.val.length := by rwa [hn]
    simp only [valid,↓reduceIte,bind_ok,uncurry]
    apply site_queue_scan hn
    exact ⟨index,by simp,fun h => (outside h).elim,by simp [alloc.vec.Vec.new],by simp⟩

/-- An edge of `site_edges` is a site edge. -/
theorem edgeOk_siteEdge {P : Program} {A : Annotations} {d : Nat} {x : eval.heap.Seg × Usize}
    (h : EdgeOk P A d x) : SiteEdge P A d x.2.val := by
  rcases h with ⟨nm, -, l, args, h⟩ | ⟨lab, D, m, -, hD, hm, hg, ht⟩
  · exact Or.inl ⟨nm.val, l, args, h⟩
  · exact Or.inr ⟨D, lab.val, m, hD, hm, hg, ht⟩

/-- `site_definitions` marks the site definitions (`Hnf.SiteDef`), given the edges that
`site_edges_spec` says. -/
theorem site_definitions_spec (ctx : eval.context.Ctx) (P : Program) (A : Annotations)
    (edges : Slice (alloc.vec.Vec (eval.heap.Seg × Usize)))
    (hn : ctx.program.definitions.val.length = P.definitions.length)
    (hroot : ctx.program.root.val = P.root)
    (hlen : edges.val.length = P.definitions.length)
    (hok : ∀ d v, edges.val[d]? = some v → ∀ x ∈ v.val, EdgeOk P A d x)
    (hall : ∀ d f, SiteEdge P A d f → ∃ v, edges.val[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f) :
    eval.query.graph.site_definitions ctx edges ⦃ s =>
      s.val.length = P.definitions.length ∧
      ∀ dd < P.definitions.length, (s.val[dd]? = some true ↔ SiteDef P A dd) ⦄ := by
  have heq : ∀ a b, REdge edges.val a b ↔ SiteEdge P A a b := by
    intro a b
    constructor
    · rintro ⟨v, hv, x, hx, rfl⟩
      exact edgeOk_siteEdge (hok a v hv x hx)
    · intro h
      exact hall a b h
  have hreach : ∀ dd, Relation.ReflTransGen (REdge edges.val) P.root dd ↔
      Relation.ReflTransGen (SiteEdge P A) P.root dd := by
    intro dd
    constructor
    · exact Relation.ReflTransGen.mono (fun a b h => (heq a b).mp h) P.root dd
    · exact Relation.ReflTransGen.mono (fun a b h => (heq a b).mpr h) P.root dd
  unfold eval.query.graph.site_definitions
  refine spec_mono (mark_sites_spec ctx edges (hlen.trans hn.symm)) ?_
  rintro s ⟨len,marked⟩
  rw [hroot,hlen] at marked
  refine ⟨len.trans hlen,fun dd valid => ?_⟩
  rw [marked dd valid,hreach,siteDef_iff_reach]

end Lemma.Link.RoomUnit
