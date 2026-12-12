module
public import Proofs.Machine.BytesGraphPaths

/-! A common high water bound for the graph builders, before pruning. -/

@[expose] public section

namespace Lemma.Machine

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Ir.QueryFinitePattern Lemma.Link Lemma.Link.QueryTop Lemma.Link.RoomCount
  Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.Link.QueryMust Lemma.Link.QueryClose
  Lemma.Link.RoomLedger Lemma.Link.QueryWorld Lemma.Link.RoomUnit

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx}
  {W heap ps T M a kind} (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es)
  (he : e ∈ es)
  (inv : CloseInvL nodes Λ ctx (c.widening A L) true e.place ctx.request.values.val kind W heap ps T M a)
  (sem : ClosedSem (c.widening A L) a e.place kind)

include hs ht he inv sem

/-- Only rows on the way to a table with a size can occur in an emitted
key. The planner therefore charges their depth in the unit allowance. -/
theorem emittedLength {k} (hk : k ∈ emittedPool c L a) : k.length ≤ 2 ^ 19 := by
  obtain ⟨g,hg,D,m,rv,hd,hm,-,shape,row,depth⟩ := (Finset.mem_filter.mp hk).2
  obtain ⟨dim,hdim,n,fs,sh,hr⟩ := rowKey_amount row shape
  cases hr with
  | @amount n fs f q rest l j hf path =>
    obtain ⟨dd,Du,ee,site,hDu,sz⟩ := RoomCount.shape_names_site sh (.amount hf)
    have rows := size_tables sz
    have total : (Du.tables.map (·.rows.length)).sum ≤ U c.prog :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hDu))
    have ag : AmountGiven c.prog := ⟨rows.trans_le total,D,List.mem_of_getElem? hd,m,
      List.mem_of_find?_eq_some hm, terminal_given_decl hs ht he inv sem hg hd hm, by simp [hdim]⟩
    have site' := (Ctx.sitesRight c _ _).mp site
    have pre : q ++ [.label l] <+: f.1 := ⟨[.position j] ++ rest, by rw [path]; simp⟩
    have len := (finP_site_len hs.planned.haccepted.hshaped hs.planned.haccepted.hscope
      hs.ann site').2.1 _ pre
    have s : Site c.prog (Evidence.ofPlan c.prog A) f.1 dd := by rw [← hs.ann]; exact site'
    have bound := (site_rho (N:=L.rows) hs.planned.haccepted.hshaped
      hs.planned.haccepted.hscope s).trans (rho_le_rhoU hDu rows)
    have dep := (le_min depth (rows_le_prefix pre)).trans bound
    have cap := (Nat.add_le_add_right (kd_mono c.prog dep) 1).trans (graphUnitLimits hs.planned ag).2
    exact len.trans (by unfold Kd at cap; rw [Nat.add_mul, Nat.one_mul] at cap
                        rw [Nat.mul_add, Nat.mul_comm _ 2]; omega)

theorem emittedBudget (rep : c.RequestRepresentable) : rowBudget c L a ≤ 2 ^ 51 := by
  have count : (rowPool c).card ≤ nameLimit := by
    have h := rep.2.2.2.1
    simp only [rowPool,h,↓reduceDIte]
    exact (Finset.card_filter_le ..).trans ((choose h).toFinset_card_le.trans (choose_spec h).1.le)
  have size := (Finset.card_filter_le (rowPool c) (fun k => ∃ g ∈ a.givens, SupKeys c L g k)).trans count
  unfold rowBudget
  apply LE.le.trans (Finset.sum_le_sum (fun k hk => emittedLength hs ht he inv sem hk))
  rw [Finset.sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ size

theorem terminalGivens : a.givens.length ≤ a.nodes * Dc c.prog A L.rows := by
  have places : (a.givens.map AGiven.place).toFinset.card ≤ Dc c.prog A L.rows := by
    simpa using terminal_member_places hs ht he inv sem (fun _ => true)
  have sub : (a.givens.map fun g => (g.node,g.place)).toFinset ⊆
      Finset.range a.nodes ×ˢ (a.givens.map AGiven.place).toFinset := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (inv.givensOne.2 g hg).1,
      List.mem_toFinset.mpr (List.mem_map_of_mem hg)⟩
  have bound := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup inv.gone,List.length_map,Finset.card_product,Finset.card_range] at bound
  exact bound.trans (Nat.mul_le_mul_left _ places)

/-- Leaves room for doubling even the 40-byte returned edge vector. -/
def graphLimit : Nat := 2 ^ 61 / 21

omit hs ht he inv sem in
/-- Charge the quadratic terms together with the route slots. In particular
the extremal catalogue cannot coexist with an extremal route allowance. -/
theorem graphArithmetic {b d defs spots nodes edges givens routes members slots walks rows req : Nat}
    (paid : kHeap * b + routes ≤ 2 ^ 61 / 96) (dc : d = 3 * b)
    (dl : defs ≤ largest) (sl : spots ≤ largest)
    (ns : nodes ≤ 1 + 2*d) (es : edges ≤ 2 ^ 61 / 32)
    (gs : givens ≤ nodes * d) (ms : members ≤ d * (2*d + 2 + defs + spots))
    (ss : slots ≤ routes + members) (ws : walks ≤ 3 * 2 ^ 50)
    (rs : rows ≤ 2 ^ 51) (qs : req ≤ d * (2*d + 1)) :
    nodes + 1 + slots + edges + givens + walks + rows + req ≤ graphLimit := by
  unfold kHeap at paid
  unfold largest at dl sl
  have cap : d ≤ 64000000 := by omega
  have g := gs.trans (Nat.mul_le_mul_right d (show nodes ≤ 128000001 by omega))
  have m := ms.trans (Nat.mul_le_mul_left d (show 2*d + 2 + defs + spots ≤ 130097154 by omega))
  have r := qs.trans (Nat.mul_le_mul_left d (show 2*d + 1 ≤ 128000001 by omega))
  unfold graphLimit
  omega

theorem graphCounts (rep : c.Representable) (sel : AGiven → Bool) (E : Nat) :
    a.nodes + 1 + (runSlots (edgeRuns a ++ givenRuns E (a.givens.filter sel))).card +
      a.edges.length + a.givens.length + (walkSites c a.givens).card * (3 * TWL c.prog c.ann L.rows) +
      rowBudget c L a + QueryGraphKnown.reqParts c.req ≤ graphLimit := by
  have ns := closeInvL_nodes_of_canon inv (visitOrigin_card hs ht he inv.world.run)
    (run_roots_query hs ht he inv.world.run).2.2.2
  have edges := close_edges_query hs ht he inv
  rw [inv.mach.out.edges.length_eq] at edges
  have de := edges.trans (close_terms_lt hs.planned.hroom).2.2.1
  obtain ⟨len,req⟩ := suppliedCatalogue hs
  have members := terminal_member_paths hs ht he (B := 2 * Dc c.prog A L.rows + 2)
    (fun k rv h => Nat.lt_succ_of_le (len k (by simp [h]))) inv sem sel
  have slots := terminal_route_slots hs ht he inv (a.givens.filter sel) E
  have walks := walkSites_bound (hs.ann ▸ hs.planned : Planned c.prog c.ann L)
    (terminal_walk_amount hs ht he inv sem)
  have defs : c.prog.definitions.length ≤ largest :=
    Nat.le_of_not_gt fun h => hs.planned.hsmall (.inl h)
  refine graphArithmetic (b := c.prog.bound A L.rows) ?_ rfl defs (spotNodesLimit hs)
    ns de (terminalGivens hs ht he inv sem) members slots walks (emittedBudget hs ht he inv sem rep.2.2) req
  have count := (queryRoom_terms c.prog A L.rows).1.trans hs.planned.hroom
  simp only [bCell,roomCap,Hcells,H0,Bren,routeRoom,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm (Hren c.prog A L.rows) 2] at count
  unfold routeRoom
  omega

theorem needCount (rep : c.Representable) (E : Nat) :
    a.nodes + runCharge (edgeRuns a ++ givenRuns E (a.givens.filter neededSel)) + 1 ≤ graphLimit := by
  have count := graphCounts hs ht he inv sem rep neededSel E
  have len := List.length_filter_le neededSel a.givens
  unfold runCharge
  rw [List.length_append, show (edgeRuns a).length = a.edges.length by simp [edgeRuns],
    show (givenRuns E (a.givens.filter neededSel)).length = (a.givens.filter neededSel).length by
      simp [givenRuns]]
  omega

theorem knownCount (rep : c.Representable) :
    a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel c (TWL c.prog c.ann L.rows) a.givens +
      rowBudget c L a + QueryGraphKnown.reqParts c.req ≤ graphLimit := by
  have count := graphCounts hs ht he inv sem rep allSel 0
  obtain ⟨t,et,core⟩ := sem
  rw [runSlots_append,Finset.card_union_of_disjoint (terminal_slots_disjoint (closed_edge0 core) _)] at count
  unfold runCharge givenBudget
  rw [show (edgeRuns a).length = a.edges.length by simp [edgeRuns]]
  omega

end Lemma.Machine
