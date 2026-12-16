module
public import Proofs.QueryGraphsCex
public import Proofs.QueryGraphPaths

/-! A closed counterexample to KeyGraphs. Admission is checked against the
unchanged planner, including the query room and Hermite normal form. The
root fee and its unit use one measure. The only other member is a list of
children with the empty list as fallback. -/

@[expose] public section

namespace Lemma.Ir.SparseRows.Witness
open Classical Room

noncomputable def fee : MemberDecl :=
  ⟨0, .elem (.measure (.dimension (Finsupp.single 0 1))), 0, .given 0 none⟩
def items : MemberDecl := ⟨1, .list (.row 0), 1, .given 1 (some (.list [] (.row 0)))⟩
def table : Table := ⟨0, [⟨0, .number 1⟩]⟩
noncomputable def root : Definition := ⟨[fee, items], [], [table]⟩
noncomputable def prog : Program := ⟨[root], [.own], 0⟩
def leaf : Ann := .node 0 0 0 0 []
def ann : Annotations := ⟨fun _ l => if l = 0 then .node 10 0 0 0 [] else .node 1 0 1 3 [leaf],
  fun _ _ _ => leaf, fun _ _ _ => 1⟩
noncomputable def ctx : Ctx := ⟨prog, fun _ => none, InDomain, ann⟩
noncomputable def layout : Layout ctx :=
  ⟨root, fee, items, .list [] (.row 0), .number 1,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change 1 < 10; decide⟩

theorem defn {d D} (hd : prog.definitions[d]? = some D) : d = 0 ∧ D = root := by
  cases d <;> simp [prog] at hd ⊢
  exact hd.symm

/-! Evaluate the plan at one row. Three frames contribute four expressions
and one size check each. Resolve the propositional tests explicitly before
reducing the remaining arithmetic in the kernel. -/

theorem framesEq : prog.framesOf ann 1 = fun d => if d = 0 then 3 else 0 := by
  funext d
  have req : prog.RequestRows ann d ↔ d = 0 := by
    constructor
    · rintro ⟨p, D, m, h, hm, -, -, ty⟩
      obtain ⟨rfl, rfl⟩ := defn h
      simp [root] at hm
      rcases hm with rfl | rfl <;> simp [fee, items] at ty
      exact ty
    · rintro rfl
      exact ⟨0, root, items, rfl, by simp [root], by trivial, .root _, .inr rfl⟩
  change (if d = 0 then 1 else 0) + 0 + (if prog.RequestRows ann d then 2 else 0) = _
  simp only [req]
  split <;> rfl

theorem membersEq : rowMembers prog = fun d g => if d = 0 ∧ g = 0 then 1 else 0 := by
  funext d g
  cases d <;> cases g <;> simp [rowMembers, prog, root, fee, items, Expr.IsGiven]

theorem listsEq : rowLists prog 0 = 1 := by
  simp [rowLists, prog, root, fee, items, Expr.IsGiven]

theorem mgEq : Mg prog = 2 := by
  have hf : fee.expr.IsGiven := by trivial
  have hi : items.expr.IsGiven := by trivial
  simp [Mg, prog, root, hf, hi]

theorem hasAmount : AmountGiven prog :=
  ⟨by change 0 < 1; decide, root, List.mem_cons_self, fee, List.mem_cons_self, by trivial, rfl⟩

theorem unitsEq : Hnf.nameableUnits prog ann 0 0 = [(0, 0, 0)] := by
  have site : Hnf.SiteDef prog ann 0 := ⟨[], (Ctx.sitesRight ctx _ _).mpr .root⟩
  have unit : Hnf.UnitNameable prog ann 0 0 (0, 0, 0) := ⟨rfl, layout.lower⟩
  simp only [Hnf.nameableUnits, show prog.definitions.length = 1 from rfl, show List.range 1 = [0] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, site, ↓reduceIte,
    show Hnf.tableUnits prog 0 = [(0, 0, 0)] from rfl, List.filter_cons, unit, decide_true]
  rfl

theorem supEq : readSupply prog ann 1 = fun d l => if d = 0 ∧ l = 0 then 12 else 0 := by
  funext d l
  match d, l with
  | 0, 0 =>
    change unitPlaces prog ann 1 0 0 + pathPlaces prog ann 1 = 12
    simp only [unitPlaces, pathPlaces, unitsEq, show prog.definitions.length = 1 from rfl,
      show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, listsEq, siteFrames, siteLayers,
      membersEq, framesEq]
    rfl
  | 0, 1 => rfl
  | 0, _ + 2 => rfl
  | _ + 1, _ => rfl

theorem boundEq : prog.bound ann 1 = 15 := by
  simp only [Program.bound, framesEq]
  rfl

theorem rhoEq : rho prog ann 1 0 = 1 := by
  unfold rho
  rw [show depthFuel prog 1 = 4 from rfl]
  simp only [rhoF, rhoStep, membersEq]
  rfl

theorem regionEq : regionFrames prog ann 1 0 = fun g => if g = 0 then 4 else 0 := by
  unfold regionFrames
  rw [show depthFuel prog 1 = 4 from rfl]
  simp only [regionF]
  delta regionStep
  rw [membersEq]
  funext g
  cases g <;> rfl

theorem rootsEq : rootsMet prog ann 1 0 = 9 := by
  simp only [rootsMet, membersEq, framesEq]
  rfl

theorem rds : rrSum prog ann 1 = 39 := by
  delta rrSum occs Occ.rr Occ.rdC Occ.rdW rd0 rd
  rw [framesEq, supEq]
  rfl

theorem rhoUnit : rhoU prog ann 1 = 1 := by
  change (List.foldr max 0 [rho prog ann 1 0]) = 1
  rw [rhoEq]
  rfl

theorem hsteps : Hq0 prog ann 1 = 45720 := by
  delta Hq0 occs Occ.runs Occ.rrOne Occ.cells Occ.rcC Occ.rcW Occ.rdC Occ.rdW rc rd0 rd
  rw [framesEq, supEq]
  rfl

theorem ren : regC prog ann 1 0 = 2544 := by
  delta regC regB Occ.cells Occ.rcC Occ.rcW Occ.rdC Occ.rdW rc rd0 rd
  rw [regionEq, supEq]
  rfl

theorem rdM : rdmax prog ann 1 = 12 := by
  delta rdmax occs Occ.rdW rd0 rd
  rw [framesEq, supEq]
  rfl

theorem rrM : rrmax prog ann 1 = 12 := by
  delta rrmax occs Occ.rrOne Occ.rdW rd0 rd
  rw [framesEq, supEq]
  rfl

theorem mat : matSum prog ann 1 = 0 := by
  delta matSum occs
  rw [framesEq]
  rfl

set_option maxHeartbeats 800000 in
theorem room : prog.queryRoom ann 1 ≤ roomCap := by
  simp only [Program.queryRoom, H0, Hq, Hsup, mgEq, Hureq, Rreq, hasAmount, ↓reduceIte, Hpath, Hren, Hglob,
    Gst, Ins, edgesC, meets, entMax, Sw, Dc, Pid, SumRR, rds, rhoUnit, rhoMax, boundEq, Hnf.roomLimbs,
    show prog.definitions.length = 1 from rfl, show List.range 1 = [0] from rfl, List.map_cons,
    List.map_nil, listsEq, rhoEq, rootsEq, hsteps, ren, rdM, rrM, mat, framesEq]
  cases Lemma.Bytes.AddressWidth.current <;> decide +kernel

theorem hnf : prog.HnfRoom ann := by
  intro d l D m dim hd hm h
  obtain ⟨rfl, rfl⟩ := defn hd
  match l with
  | 0 =>
    have : m = fee := Option.some.inj hm.symm
    subst m
    have eq : dim = Finsupp.single 0 1 := Option.some.inj h.symm
    subst dim
    have dim : prog.dim 0 = Finsupp.single 0 1 := rfl
    have axes : Hnf.dimAxes (Finsupp.single 0 1) = [0] := by simp [Hnf.dimAxes]
    simp only [Hnf.unitVectors, Hnf.unitTarget, Hnf.unitAxes, Hnf.unitMeasures, unitsEq,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, dim, axes]
    rw [show ([0] ++ [] ++ [0] : List Nat).eraseDups = [0] from rfl]
    simp only [List.map_cons, List.map_nil, Finsupp.single_eq_same]
    change Hnf.MemberRoom [[1]] [1]
    have one : Hnf.Roomy 1 := by
      exact Nat.one_lt_pow (by rw [Hnf.roomLimbs]; cases Lemma.Bytes.AddressWidth.current <;> decide) (by decide)
    have zero : Hnf.Roomy 0 := by
      exact Nat.pow_pos (by decide)
    have a : Hnf.hnfRows 1 [[1]] = [[0], [1], [0], [1], [1]] := by decide +kernel
    have b : Hnf.reducesRows 1 (Hnf.hnf 1 [[1]]) (Hnf.copied 1 [1]) = [[1], [1], [0]] := by decide +kernel
    simp only [Hnf.MemberRoom, List.length_singleton, a, b]
    simp [Hnf.RowsRoomy, one, zero]
  | 1 =>
    have : m = items := Option.some.inj hm.symm
    subst m
    cases h
  | _ + 2 => cases hm

/-! Static acceptance of the same program and evidence. -/

theorem roots : root.roots ann 0 = [(fee.expr, ann.member 0 0), (items.expr, ann.member 0 1),
    (.number 1, leaf)] := rfl

theorem shaped : Shaped prog ann := by
  intro d D h r hr
  obtain ⟨rfl, rfl⟩ := defn h
  rw [roots] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .node rfl (fun p h => nomatch h)
  · refine .node rfl ?_
    change ∀ p ∈ [(leaf, Expr.list [] (.row 0))], _
    simp only [List.forall_mem_singleton]
    exact .node rfl (fun p h => nomatch h)
  · exact .node rfl (fun p h => nomatch h)

theorem scope : Scoped prog ann := by
  have apps : prog.applications ann = [] := rfl
  refine ⟨?_, by simp [apps], by simp [apps], ?_, ?_⟩
  · intro d D h
    obtain ⟨rfl, rfl⟩ := defn h
    exact List.nodup_nil
  · intro d D h r hr Γ u hu
    obtain ⟨rfl, rfl⟩ := defn h
    have occ : Γ = ⟨0, []⟩ ∧ (u = fee.expr ∨ u = items.expr ∨ u = .number 1 ∨ u = .list [] (.row 0)) := by
      generalize he : r.1 = e at hu
      induction hu with
      | refl =>
        simp [roots] at hr
        rcases hr with rfl | rfl | rfl <;> simp [← he]
      | part h hn hp ih =>
        obtain ⟨rfl, eq⟩ := ih he
        rcases eq with rfl | rfl | rfl | rfl <;> simp [fee, items, Expr.parts] at hp
        simp [hp]
      | operand h hb ih | body h hb hl ih =>
        obtain ⟨-, eq⟩ := ih he
        rcases eq with rfl | rfl | rfl | rfl <;> cases hb
    obtain ⟨rfl, eq⟩ := occ
    rcases eq with rfl | rfl | rfl | rfl
    · exact rfl
    · exact rfl
    · trivial
    · trivial
  · intro d h
    cases h with
    | single e | tail _ e => simp [Program.Applies, apps] at e

theorem ranking : RankedProgram prog ann := by
  intro d D h
  obtain ⟨rfl, rfl⟩ := defn h
  constructor
  · intro r hr
    simp [roots] at hr
    rcases hr with rfl | rfl | rfl
    · exact .given (T := fee.ty) rfl rfl (fun p h => nomatch h) (fun p h => nomatch h)
    · refine .given (T := items.ty) rfl rfl ?_ ?_
      · change ∀ p ∈ [(Expr.list [] (.row 0), leaf)], p.2.rank < 1
        simp [leaf, Ann.rank]
      · change ∀ p ∈ [(Expr.list [] (.row 0), leaf)], _
        simp only [List.forall_mem_singleton]
        exact .plain (by trivial) rfl (fun p h => nomatch h) (fun p h => nomatch h)
    · exact .plain (by trivial) rfl (fun p h => nomatch h) (fun p h => nomatch h)
  · simp [root, table, ann, leaf, Ann.rank]

theorem feeOk : prog.MemberOk ann 0 fee := by
  have wf : fee.ty.WF prog 0 := by
    simp [fee, Ty.WF, Elem.WF, Meas.WF, prog]
  refine ⟨wf, by simp [fee], by simp [fee], .given rfl wf (by simp), ?_, by simp [fee], ?_,
    ⟨root, rfl, rfl⟩, fun _ => rfl⟩
  · intro x hx
    change x ∈ [(fee.expr, 0, false, ann.member 0 0)] at hx
    obtain rfl := List.mem_singleton.mp hx
    exact fun _ => rfl
  · intro _ h
    cases h

theorem itemsOk : prog.MemberOk ann 0 items := by
  have wf : items.ty.WF prog 0 := ⟨rfl, by change 0 < 1; decide⟩
  refine ⟨wf, by simp [items], ?_, .given rfl wf ?_, ?_, by simp [items], by simp [items],
    ⟨root, rfl, rfl⟩, fun _ => rfl⟩
  · simp [items, Expr.IsGiven]
    rintro r l fb e rfl rfl rfl h
    exact ⟨_, (Option.some.inj h).symm⟩
  · intro e h
    obtain rfl : Expr.list [] (.row 0) = e := Option.some.inj h
    exact .list (by simp) wf
  · intro x hx
    change x ∈ [(items.expr, 0, false, ann.member 0 1), (.list [] (.row 0), 0, false, leaf)] at hx
    simp at hx
    rcases hx with rfl | rfl
    · exact fun _ => rfl
    · exact False.elim

theorem typed : WellTyped prog ann := by
  refine ⟨by change 0 < 1; decide, ?_, ?_⟩
  · intro i
    cases i with
    | succ i => simp [Program.MeasureOk, prog]
    | zero =>
      refine ⟨by simp [prog], fun _ => ⟨?_, fun _ => ⟨0, root, 0, 1, rfl, rfl⟩⟩⟩
      rintro d ⟨D, h, -⟩ e ⟨E, k, -⟩
      rw [(defn h).1, (defn k).1]
  · intro d D h
    obtain ⟨rfl, rfl⟩ := defn h
    refine ⟨?_, ?_, ?_⟩
    · simp [Program.ShapeOk, Program.TableOk, Program.KeyOk, root, table, fee, items, prog]
    · intro m hm
      simp [root] at hm
      rcases hm with rfl | rfl
      · exact feeOk
      · exact itemsOk
    · intro t ht r hr
      obtain rfl : t = table := List.mem_singleton.mp ht
      obtain rfl : r = ⟨0, .number 1⟩ := List.mem_singleton.mp hr
      refine ⟨.number Hnf.fits_one, ?_, ?_, by simp [prog, table]⟩
      · simp
      · change ¬ [(Expr.number 1, 0, false, leaf)].any (fun x => decide x.1.IsGiven)
        have no : ¬ (Expr.number 1).IsGiven := by simp [Expr.IsGiven]
        simp [no]

theorem lengths : LengthsRight prog ann 1 := by
  constructor
  · intro d D h r hr
    obtain ⟨rfl, rfl⟩ := defn h
    rw [framesEq]
    simp [roots] at hr
    rcases hr with rfl | rfl | rfl
    · refine .node rfl ⟨.inl le_rfl, ?_⟩ (fun p h => nomatch h)
      intro T h s
      obtain rfl : fee.ty = T := Option.some.inj h
      exact False.elim s
    · refine .node rfl ⟨.inl le_rfl, ?_⟩ ?_
      · intro T h s
        exact ⟨by simp [ann, leaf, Ann.parts, Ann.length], fun _ => le_rfl⟩
      · change ∀ p ∈ [((Expr.list [] (.row 0), leaf), 0)], _
        simp only [List.forall_mem_singleton]
        exact .node rfl ⟨.inl le_rfl, le_rfl⟩ (fun p h => nomatch h)
    · exact .node rfl ⟨.inl le_rfl, by trivial⟩ (fun p h => nomatch h)
  · intro d D h m hm fb eq T ht s
    obtain ⟨rfl, rfl⟩ := defn h
    simp [root] at hm
    rcases hm with rfl | rfl
    · obtain rfl : fee.ty = T := Option.some.inj ht
      exact False.elim s
    · obtain rfl : items.ty = T := Option.some.inj ht
      obtain rfl : some (Expr.list [] (.row 0)) = fb := by simpa [items] using eq
      rw [ite_eq_left (show items.ty.Suppliable from .inr (.inr ⟨0, rfl⟩))]
      change 1 ≤ 3
      decide

theorem small : ¬ TooLarge prog ann := by
  rintro (a|a|a|a|⟨d, D, h, b⟩)
  · exact (show ¬ largest < 1 by decide) a
  · exact (show ¬ largest < 1 by decide) a
  · exact (show ¬ largest < 4 by decide) a
  · exact (show ¬ largest < 0 by decide) a
  obtain ⟨rfl, rfl⟩ := defn h
  rcases b with b|⟨t, ht, b⟩|⟨o, ho, b⟩|⟨r, hr, b⟩
  · exact (show ¬ largest < 2 by decide) b
  · obtain rfl : t = table := List.mem_singleton.mp ht
    exact (show ¬ largest < 1 by decide) b
  · change o ∈ [(fee.expr, 0, false, ann.member 0 0), (items.expr, 0, false, ann.member 0 1),
      (.list [] (.row 0), 0, false, leaf), (.number 1, 0, false, leaf)] at ho
    simp at ho
    rcases ho with rfl | rfl | rfl | rfl <;> revert b <;> decide
  · apply b
    simp [roots] at hr
    rcases hr with rfl | rfl | rfl
    · exact .node (by decide) (fun p h => nomatch h)
    · refine .node (by decide) ?_
      change ∀ p ∈ [leaf], _
      simp only [List.forall_mem_singleton]
      exact .node (by decide) (fun p h => nomatch h)
    · exact .node (by decide) (fun p h => nomatch h)

theorem planned : Planned prog ann ⟨15, 1⟩ :=
  ⟨⟨shaped, scope, ranking, typed, lengths⟩, small, boundEq.le,
    boundEq.le.trans (by change 15 ≤ longest; decide), room, hnf⟩

/-- A fixed program, annotations and limits. Each request has exactly one
supplied key. Every graph for Known needs at least one edge per factor,
even though the whole weight is bounded by 15 places and 8 occurrences
counted over the two depths. -/
theorem unbounded (n : Nat) :
    Setup (supply ctx n) ann ⟨15, 1⟩ ∧
    ∃ es, TotalLaw (supply ctx n) 15 es ∧ HasEntry es (target ctx) ∧
      queryWeight (supply ctx n) ann ⟨15, 1⟩ es ≤ 23 ∧
      ∀ g : KeyGraph, (∀ k, Known (supply ctx n) ann ⟨15, 1⟩ (target ctx) k ↔ g.Spells k) →
        2 * n + 1 ≤ g.edges.length := by
  have hs := setup layout planned rfl n
  obtain ⟨es, ht⟩ := totalExists_final _ _ _ hs
  change TotalLaw (supply ctx n) (prog.bound ann 1) es at ht
  rw [boundEq] at ht
  have rootPlace : (supply ctx n).RootPlace (target ctx) :=
    ⟨root, fee, rfl, List.mem_cons_self, rfl⟩
  refine ⟨hs, es, ht, ht.2.1 _ (.root rootPlace), Nat.add_le_add_right ht.2.2.1 8, ?_⟩
  exact fun g h => edge_lower g fun j => (h (key j)).symm.trans (known_iff layout hs le_rfl j)

/-- The universal statement fails for this admitted program. -/
theorem counterexample : ¬ KeyGraphs prog ann :=
  not_keyGraphs layout planned le_rfl

/-- The extra charge on the original counterexample counts the single
request key, the common first list key, and one second list key per factor. -/
theorem sparse_input_weight (n : Nat) :
    suppliedPathWeight (supply ctx n) ⟨15, 1⟩ = 2 + 3 * (2*n+1) := by
  obtain ⟨ks, mem, wt⟩ := PatternGraph.input_paths (unbounded n).1
  let next (i : Nat) := key (2*i+2)
  let rest := (Finset.range (2*n+1)).image next
  have req : (supply ctx n).req [.label 0] = some (.amount 1 (factors n)) := by simp [supply]
  have support : ks = insert [.label 0] (insert [.label 1] rest) := by
    ext k
    rw [mem, Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (hk | ⟨K, v, givenKey, row, -⟩)
      · exact .inl (by simpa [supply] using hk)
      simp only [supply] at givenKey
      split at givenKey
      · cases givenKey
        cases row with
        | amount hf part =>
          obtain ⟨i, hi, p, -⟩ := factor_mem hf
          rw [p] at part
          obtain ⟨rfl, rfl | rfl⟩ := split_path part
          · exact .inr (.inl rfl)
          · exact .inr (.inr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
      · contradiction
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact .inl (by simp [req])
      · obtain ⟨f, hf, pathEq⟩ := factor_at (Nat.zero_le (2*n))
        exact .inr ⟨_, _, req, .amount (q := []) (l := 1) (j := 2)
          (rest := [.label 1, .position 1]) hf pathEq, Nat.zero_le _⟩
      · obtain ⟨f, hf, pathEq⟩ := factor_at (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        exact .inr ⟨_, _, req, .amount (q := [.label 1, .position (2*i+2)])
          (l := 1) (j := 1) (rest := []) hf pathEq, le_rfl⟩
  have inj : Function.Injective next := by
    intro i j h
    simp [next, key] at h
    omega
  rw [wt, support, Finset.sum_insert (by simp [rest, next, key]),
    Finset.sum_insert (by simp [rest, next, key]), Finset.sum_image inj.injOn]
  simp [next, key, Nat.mul_comm, ← Nat.add_assoc]

end Lemma.Ir.SparseRows.Witness
