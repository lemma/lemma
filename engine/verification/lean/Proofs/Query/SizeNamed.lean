module

public import Proofs.Query.SizeRun
public import Proofs.Query.SizeWalk

/-! The sizes of what the query does for the value supplied for a place (`World::named_by`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record
open Lemma.Ir.QuerySimGiven

variable {C : Caps} {ctx : eval.context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
  {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {wd : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

theorem rooted_made {A : Annotations} (hs : Seen w w₀ A S) {ρ : Place} (h : Late.GoodP w A ρ)
    (hr : Late.Rooted w A ρ) : Late.MadeP w A S ρ := ⟨h, hr _ (Late.madeCheck_world hs.table)⟩

/-- The places that following the paths of a value meets are made. -/
theorem met_max (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) :
    Follow.MetMax w c.ann P := fun _ hn h =>
  made_length hs B hn fun ρ hρ => rooted_made hs (h ρ hρ).1 (h ρ hρ).2

/-- What a round of following the paths of a value adds. -/
def metLen (W K : Nat) : Nat := 19 + 4 * W + K

theorem met_cost (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) :
    Follow.MetCost w c.ann (metLen W K) := by
  intro ρ o _ ho hg hr
  have hm := hs.made (rooted_made hs hg hr)
  have h1 := B.cost hm
  have h2 := (B.width (es := []) (rs := []) (o := o) hm
    ⟨by simp, by simp, by simp, by simp⟩ (by rw [hs.ctx]; exact ho.2.2 _)).2
  rw [hs.ctx] at h1
  unfold metLen
  omega

theorem known_met (hS : Stage c w) (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hg : Late.GoodP w c.ann π) {f : eval.paths.Followed} (hk : KnownOk nodes heap w π f) :
    f.met.val.length ≤ P := by
  obtain ⟨Φ, x⟩ := π
  by_cases hx : ∃ l fb, x = .given l fb
  · obtain ⟨l, fb, rfl⟩ := hx
    obtain ⟨es, h1, h2, -, h4, -⟩ := QueryAStep.given_met hS.fam.hyp (by rw [hS.ctx]) hg hk
    rw [h1.length_eq, ← List.length_map (f := fun e : Entry => e.place)]
    refine met_max hs B _ h2 fun ρ hρ => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hρ
    exact h4 e he
  · rw [hk.2 fun Φ' l fb rv h => by cases h; exact absurd ⟨l, fb, rfl⟩ hx]
    exact Nat.zero_le _

/-- What following the paths of the value supplied for a place, and the units that it names, add: `q`
paths of the request, and values of at most `t` parts. Each place met that the world did not meet before adds
`metLen` more. -/
def namedLen (C : Caps) (q t P W K : Nat) : Nat :=
  1 + q + P + 2 * metLen W K + 2 * t + unitWays C

/-- **`World::named_by`**. -/
theorem named_by_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) {t : Nat}
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (A : At nodes c w R E id.val π pi wd heap ps) (hfit : WorldEnsure.Fit heap 0)
    (hw : Held C ctx wd heap) :
    Post (Lemma.Link.WorldEnsure.directNamed wd heap pi) fun r =>
      ∃ g, g ≤ P - wd.met.entries.val.length ∧
        Adds C ctx wd heap (namedLen C c.requestPaths t P W K + g * metLen W K) r.1 r.2.1 r.2.2 ∧
        wd.met.entries.val.length + g ≤ r.2.1.met.entries.val.length := by
  have hbig := usize_big
  have hN := A.known.core.nodesEq
  have nop : ∀ {heap' : eval.heap.Heap} {f}, Grew heap 1 heap' →
      ∃ n, n ≤ P - wd.met.entries.val.length ∧
        Adds C ctx wd heap (namedLen C c.requestPaths t P W K + n * metLen W K)
        (.Ok f : core.result.Result (eval.paths.Followed × eval.query.table.IdSet) _) wd heap' ∧
        wd.met.entries.val.length + n ≤ wd.met.entries.val.length :=
    fun {heap'} _ g => ⟨0, Nat.zero_le _, ⟨trivial, hw.mono g.cells, g.cells, by
      have := g.size; unfold held namedLen; omega, Nat.le_refl _, rfl⟩, Nat.le_refl _⟩
  have g0 : Grew heap 1 heap := (Grew.refl heap).mono (Nat.zero_le _)
  obtain ⟨Φ, x⟩ := π
  rcases given_node A.rep.2 with ⟨u, j, l, fb, hnode, rfl, ⟨hul, hlt⟩, hj⟩ | ⟨n, hn, hG, hx⟩
  swap
  · rw [named_by_other (hN ▸ hn) hG]
    exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr (nop g0)
  subst hul
  unfold Lemma.Link.WorldEnsure.directNamed
  unfold eval.query.world.World.try_named_by
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun s0 _ => ?_
  rw [HeapSpec.vec_index_ok (hN ▸ hnode), bind_ok]
  simp only [Std.bind_assoc]
  refine post_bind (post_spec (gv_frame_instance A.rep.1)) fun i hi => ?_
  refine post_bind (post_spec (gv_instance_argument hi u)) fun o ho => ?_
  cases o with
  | some t =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte,Std.bind_assoc]
    refine post_bind (post_true _) fun _ _ => ?_
    rw [bind_ok]
    exact post_ok.mpr (nop g0)
  | none =>
  have hb : Φ.instance.argument u.val = none := ho
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,Std.bind_assoc]
  obtain ⟨D, m, hD, hm⟩ := given_member_of_good hS A.good
  refine post_bind (post_spec (gv_instance_path hi)) fun path hpath => ?_
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.extend,
    Std.bind_assoc,bind_ok,uncurry]
  refine post_bind (post_and (post_spec (Apply.path_push_grew (Machine.gvInternAt_of A.exprs)
    (s := .Label u) (g := .label u.val) A.known.wf (hfit.room (by omega)) hpath ⟨rfl, hlt⟩))
    (eval_cells_path_push _ _ _)) ?_
  rintro ⟨key, heap1⟩ ⟨⟨hg1, hkey⟩, g1⟩
  dsimp only [uncurry] at hg1 hkey g1 ⊢
  obtain ⟨M1, A1⟩ := A.grew hg1
  refine post_bind (post_and (post_spec (given_request_lookup hg1.2.1 (A1.env hS).req hkey))
    (eval_request_Request_lookup _ _)) ?_
  rintro o ⟨⟨rfl, hnone⟩ | ⟨rv, RV, rfl, hRV, hreq⟩, hsup⟩
  · simp only [Std.bind_assoc]
    refine post_bind (post_true _) fun _ _ => ?_
    rw [bind_ok]
    exact post_ok.mpr (nop g1)
  dsimp only
  simp only [WorldStorage.try_follow_eq,Std.bind_assoc,uncurry,bind_ok]
  obtain ⟨rfl,hfollow⟩ := A1.follow hS hrep hδ rfl hb hRV hreq hD hm
  refine post_bind (post_spec hfollow) ?_
  rintro ⟨r, heap2, np, mm⟩ ⟨⟨hext2, hw2, hcs2⟩, hz, detail⟩
  dsimp only [uncurry] at hext2 hw2 hcs2 hz ⊢
  obtain ⟨hmet, hz⟩ := hz
  obtain ⟨hP, z1, z2⟩ := hz _ _ (met_cost hs B) (met_max hs B)
  have hpre : heap1.cells.val <+: heap2.cells.val := hext2.1
  have hcost := ht _ _ hreq
  rw [hS.ctx] at z1
  have named2 := (hw.mono (g1.cells.trans hpre)).named
  rw [← hw.same] at named2
  have named2 := named2 rv hsup
  unfold namedLen
  clear hz M1 hkey hi hs B hnode hj hpath nop g0 hfollow
  have z3 := g1.size
  have z4 := g1.cells.trans hpre
  have hw3 := hw.mono z4
  refine post_mono (P := fun r => Adds C ctx wd heap (1 + c.requestPaths + P + 2 * metLen W K + 2 * t + unitWays C +
      (mm.entries.val.length - wd.met.entries.val.length) * metLen W K) r.1 r.2.1 r.2.2 ∧
      mm.entries.val.length ≤ r.2.1.met.entries.val.length) ?_
    fun r h => ⟨mm.entries.val.length - wd.met.entries.val.length, by omega, h.1, by have := h.2; omega⟩
  rw [Nat.succ_mul] at z1
  generalize (mm.entries.val.length - wd.met.entries.val.length) * metLen W K = k1 at *
  generalize metLen W K = k2 at *
  cases r <;> simp only [bind_ok,from_halt,Std.bind_assoc]
  case Err s =>
    have := z2 ⟨s, rfl⟩
    refine post_ok.mpr ⟨⟨?_, hw3.carry rfl rfl rfl rfl List.prefix_rfl, z4, ?_, hmet, rfl⟩, Nat.le_refl _⟩
    · exact stopOf_stop.mpr (by unfold Full held; omega)
    · size_arith
  case Ok f =>
  clear z2
  obtain ⟨hne,hr⟩ := detail
  obtain ⟨_,A2⟩ := A1.followed hext2 hw2 hcs2 hne
  obtain ⟨_, -, -, -, -, -, -, hkn, -⟩ := hr
  obtain ⟨src,raw,b,hbe,atValue,_,_,inspect,_⟩ :=
    shape_at hS hrep hδ A2 (heapExtends_frame hext2 (heapExtends_frame hg1.1 A.rep.1))
      hD hm (heapExtends_reqVal hext2 hRV) hreq hkn
  simp only [hbe,HeapSpec.vec_index_ok atValue,inspect.direct,bind_ok,uncurry]
  clear A2 A1 hne hkn hRV hg1 A hS hD hm hreq hrep hδ inspect atValue hbe
  refine post_bind (eval_query_world_World_room _ _) fun result stop => ?_
  cases result with
  | Err err =>
    simp only [bind_ok,from_halt,post_ok]
    simp only [onStop_err] at stop
    size_end
  | Ok _ =>
    simp only [bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,bind_ok,post_ok]
      size_end
    | true =>
      simp only [↓reduceIte,Std.bind_assoc]
      refine post_bind named2 ?_
      rintro _ ⟨fs,rfl,len,paths⟩
      simp only [uncurry,bind_ok,WorldStorage.try_ways_eq,Std.bind_assoc]
      size_walk
      all_goals size_end

end Lemma.Size
