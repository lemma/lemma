module
public import Proofs.Query.RoomLedgerWalkGlobCover
public import Proofs.Query.RustWorldGlobalChildIn
public import Proofs.TypeSound.P_ReadsSup
public import Proofs.Query.RustWorldGlobalCount

/-! The room of the walks, route B, layer 5 (rw-run-4, job 1): **the children of one canonical
instance of a global walk, counted.**

`global_children` (world.rs) gives the children of a canonical instance `I` of the definition `q`:
per entry of `application_of` of `q` whose applied definition leads to a unit, the instances of
`app_children` at that application; per first member of a label that is a `given` list of rows
leading to a unit, the rows of `row_children` at any position. `global_steps` pushes one step per
child (rw-run-3), so the steps of a walk are the sum of these counts. Here:
- the instances an application may be are one instance (`mayOut_apply`), and the instances of a
  rep are distinct (`repRep_insts_nodup`), so `app_children` gives at most one
  (`apply_insts_le_one`);
- the rows of one list that `row_children` gives come from distinct ready elements (`rowInsts`), one
  row per element, at distinct paths (`aInst_unique`), at the positions `0` to `n` of the request
  (`PathOK`), and `n ≤ N` (`weight_le_rows`): at most `N + 1` (`rowInsts_le`);
- the application names of the entries of `q` are distinct (`WfKeyTable`) and named by `appNames q`
  (`mem_appNames`): at most `appsOf q` (`appKeys_le`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Aeneas Aeneas.Std
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Link.RoomLedger
  Lemma.Link.QueryWorld Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The instances at an application -/

/-- **The instance an application may be is one instance** (`mayOut_apply`). -/
theorem appOf_unique {I J J' : Instance} {n : Nat} (h : AppOf w I n J) (h' : AppOf w I n J') :
    J = J' := by
  obtain ⟨l, e, he, hm, -⟩ := h
  obtain ⟨l', e', he', hm', -⟩ := h'
  rw [he] at he'
  simp only [Option.some.injEq, Prod.mk.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  obtain ⟨f, args, rfl⟩ := evidence_apply he
  rw [mayOut_apply hm, mayOut_apply hm']

/-- The site of a row of a list of rows of a sited instance (`Site.row`). -/
theorem row_sited (E : Env w A L) {I : Instance} {rs : List Place}
    (hI : AInstanceAt w I.path I rs) (hs : Sited w I.path) {D : Definition} {m : MemberDecl}
    {l f : Nat} (hD : w.ctx.prog.definitions[I.definition]? = some D) (hm : D.member l = some m)
    (hty : m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) (hg : m.expr.IsGiven) (j : Nat) :
    Sited w (I.path ++ [.label l, .position j]) := by
  have hsr := Ctx.sitesRight w.ctx
  obtain ⟨q0, dd, hm0, hs0⟩ := hs
  have hMS := (region_inst (aInst_region E hI ⟨q0, dd, hm0, hs0⟩).1).1
  have hdd : dd = I.definition := hMS q0 hm0 dd hs0
  subst hdd
  have hS0 := (hsr q0 _).mp hs0
  obtain ⟨j', hjm, hj1⟩ := position_matches j
  have hmt : Key.Matches (I.path ++ [.label l, .position j]) (q0 ++ [.label l, .position j']) :=
    List.rel_append hm0 (.cons rfl (.cons hjm .nil))
  exact ⟨q0 ++ [.label l, .position j'], f, hmt, (hsr _ _).mpr (.row hS0 hD hm hg hty hj1)⟩

/-- **The rows of one list of rows of a canonical instance of a walk are at most `N + 1`**: distinct
rows are at distinct paths (`aInst_unique`), each at a position from `0` to the rows the request
gives the list (`PathOK`), at most `N` (`weight_le_rows`). -/
theorem rowInsts_le (E : Env w A L) {I : Instance} {rs : List Place}
    (hI : AInstanceAt w I.path I rs) (hs : Sited w I.path) {D : Definition} {m : MemberDecl}
    {l f : Nat} (hD : w.ctx.prog.definitions[I.definition]? = some D) (hm : D.member l = some m)
    (hty : m.ty = .list (.inst {f}) ∨ m.ty = .list (.row f)) (hg : m.expr.IsGiven)
    {k : Option Usize} {Js : List Instance} (hnd : Js.Nodup)
    (hJ : ∀ J ∈ Js, RowOf w I l k J) : Js.length ≤ L.rows + 1 := by
  -- every row is reached at its path, which is sited
  have hat : ∀ J ∈ Js, ∃ j rs', J.path = I.path ++ [.label l, .position j] ∧
      AInstanceAt w J.path J rs' ∧ Sited w J.path := by
    intro J hJm
    obtain ⟨D', m', t, hD', hm', hrr, hel, hfo, j, hp, -⟩ := hJ J hJm
    have hp' : J.path = I.path ++ [.label l, .position j] := by rw [hp]; simp
    have hai : AInstanceAt w (I.path ++ [.label l, .position j]) J
        (rs ++ [⟨I.frame l, m'.expr⟩] ++ t.reads) := .row hI hD' hm' hrr hel hfo hp'
    refine ⟨j, _, hp', by rw [hp']; exact hai, ?_⟩
    rw [hp']
    exact row_sited E hI hs hD hm hty hg j
  -- each at a position from `0` to the rows of the request, at most `N`
  have hpos : ∀ J ∈ Js, ∃ j, J.path = I.path ++ [.label l, .position j] ∧ j ≤ L.rows := by
    intro J hJm
    obtain ⟨j, rs', hp, hai, hsJ⟩ := hat J hJm
    refine ⟨j, hp, ?_⟩
    rcases j with _ | j
    · omega
    · have hP : PathOK w A w.ctx.req J.path :=
        (aInst_hold E (worldCheck_kc E (fun _ _ h => h)) hai hsJ).1.holds.2.2
      obtain ⟨n, hn, hjn⟩ := hP.req I.path l j ⟨[], by rw [List.append_nil, hp]⟩
      have := weight_le_rows E.hyp.setup hn
      simp only [ReqVal.weight] at this
      omega
  -- distinct rows at distinct paths
  have hinj : ∀ J ∈ Js, ∀ J' ∈ Js, J.path = J'.path → J = J' := by
    intro J hJm J' hJm' he
    obtain ⟨-, rs1, -, h1, hs1⟩ := hat J hJm
    obtain ⟨-, rs2, -, h2, -⟩ := hat J' hJm'
    rw [← he] at h2
    exact aInst_unique E J.path.length (le_refl _) h1 h2 hs1
  have hmap : (Js.map (·.path)).Nodup := List.Nodup.map_on hinj hnd
  have hsub : (Js.map (·.path)).toFinset ⊆
      (Finset.range (L.rows + 1)).image (fun j => I.path ++ [.label l, .position j]) := by
    intro x hx
    obtain ⟨J, hJm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨j, hp, hj⟩ := hpos J hJm
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hp.symm⟩
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hmap, List.length_map] at hc
  exact hc.trans (Finset.card_image_le.trans (by simp))

/-! ## The applications of a definition -/

/-- The entries of the table of applications have distinct pairs of a definition and a name
(`ApplicationsRep`: distinct keys, the third part `0`). -/
theorem app_pairs_nodup {rp : ir.program.Program} {t : eval.context.Tables}
    (h : ApplicationsRep rp t) :
    (t.application_of.entries.val.map fun e => (e.key.1.val, e.key.2.1.val)).Nodup := by
  set es := t.application_of.entries.val
  have hc0 : ∀ e ∈ es, e.key.2.2.val = 0 := by
    intro e he
    obtain ⟨k, hk⟩ := keyGet_of_mem he
    have := h.2 e.key.1.val e.key.2.1.val e.key.2.2.val
    rw [hk] at this
    exact this.1
  let f : eval.table.KeyEntry → Nat × Nat := fun e => (e.key.1.val, e.key.2.1.val)
  have hmap : es.map (fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) =
      (es.map f).map (fun p => (p.1, p.2, 0)) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp [f, hc0 e he]
  have := h.1.1
  rw [hmap] at this
  exact this.of_map _

/-- **The entries of the applications of the definition `d` that the evidence has are at most
`appsOf d`**: their names are distinct (`app_pairs_nodup`) and named in `appNames d`
(`mem_appNames`). -/
theorem appKeys_le (E : Env w A L) {es : List eval.table.KeyEntry}
    (hnd : (es.map fun e => (e.key.1.val, e.key.2.1.val)).Nodup) (d : Nat)
    (p : eval.table.KeyEntry → Prop)
    (hp : ∀ e ∈ es, p e → e.key.1.val = d ∧
      ∃ o x, w.ctx.evidence.application d e.key.2.1.val = some (o, x)) :
    (es.filter fun e => decide (p e)).length ≤ appsOf w.ctx.prog A d := by
  set F := es.filter fun e => decide (p e)
  have hF : (F.map fun e => (e.key.1.val, e.key.2.1.val)).Nodup :=
    List.Nodup.sublist ((List.filter_sublist (l := es)).map _) hnd
  have hFe : (F.map fun e => (e.key.1.val, e.key.2.1.val)) =
      (F.map fun e => e.key.2.1.val).map fun n => (d, n) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    have hpe := hp e (List.mem_of_mem_filter he) (by simpa using (List.mem_filter.mp he).2)
    simp [hpe.1]
  rw [hFe] at hF
  have hN : (F.map fun e => e.key.2.1.val).Nodup := hF.of_map _
  have hsub : (F.map fun e => e.key.2.1.val).toFinset ⊆ (appNames w.ctx.prog A d).toFinset := by
    intro n hn
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
    have hpe := hp e (List.mem_of_mem_filter he) (by simpa using (List.mem_filter.mp he).2)
    obtain ⟨o, x, hx⟩ := hpe.2
    exact List.mem_toFinset.mpr (mem_appNames E hx)
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hN, List.length_map] at hc
  exact hc.trans ((List.toFinset_card_le _).trans (appNames_length _ _ _).le)

end Lemma.Link.RoomCount
