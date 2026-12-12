module
public import Proofs.Room.SuppliedConcrete
public import Proofs.Query.RoomCountPath
public import Proofs.Query.RoomCountSupKeys

/-! Membership of the instances reached by a unit walk in the supplied-read planner catalogue. -/

@[expose] public section

namespace Lemma.Ir.Room.SuppliedSites

open Classical Demand Ren FramesSitedProof QueryDepthW.Rank Lemma.Link.RoomCount

variable {w : World} {A : Annotations} {L : Limits}

theorem AppTail.prepend {P : Program} {A : Annotations} {d p g t : Nat} {k suffix last : Key}
    (tail : AppTail P A d (k ++ suffix) g last t) (hp : p < P.definitions.length)
    (edge : suffix ∈ steps P A false p d) : AppTail P A p k g last (t + 1) := by
  induction tail with
  | start => exact .next .start hp edge
  | next before hp' edge' ih => exact .next ih hp' edge'

theorem app_edge (E : Demand.Env w A L) {p n g : Nat} {o : Option Nat} {args : List (Nat × Expr)}
    (he : w.ctx.evidence.application p n = some (o, .apply g n args)) :
    [.application n] ∈ steps w.ctx.prog A false p g := by
  have hat : w.ctx.prog.ApplicationAt A p n o (.apply g n args) := by
    have h : w.ctx.prog.application w.ctx.ann p n = some (o, .apply g n args) := he
    rw [E.ann] at h
    exact Program.application_at E.shaped h
  obtain ⟨D, hD, ro, hr, -, occ, ho, -, hx, -⟩ := hat
  have hin : occ ∈ D.occs A p 0 :=
    List.mem_flatMap.mpr ⟨ro.2, List.mem_map.mpr ⟨ro, hr, rfl⟩, ho⟩
  simp only [steps, hD, Bool.false_eq_true, ↓reduceIte, List.mem_map]
  exact ⟨n, List.mem_filterMap.mpr ⟨occ, hin, by simp [hx]⟩, rfl⟩

/-- Decompose the path at the last zero. Walking backwards across an application increases
the available rank. Walking backwards across a row consumes exactly one row of the key. -/
theorem route_tail (E : Demand.Env w A L) {r : Key → Option ReqVal} {ch : Key → Key}
    (rows : List (Key × Nat)) (hr : ∀ k n, r k = some (.rows n) → (k,n) ∈ rows) :
    ∀ len k d, k.length ≤ len → KeyOK w A r ch k → w.ctx.evidence.site (zeroToOne k) = some d →
      ∀ g last t, AppTail w.ctx.prog A d k g last t → t ≤ w.ctx.prog.dnum A d →
        ∃ j ≤ Key.rows k, Route w.ctx.prog A (concreteKeys w.ctx.prog A rows) j g last := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro k d hlen hk hs g last t tail ht
    obtain ⟨hd, casesK⟩ := ck_cases E hk hs
    have htd := ht.trans_lt (w.ctx.prog.dnum_lt_length E.scope hd)
    rcases casesK with ⟨rfl, rfl⟩ | ⟨p, n, dp, o, args, rfl, hsp, ha⟩ |
      ⟨hroot, -, -, -⟩ | ⟨p, l, j, cnt, rfl, hl, hj, hR⟩
    · exact ⟨0, Nat.zero_le _, .known (tail.mem (by simp [concreteSeeds]) htd)⟩
    · obtain ⟨D, hD, -, hlt⟩ := mem_appN E ha
      have htl : t + 1 ≤ w.ctx.prog.dnum A dp := by omega
      obtain ⟨z, hz, hzR⟩ := ih p.length (by simp at hlen; omega) p dp le_rfl
        (hk.prefix (List.prefix_append _ _)) hsp g last (t+1)
        (tail.prepend (List.getElem?_eq_some_iff.mp hD).1 (app_edge E ha)) htl
      exact ⟨z, by simpa only [finC_rows_app] using hz, hzR⟩
    · obtain ⟨p, l, rfl⟩ := hroot.shape
      obtain ⟨dp, D, m, hsp, hD, hm, hg, hty⟩ := site_root hs
      have hp := (List.getElem?_eq_some_iff.mp hD).1
      obtain ⟨z, hz, hzR⟩ := ih p.length (by simp at hlen; omega) p dp le_rfl
        (hk.prefix (List.prefix_append _ _)) hsp dp p 0 .start (Nat.zero_le _)
      have hedge : [.label l, .position 0] ∈ steps w.ctx.prog A true dp d := by
        simp only [steps, hD, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨m, ⟨List.mem_of_find?_eq_some hm, hg, hty⟩, by simp [show m.label = l by simpa using List.find?_some hm]⟩
      exact ⟨z+1, by rw [finC_rows_row]; omega, .row hzR hp hedge tail htd⟩
    · have hpos := mem_positiveRows (hr _ _ hl) hj
      have hseed : p ++ [.label l, .position (j + 1)] ∈ concreteSeeds w.ctx.prog A rows d := by
        apply List.mem_append_right
        simpa [hR] using hpos
      exact ⟨0, Nat.zero_le _, .known (tail.mem hseed htd)⟩

/-- Every sited instance reached on a unit walk has a route to its exact full key. -/
theorem reached_route (E : Demand.Env w A L) (rows : List (Key × Nat))
    (hr : ∀ k n, w.ctx.req k = some (.rows n) → (k,n) ∈ rows)
    {k : Key} {i : Instance} {rs : List Place} (hi : AInstanceAt w k i rs) (hs : Sited w k) :
    ∃ j ≤ w.rowLimit, Route w.ctx.prog A (concreteKeys w.ctx.prog A rows) j i.definition k := by
  have hip := Demand.aInst_path hi
  have hP : PathOK w A w.ctx.req i.path := (aInst_hold E (worldCheck_kc E (fun _ _ h => h)) hi hs).1.holds.2.2
  rw [hip] at hP
  have hk : KeyOK w A w.ctx.req id k :=
    ⟨fun n hn => by obtain ⟨h, -, hl⟩ := globalRoot_good E hi hs hn; exact ⟨h, rfl, hl⟩, hP.req, hP.opn⟩
  obtain ⟨d, hd⟩ := sited_iff.mp hs
  have hgi := chain_good E hi hs
  have hsite := hgi.2.2.1 d (zeroToOne k) (matches_zeroToOne _) hd
  obtain ⟨j, hj, hR⟩ := route_tail E rows hr k.length k d le_rfl hk hd d k 0 .start (Nat.zero_le _)
  have hkN : Key.rows k ≤ w.rowLimit := by
    rw [← hip]
    cases hgi.1 with
    | mk h _ => exact h
  exact ⟨j, hj.trans hkN, hsite ▸ hR⟩

end Lemma.Ir.Room.SuppliedSites
