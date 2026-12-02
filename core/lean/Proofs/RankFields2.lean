module
public import Proofs.RankFields
public import Proofs.RankFamF2
public import Proofs.RankFamC2

/-! The places that the walk to an instance at a path reads are ranked (`Ranked`, `InstanceAt`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem occR_child {P : Program} {A : Annotations} {d : Nat} {ow : Option Nat} {e : Expr} {a : Ann}
    (hF : Ann.Fits a e) (ho : OccR P A d ⟨d, []⟩ [] [] [] ow e a) {F : Nat}
    {c : Expr × Ann × Nat × Bool} (hc : c ∈ Expr.children F false a e) (hfl : c.2.2.2 = false) :
    OccR P A d ⟨d, []⟩ [] [] [] ow c.1 c.2.1 := by
  have hpart := Expr.children_part hc
  cases hb : e.bodyOp? with
  | some v =>
    obtain ⟨l, b⟩ := v
    have hp := Expr.parts_of_bodyOp hb
    obtain ⟨al, ab, hap⟩ : ∃ al ab, a.parts = [al, ab] := by
      cases hF with
      | node hl _ =>
        rw [hp] at hl
        obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hl
        exact ⟨x, y, hxy⟩
    unfold Expr.children at hc
    simp only [hb, hp, hap] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact OccR.operand ho hb hap
    · simp at hfl
  | none =>
    by_cases hg : e.IsGiven
    · obtain ⟨l, fb, rfl⟩ : ∃ l fb, e = Expr.given l fb := by
        cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hg (by simp [Expr.IsGiven])
      exact OccR.fallback ho (by simpa [Expr.parts] using hpart)
    · exact OccR.part ho hpart hb hg

theorem occFuel_occR {P : Program} {A : Annotations} {d : Nat} {ow : Option Nat} :
    ∀ (n : Nat) (e : Expr) (F : Nat) (a : Ann), Ann.Fits a e →
      OccR P A d ⟨d, []⟩ [] [] [] ow e a →
      ∀ x ∈ Expr.occFuel n F false a e, x.2.2.1 = false →
        OccR P A d ⟨d, []⟩ [] [] [] ow x.1 x.2.2.2
  | 0, e, F, a, _, _, x, h, _ => by simp [Expr.occFuel] at h
  | k + 1, e, F, a, hF, ho, x, h, hx => by
    rw [Expr.occFuel_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ho
    · obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp h
      have hfl : c.2.2.2 = false := by
        by_contra hne
        have : c.2.2.2 = true := by simpa using hne
        rw [this] at hxc
        rw [Expr.occFuel_flag_true k _ _ _ x hxc] at hx
        exact absurd hx (by simp)
      exact occFuel_occR k c.1 _ c.2.1 (Expr.fits_child hF hc) (occR_child hF ho hc hfl) x
        (by rw [hfl] at hxc; exact hxc) hx

/-- An occurrence that no list operator's body holds, of a root of a definition, is tied. -/
theorem occR_of_occ {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat}
    {D : Definition} (hD : c.prog.definitions[d]? = some D) {r : Option Nat × Expr × Ann}
    (hr : r ∈ D.rootsOf A d) {o : Expr × Nat × Bool × Ann} (ho : o ∈ Expr.occ 0 r.2.2 r.2.1)
    (hfl : o.2.2.1 = false) : OccR c.prog A d ⟨d, []⟩ [] [] [] r.1 o.1 o.2.2.2 := by
  have hfit := hS.planned.haccepted.hshaped d D hD r.2 (List.mem_map_of_mem hr)
  have hroot : OccR c.prog A d ⟨d, []⟩ [] [] [] r.1 r.2.1 r.2.2 := by
    unfold Definition.rootsOf at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
      exact OccR.member hD hm
    · obtain ⟨t, ht, hr'⟩ := List.mem_flatMap.mp hr
      obtain ⟨r', hr'', rfl⟩ := List.mem_map.mp hr'
      exact OccR.size hD ht hr''
  exact occFuel_occR _ r.2.1 0 r.2.2 hfit hroot o ho hfl

/-- The place of an application, in the frame of the member it is in, is tied. -/
theorem appPlace_tied {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {i : Instance}
    {n : Nat} {l : Option Nat} {f : Nat} {args : List (Nat × Expr)}
    (happ : c.evidence.application i.definition n = some (l, .apply f n args)) :
    TiedP c A ⟨i.frameOf l, .apply f n args⟩ := by
  obtain ⟨D, hD, r, hr, hrl, o, ho, hfl, hoe, f', args', he⟩ :=
    (hS.agrees.2.2 i.definition n l (.apply f n args)).mp happ
  have hocc := occR_of_occ hS hD hr ho hfl
  rw [hoe, hrl] at hocc
  exact ⟨_, _, Ctx.tied_of_occ (c := c) (A := A) (π := ⟨i.frameOf l, .apply f n args⟩)
    (fun m u h => by cases h) rfl hocc⟩

theorem InstanceAt.path_eq {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : i.path = q := by
  induction h with
  | root hq => simp [Instance.path, hq]
  | app _ _ _ hp _ _ => exact hp
  | row _ _ _ _ _ _ hp _ _ => exact hp

/-- The instance that the walk finds is good, and as a request makes it. -/
theorem instanceAt_good {c : Ctx} {A : Annotations} {L : Limits} {M : Memo} (hS : Setup c A L)
    (hM : MemoR c A M) {q : Key} {j : Instance} {rs : List Place} (h : InstanceAt c M q j rs) :
    ∃ S : Frame → Prop, (∀ Ψ, S Ψ → FrameClosed c A S Ψ) ∧ S j.sizeFrame ∧ InstReq c j := by
  induction h with
  | root hq =>
    have hi : InstTy c.prog A c.rootInstance := InstTy.mk (by simp) (by simp)
    obtain ⟨S, hS0, hcl⟩ := RankFamC.frameRk_noArgs (c := c) (A := A) (i := c.rootInstance) rfl
      (root_instReq hS) hi (fun d hd => (((Ctx.sitesRight c) _ _).mp hd).root_eq rfl)
    exact ⟨S, hcl, hS0, root_instReq hS⟩
  | app hi he h hp hq ih =>
    obtain ⟨-, -, hrv⟩ := hM _ _ h
    obtain ⟨S, hcl, hv⟩ := hrv _ rfl
    obtain ⟨hSj, hr⟩ := hv.inst_good
    exact ⟨S, hcl, hSj, hr⟩
  | row hi hD hmm hm ht h hp hq ih =>
    obtain ⟨-, -, hrv⟩ := hM _ _ hm
    obtain ⟨S1, hcl1, hv1⟩ := hrv _ rfl
    obtain ⟨S, κ', hcl, hv⟩ := Forces.rank h (hv1.thunk rfl (List.mem_of_getElem? ht)) hcl1 hM
    obtain ⟨hSj, hr⟩ := hv.inst_good
    exact ⟨S, hcl, hSj, hr⟩

theorem Ctx.tiedP_sizeOf {c : Ctx} {A : Annotations} {j : Instance} {m u : Nat} {D : Definition}
    {e : Expr} (hD : c.prog.definitions[j.definition]? = some D) (he : D.size m u = some e) :
    TiedP c A ⟨j.sizeFrame, .sizeOf m u⟩ := by
  obtain ⟨t, htb, row, hr, h1, h2, -⟩ := Definition.size_mem he
  have hocc' : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
      j.sizeFrame.operators j.sizeFrame.owner (.sizeOf m u) (.node 0 0 0 0 []) := by
    rw [← h1, ← h2]
    exact OccR.sizeOf hD htb hr
  exact ⟨_, _, j.definition, _, _, [], _, rfl, hocc', ⟨rfl, rfl⟩⟩

/-- The application that the walk reads. -/
theorem rf_suppliedApp {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (l : Nat) (fb : Option Expr) (rv : ReqVal) (M : Memo) (hI : RInv c A M ⟨Φ, .given l fb⟩)
    (q p : Key) (i : Instance) (rs : List Place) (n : Nat) (l' : Option Nat) (f : Nat)
    (args : List (Nat × Expr)) (hreq : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hn : ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)), rv.HasAmount n fs ∧ q ∈ fs.map (·.1))
    (hi : InstanceAt c M p i rs)
    (happ : c.evidence.application i.definition n = some (l', .apply f n args)) :
    c.Lower A ⟨i.frameOf l', .apply f n args⟩ ⟨Φ, .given l fb⟩ ∧
      RkP c A ⟨i.frameOf l', .apply f n args⟩ := by
  obtain ⟨S, hcl, hSi, -⟩ := instanceAt_good hS hI.2 hi
  exact ⟨Ctx.lower_suppliedApp hreq hn, RkP.of_good (appPlace_tied hS happ)
    (FrameRk.move ⟨S, hSi, hcl⟩ rfl rfl)⟩

/-- The member that the walk reads in the instance of a row member. -/
theorem rf_suppliedRow {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (l : Nat) (fb : Option Expr) (rv : ReqVal) (M : Memo) (hI : RInv c A M ⟨Φ, .given l fb⟩)
    (q p : Key) (i : Instance) (rs : List Place) (l' : Nat) (D : Definition) (m : MemberDecl)
    (hreq : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hn : ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)), rv.HasAmount n fs ∧ q ∈ fs.map (·.1))
    (hi : InstanceAt c M p i rs) (hD : c.prog.definitions[i.definition]? = some D)
    (hm : D.member l' = some m)
    (hrow : (∃ k, c.req (p ++ [.label l']) = some (.rows k)) ∨
      (c.req (p ++ [.label l']) = none ∧ m.expr = .given l' none))
    (harg : i.argument l' = none) :
    c.Lower A ⟨i.frame l', m.expr⟩ ⟨Φ, .given l fb⟩ ∧ RkP c A ⟨i.frame l', m.expr⟩ := by
  obtain ⟨S, hcl, hSi, hreqi⟩ := instanceAt_good hS hI.2 hi
  have hp := hi.path_eq
  have hg : ∃ fb', m.expr = .given l' fb' := by
    rcases hrow with ⟨k, hk⟩ | ⟨-, hg⟩
    · exact (hreqi.2 l' (by rw [hp, hk]; simp)).2 D m hD hm
    · exact ⟨none, hg⟩
  exact ⟨Ctx.lower_suppliedRow hreq hn hp harg hrow hg,
    RkP.of_good (Ctx.tiedP_member hD hm (hS.member_not_sizeOf hD hm))
      (FrameRk.move ⟨S, hSi, hcl⟩ rfl rfl)⟩

/-- The size of a unit that a supplied amount names. -/
theorem rf_suppliedSize {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) (Φ : Frame)
    (l : Nat) (fb : Option Expr) (rv : ReqVal) (M : Memo) (hI : RInv c A M ⟨Φ, .given l fb⟩)
    (q : Key) (j : Instance) (rs : List Place) (m u dd : Nat) (e : Expr)
    (hreq : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hn : ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)) (k : Int), rv.HasAmount n fs ∧ (q, m, u, k) ∈ fs)
    (hj : InstanceAt c M q j rs) (he : (c.prog.definitions[dd]?).bind (·.size m u) = some e)
    (hlt : c.evidence.unit dd m u < c.evidence.member Φ.instance.definition l)
    (hjd : j.definition = dd) :
    c.Lower A ⟨j.sizeFrame, .sizeOf m u⟩ ⟨Φ, .given l fb⟩ ∧
      RkP c A ⟨j.sizeFrame, .sizeOf m u⟩ := by
  obtain ⟨S, hcl, hSj, -⟩ := instanceAt_good hS hI.2 hj
  obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
  rw [← hjd] at hD
  exact ⟨Ctx.lower_suppliedSize hS hreq hn hjd he hlt hI.1.rk.1,
    Ctx.tiedP_sizeOf hD hsz, FrameRk.tiedTy (c := c) (A := A) (Φ := j.sizeFrame) ⟨S, hSj, hcl⟩ _,
    ⟨S, hSj, hcl⟩⟩

end Lemma.Ir
