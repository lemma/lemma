module
public import Proofs.QueryRenameStep

/-! `Step` at a place of the regions, renamed (`step_ren`): it reads places of the regions, gives an
outcome of the regions, and the renamed rule reads the renamed places in the renamed memo and gives
the renamed outcome. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

variable {fk : Key → Key} {K : Key → Prop}

theorem single_own {Φ : Frame} {e : Expr} (h : oF K Φ) : ∀ r ∈ [(⟨Φ, e⟩ : Place)], oP K r := by
  simp [oP, h]

theorem pair_own {Φ : Frame} {a b : Expr} (h : oF K Φ) :
    ∀ r ∈ [(⟨Φ, a⟩ : Place), ⟨Φ, b⟩], oP K r := by
  simp [oP, h]

theorem map_own {Φ : Frame} {es : List Expr} (h : oF K Φ) :
    ∀ r ∈ es.map (fun e => (⟨Φ, e⟩ : Place)), oP K r := by
  simp [oP, h]

theorem cons_own {π : Place} {rs : List Place} (h : oP K π) (hr : ∀ r ∈ rs, oP K r) :
    ∀ r ∈ π :: rs, oP K r := by
  intro r hr'
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact h
  · exact hr r hr'

theorem mapP (Φ : Frame) (es : List Expr) :
    (es.map fun e => (⟨Φ, e⟩ : Place)).map (rP fk) = es.map fun e => (⟨rF fk Φ, e⟩ : Place) := by
  simp

theorem asList_some {v : Value} {ts : List Thunk} (hv : v.asList? = some ts) :
    (rV fk v).asList? = some (ts.map (rT fk)) := by
  rw [asList_rV, hv]; rfl

theorem strict_ren (hk : ∀ k, fk (fk k) = k) {os : List Outcome} {f g : List Value → Option Outcome}
    {o : Outcome} (ho : strict os f = some o)
    (hf : ∀ vs, os.mapM Outcome.value? = some vs → g (vs.map (rV fk)) = (f vs).map (rO fk)) :
    strict (os.map (rO fk)) g = some (rO fk o) := by
  rw [strict_rO hk os f g hf, ho]; rfl

theorem junction_ren (hk : ∀ k, fk (fk k) = k) {b : Bool} {os : List Outcome} {o : Outcome}
    (ho : junction b os = some o) : junction b (os.map (rO fk)) = some (rO fk o) := by
  rw [junction_rO hk, ho]; rfl

theorem vals_own {os : List Outcome} (hos : ∀ x ∈ os, oO K x) {vs : List Value}
    (hvs : os.mapM Outcome.value? = some vs) : ∀ v ∈ vs, oV K v :=
  fun v hv => (oO_val K).1 (hos (.val v) (value_mem hvs hv))

/-- The rule of a place of the regions, renamed. -/
theorem step_ren {c : Ctx} (hL : Laws c fk K) {M : Memo} {π : Place} {rs : List Place}
    {o : Outcome} (h : Step c M π rs o) (hπ : oP K π) (hM : HM K M rs) :
    (∀ r ∈ rs, oP K r) ∧ oO K o ∧ Step c (rM fk M) (rP fk π) (rs.map (rP fk)) (rO fk o) := by
  have hk := hL.inv
  cases h with
  | boolean => exact ⟨by simp, by simp [oO_val, oV], .boolean⟩
  | number => exact ⟨by simp, by simp [oO_val, oV], .number⟩
  | text => exact ⟨by simp, by simp [oO_val, oV], .text⟩
  | @self Φ =>
    have hΦ : oF K Φ := hπ
    refine ⟨by simp, (oO_val K).2 ((oV_inst K _).2 (oF_instance K hΦ)), ?_⟩
    rw [rO_val, rV_inst, ← rF_instance]
    exact .self
  | @name Φ l D m o hD hm h =>
    have hΦ : oF K Φ := hπ
    have hp : oP K ⟨Φ.instance.frame l, m.expr⟩ := oI_frame K (oF_instance K hΦ) l
    refine ⟨fun r hr => by simp at hr; subst hr; exact hp, hM _ (by simp) hp _ h, ?_⟩
    have := Step.name (c := c) (M := rM fk M) (Φ := rF fk Φ) (l := l) (o := rO fk o)
      (by simpa using hD) hm (by simpa using rM_some hk h)
    simpa using this
  | @binder Φ k t rs o ht h =>
    have hΦ : oF K Φ := hπ
    obtain ⟨h1, h2⟩ := forces_own h (oF_binder K hΦ ht) hM
    exact ⟨h1, h2, .binder (by simp [ht]) (forces_ren hk h)⟩
  | @project Φ e l ds ty j D m o he hD hm h =>
    have hΦ : oF K Φ := hπ
    have hj : oI K j := (oV_inst K j).1 ((oO_val K).1 (hM ⟨Φ, e⟩ (by simp) hΦ _ he))
    have hp : oP K ⟨j.frame l, m.expr⟩ := oI_frame K hj l
    refine ⟨fun r hr => ?_, hM _ (by simp) hp _ h, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hΦ
      · exact hp
    · have := Step.project (c := c) (M := rM fk M) (Φ := rF fk Φ) (e := e) (l := l) (ds := ds)
        (ty := ty) (j := rI fk j) (o := rO fk o) (by simpa using rM_some hk he)
        (by simpa using hD) hm (by simpa using rM_some hk h)
      simpa using this
  | @projectNone Φ e l ds ty o he hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, e⟩ (by simp) hΦ _ he,
      .projectNone (rM_some hk he) ((noValue_rO _).2 hn)⟩
  | @apply Φ f n args =>
    have hΦ : oF K Φ := hπ
    have hpK := oI_path K (oF_instance K hΦ)
    refine ⟨by simp, ?_, ?_⟩
    · rw [oO_val, oV_inst, oI_mk]
      refine ⟨by rw [List.append_assoc]; exact hL.ext _ _ hpK, fun a ha => ?_⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact (oT_pending K _ _).2 hΦ
    · have hp := hL.app Φ.instance.path (.application n :: Φ.positions.map .position) hpK
      have := Step.apply (c := c) (M := rM fk M) (Φ := rF fk Φ) (f := f) (n := n) (args := args)
      simpa [hp, Function.comp_def] using this
  | @givenBound Φ l fb t rt o hb h =>
    have hΦ : oF K Φ := hπ
    obtain ⟨h1, h2⟩ := forces_own h (oI_arg K (oF_instance K hΦ) hb) hM
    exact ⟨h1, h2, .givenBound (by simp [rI_argument, hb]) (forces_ren hk h)⟩
  | @givenSupplied Φ l fb D m rv rr o hb hD hm hr h =>
    have hΦ : oF K Φ := hπ
    have := hL.req _ [.label l] (oI_path K (oF_instance K hΦ))
    rw [this] at hr
    cases hr
  | @givenFallback Φ l e o hb hr h =>
    have hΦ : oF K Φ := hπ
    have hpK := oI_path K (oF_instance K hΦ)
    exact ⟨single_own hΦ, hM ⟨Φ, e⟩ (by simp) hΦ _ h,
      .givenFallback (by simp [rI_argument, hb]) (by simpa using hL.req _ [.label l] (hL.keep _ hpK))
        (rM_some hk h)⟩
  | @givenPresent Φ l hb hr =>
    have hΦ : oF K Φ := hπ
    have hpK := oI_path K (oF_instance K hΦ)
    refine ⟨by simp, oO_raise K _ _ _, ?_⟩
    rw [← raise_rF' c Φ .present rfl]
    exact .givenPresent (by simp [rI_argument, hb]) (by simpa using hL.req _ [.label l] (hL.keep _ hpK))
  | @unit Φ fs os osS o h hs ho =>
    have hΦ : oF K Φ := hπ
    have hps : ∀ p ∈ fs.map (fun f => (⟨Φ, f.1⟩ : Place)), oP K p := fun p hp => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.mp hp
      exact hΦ
    have hos := gets_own h hps (hM.sub (fun r hr => List.mem_append_left _ hr))
    have hsz := sizePlaces_own (names := fs.map fun f => (f.2.1, f.2.2.1)) hos
    have hosS := gets_own hs hsz (hM.sub (fun r hr => List.mem_append_right _ hr))
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hps r hr
      · exact hsz r hr
    · refine oO_strict' K (fun x hx => ?_) ho (fun vs _ o' h' => oO_unitOut K h')
      rcases List.mem_append.mp hx with hx | hx
      · exact hos x hx
      · exact hosS x hx
    · have e1 : (fs.map fun f => (⟨Φ, f.1⟩ : Place)).map (rP fk) =
          fs.map fun f => (⟨rF fk Φ, f.1⟩ : Place) := by simp
      have g1 := gets_ren hk h
      have g2 := gets_ren hk hs
      rw [e1] at g1
      rw [← sizePlaces_rO] at g2
      have ho' := strict_ren hk ho (g := fun vs => unitOut c (rF fk Φ)
        (fs.map fun f => (f.2.1, f.2.2.1)) (fs.map fun f => f.2.2.2)
        (c.prog.factorsDim (fs.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))) (vs.drop fs.length))
        (fun vs _ => by rw [← List.map_drop]; exact unitOut_rV c Φ _ _ _ _)
      rw [List.map_append] at ho'
      rw [List.map_append, e1, ← sizePlaces_rO]
      exact Step.unit g1 g2 ho'
  | @sizeOf Φ m u D e oe o hΦe hD he h ho =>
    have hΦ : oF K Φ := hπ
    refine ⟨single_own hΦ, oO_sizeOut K ho, ?_⟩
    have hΦ' : rF fk Φ = (rF fk Φ).instance.sizeFrame := by
      rw [rF_instance]
      conv_lhs => rw [hΦe]
      exact rI_sizeFrame fk Φ.instance
    exact .sizeOf hΦ' (by simpa using hD) he (rM_some hk h) (by rw [sizeOut_rO, ho]; rfl)
  | @prim Φ op es os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (map_own hΦ) hM
    refine ⟨map_own hΦ, oO_strict' K hos ho (fun vs _ o' h' => oO_primOut K h'), ?_⟩
    have g := gets_ren hk h
    rw [mapP] at g ⊢
    exact .prim g (strict_ren hk ho (fun vs _ => primOut_rV c Φ op vs))
  | @range Φ lo hi os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (pair_own hΦ) hM
    exact ⟨pair_own hΦ, oO_strict' K hos ho (fun vs hvs o' h' => oO_rangeOut K hvs h'),
      .range (gets_ren hk h) (strict_ren hk ho (fun vs _ => rangeOut_rV vs))⟩
  | @lower Φ e os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (single_own hΦ) hM
    exact ⟨single_own hΦ, oO_strict' K hos ho (fun vs hvs o' h' => oO_endOut K hvs h'),
      .lower (gets_ren hk h) (strict_ren hk ho (fun vs _ => endOut_rV false vs))⟩
  | @upper Φ e os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (single_own hΦ) hM
    exact ⟨single_own hΦ, oO_strict' K hos ho (fun vs hvs o' h' => oO_endOut K hvs h'),
      .upper (gets_ren hk h) (strict_ren hk ho (fun vs _ => endOut_rV true vs))⟩
  | @member Φ x r os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (pair_own hΦ) hM
    exact ⟨pair_own hΦ, oO_strict' K hos ho (fun vs _ o' h' => oO_memberOut K h'),
      .member (gets_ren hk h) (strict_ren hk ho (fun vs _ => memberOut_rV vs))⟩
  | @and Φ es rs os o h ho =>
    have hΦ : oF K Φ := hπ
    obtain ⟨h1, -⟩ := getJunction_own h (map_own hΦ) hM
    refine ⟨h1, oO_junction K ho, ?_⟩
    have g := getJunction_ren hk h
    rw [mapP] at g
    exact .and g (junction_ren hk ho)
  | @or Φ es rs os o h ho =>
    have hΦ : oF K Φ := hπ
    obtain ⟨h1, -⟩ := getJunction_own h (map_own hΦ) hM
    refine ⟨h1, oO_junction K ho, ?_⟩
    have g := getJunction_ren hk h
    rw [mapP] at g
    exact .or g (junction_ren hk ho)
  | @choose Φ d bs ty rs o h =>
    have hΦ : oF K Φ := hπ
    obtain ⟨h1, h2⟩ := chooses_own h hΦ hM
    exact ⟨h1, h2, .choose (chooses_ren hk h)⟩
  | @violate Φ g es ty os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (map_own hΦ) hM
    refine ⟨map_own hΦ, oO_strict' K hos ho (fun vs _ o' h' => by
      simp only [Option.some.injEq] at h'; subst h'; exact oO_raise K _ _ _), ?_⟩
    have gg := gets_ren hk h
    rw [mapP] at gg ⊢
    exact .violate gg (strict_ren hk ho (fun vs _ => by simp [← raise_rF, rReq]))
  | @list Φ es ty =>
    have hΦ : oF K Φ := hπ
    refine ⟨by simp, ?_, ?_⟩
    · rw [oO_val, oV_list]
      intro t ht
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp ht
      exact (oT_pending K _ _).2 hΦ
    · have := Step.list (c := c) (M := rM fk M) (Φ := rF fk Φ) (es := es) (ty := ty)
      simpa [Function.comp_def] using this
  | @append Φ a b os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (pair_own hΦ) hM
    exact ⟨pair_own hΦ, oO_strict' K hos ho (fun vs hvs o' h' => oO_appendOut K hvs h'),
      .append (gets_ren hk h) (strict_ren hk ho (fun vs _ => appendOut_rV vs))⟩
  | @map Φ l body ts v hl hv =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    refine ⟨single_own hΦ, ?_, ?_⟩
    · rw [oO_val, oV_list]
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
      exact (oT_pending K _ _).2 (oF_extend K hΦ _ (hts _ (List.getElem_mem hi)) _)
    · have := Step.map (c := c) (M := rM fk M) (Φ := rF fk Φ) (body := body) (rM_some hk hl)
        (asList_some hv)
      rw [rO_val, rV_list, ← mapIdx_rT]
      exact this
  | @mapNone Φ l body o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl, .mapNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @filter Φ l cond ts os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    have hep := elementPlaces_own (op := .filter l cond) (e := cond) hΦ hts
    have hos := gets_own h hep (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    refine ⟨cons_own hΦ hep, ?_, ?_⟩
    · refine oO_strict' K hos ho (fun vs _ o' h' => ?_)
      simp only [Option.some.injEq] at h'
      subst h'
      rw [oO_val, oV_list]
      exact fun t ht => hts t (BoundProof.keep_sub t ht)
    · have g := gets_ren hk h
      rw [← elementPlaces_rT] at g
      rw [List.map_cons, ← elementPlaces_rT]
      exact .filter (rM_some hk hl) (asList_some hv) g
        (strict_ren hk ho (fun vs _ => by simp [keep_rT]))
  | @filterNone Φ l cond o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .filterNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @sort Φ l key dir ts os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    have hep := elementPlaces_own (op := .sort l key dir) (e := key) hΦ hts
    have hos := gets_own h hep (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    refine ⟨cons_own hΦ hep, ?_, ?_⟩
    · refine oO_strict' K hos ho (fun vs _ o' h' => ?_)
      simp only [Option.some.injEq] at h'
      subst h'
      rw [oO_val, oV_list]
      exact fun t ht => hts t (BoundProof.sortThunks_sub t ht)
    · have g := gets_ren hk h
      rw [← elementPlaces_rT] at g
      rw [List.map_cons, ← elementPlaces_rT]
      exact .sort (rM_some hk hl) (asList_some hv) g
        (strict_ren hk ho (fun vs _ => by simp [sortThunks_rT]))
  | @sortNone Φ l key dir o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .sortNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @find Φ l cond ts rs o v hl hv h =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    obtain ⟨h1, h2⟩ := finds_own h hΦ hts (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    exact ⟨cons_own hΦ h1, h2, .find (rM_some hk hl) (asList_some hv) (finds_ren hk h)⟩
  | @findNone Φ l cond o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .findNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @any Φ l cond ts rs os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    have hep := elementPlaces_own (op := .any l cond) (e := cond) hΦ hts
    obtain ⟨h1, -⟩ := getJunction_own h hep (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    refine ⟨cons_own hΦ h1, oO_junction K ho, ?_⟩
    have g := getJunction_ren hk h
    rw [← elementPlaces_rT] at g
    exact .any (rM_some hk hl) (asList_some hv) g (junction_ren hk ho)
  | @anyNone Φ l cond o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .anyNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @all Φ l cond ts rs os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    have hep := elementPlaces_own (op := .all l cond) (e := cond) hΦ hts
    obtain ⟨h1, -⟩ := getJunction_own h hep (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    refine ⟨cons_own hΦ h1, oO_junction K ho, ?_⟩
    have g := getJunction_ren hk h
    rw [← elementPlaces_rT] at g
    exact .all (rM_some hk hl) (asList_some hv) g (junction_ren hk ho)
  | @allNone Φ l cond o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .allNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @sum Φ l body ty ts os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    have hep := elementPlaces_own (op := .sum l body ty) (e := body) hΦ hts
    have hos := gets_own h hep (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    refine ⟨cons_own hΦ hep, oO_strict' K hos ho (fun vs _ o' h' => oO_sumOut K h'), ?_⟩
    have g := gets_ren hk h
    rw [← elementPlaces_rT] at g
    rw [List.map_cons, ← elementPlaces_rT]
    exact .sum (rM_some hk hl) (asList_some hv) g (strict_ren hk ho (fun vs _ => sumOut_rV c Φ ty vs))
  | @sumNone Φ l body ty o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .sumNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @product Φ l body ts os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    have hep := elementPlaces_own (op := .product l body) (e := body) hΦ hts
    have hos := gets_own h hep (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    refine ⟨cons_own hΦ hep, oO_strict' K hos ho (fun vs hvs o' h' => oO_productOut K hvs h'), ?_⟩
    have g := gets_ren hk h
    rw [← elementPlaces_rT] at g
    rw [List.map_cons, ← elementPlaces_rT]
    exact .product (rM_some hk hl) (asList_some hv) g
      (strict_ren hk ho (fun vs _ => productOut_rV c Φ vs))
  | @productNone Φ l body o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .productNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @top Φ l n os o h ho =>
    have hΦ : oF K Φ := hπ
    have hos := gets_own h (pair_own hΦ) hM
    exact ⟨pair_own hΦ, oO_strict' K hos ho (fun vs hvs o' h' => oO_topOut K hvs h'),
      .top (gets_ren hk h) (strict_ren hk ho (fun vs _ => topOut_rV c Φ vs))⟩
  | @first Φ l t ts rt o v hl hv h =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    obtain ⟨h1, h2⟩ := forces_own h (hts t (by simp)) (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    exact ⟨cons_own hΦ h1, h2, .first (rM_some hk hl) (asList_some hv) (forces_ren hk h)⟩
  | @firstEmpty Φ l v hl hv =>
    have hΦ : oF K Φ := hπ
    refine ⟨single_own hΦ, oO_raise K _ _ _, ?_⟩
    rw [← raise_rF' c Φ .listNotEmpty rfl]
    exact .firstEmpty (rM_some hk hl) (asList_some hv)
  | @firstNone Φ l o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .firstNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @last Φ l ts t rt o v hl hv ht h =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    obtain ⟨h1, h2⟩ := forces_own h (hts t (List.mem_of_getLast? ht))
      (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    exact ⟨cons_own hΦ h1, h2, .last (rM_some hk hl) (asList_some hv)
      (by rw [List.getLast?_map, ht]; rfl) (forces_ren hk h)⟩
  | @lastEmpty Φ l v hl hv =>
    have hΦ : oF K Φ := hπ
    refine ⟨single_own hΦ, oO_raise K _ _ _, ?_⟩
    rw [← raise_rF' c Φ .listNotEmpty rfl]
    exact .lastEmpty (rM_some hk hl) (asList_some hv)
  | @lastNone Φ l o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .lastNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @unique Φ l ts rs os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    obtain ⟨h1, h2⟩ := keys_own h hts (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    exact ⟨cons_own hΦ h1, oO_strict' K h2 ho (fun vs hvs o' h' => oO_keyedOut K hvs h'),
      .unique (rM_some hk hl) (asList_some hv) (keys_ren hk h)
        (strict_ren hk ho (fun vs _ => keyedOut_rV hk c Φ false vs))⟩
  | @uniqueNone Φ l o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .uniqueNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @index Φ l ts rs os o v hl hv h ho =>
    have hΦ : oF K Φ := hπ
    have hts := oV_asList K ((oO_val K).1 (hM ⟨Φ, l⟩ (by simp) hΦ _ hl)) hv
    obtain ⟨h1, h2⟩ := keys_own h hts (hM.sub (fun r hr => List.mem_cons_of_mem _ hr))
    exact ⟨cons_own hΦ h1, oO_strict' K h2 ho (fun vs hvs o' h' => oO_keyedOut K hvs h'),
      .index (rM_some hk hl) (asList_some hv) (keys_ren hk h)
        (strict_ren hk ho (fun vs _ => keyedOut_rV hk c Φ true vs))⟩
  | @indexNone Φ l o hl hn =>
    have hΦ : oF K Φ := hπ
    exact ⟨single_own hΦ, hM ⟨Φ, l⟩ (by simp) hΦ _ hl,
      .indexNone (rM_some hk hl) ((noValue_rO _).2 hn)⟩
  | @lookup Φ t ks os o h ho =>
    have hΦ : oF K Φ := hπ
    have hps : ∀ p ∈ (⟨Φ, t⟩ : Place) :: ks.map (fun e => (⟨Φ, e⟩ : Place)), oP K p := by
      simp [oP, hΦ]
    have hos := gets_own h hps hM
    refine ⟨hps, oO_strict' K hos ho (fun vs hvs o' h' => oO_lookupOut K hvs h'), ?_⟩
    have g := gets_ren hk h
    have e1 : ((⟨Φ, t⟩ : Place) :: ks.map fun e => (⟨Φ, e⟩ : Place)).map (rP fk) =
        (⟨rF fk Φ, t⟩ : Place) :: ks.map fun e => (⟨rF fk Φ, e⟩ : Place) := by simp
    rw [e1] at g ⊢
    refine .lookup g (strict_ren hk ho (fun vs hvs => lookupOut_rV c Φ vs (fun rows rest he => ?_)))
    have hmem : Value.keyed rows ∈ vs := by rw [he]; exact List.mem_cons_self
    exact ((oV_keyed K rows).1 (vals_own hos hvs _ hmem)).2

end Ren

end Lemma.Ir
