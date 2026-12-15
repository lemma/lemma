module
public import Proofs.QueryWorldTSParts

/-! Part TS of the finite world (`sim_plan.md` section F): the rules of `and`, `or`, `choose` and
`append` (`Fam.logic`), of `map`, `filter` and `sort` (`Fam.iter`), and of `sum` and `product`
(`Fam.fold`) read well-typed places and give values that are not rigid only of the types of their
expressions. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Helpers -/

/-- A place that is no place of a size has a principal typing. -/
theorem typedP_of (H : Hyp w A L) {π : Place} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A π d Γ ns a) (hn : ¬ π.expr.IsSizeOf) :
    ∃ T, TypedP w.ctx.prog Γ π.expr T := by
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns π.expr a H.setup hP.1 hn
  obtain ⟨T0, -, hP0⟩ := Typed.principal hT
  exact ⟨T0, hP0⟩

theorem not_rigid_of_asList {v : Value} {ts : List Thunk} (hv : v.asList? = some ts) :
    ¬ v.Rigid := fun h => by
  rw [Value.Rigid.asList_none h] at hv
  cases hv

/-- The elements of the value of a list operand that `OutOK` types. -/
theorem operand_elems {Φ : Frame} {l : Expr} {v : Value} {ts : List Thunk}
    (hr : OutOK w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) {d : Nat} {Γ : Scope}
    {ns : List Nat} {al : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, l⟩ d Γ ns al) {E : Elem}
    (hl : Typed w.ctx.prog Γ l (.list E)) :
    ts.length ≤ al.length ∧ ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0 :=
  valTyW_elems (hr v rfl (not_rigid_of_asList hv) d Γ ns al hP _ hl) hv

theorem mem_elementPlaces {op : Expr} {Φ : Frame} {ts : List Thunk} {b : Expr} {r : Place}
    (h : r ∈ elementPlaces op Φ ts b) : ∃ t ∈ ts, ∃ j, r = ⟨Φ.extend op t (j + 1), b⟩ := by
  unfold elementPlaces at h
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp h
  exact ⟨_, List.getElem_mem hi, i, rfl⟩

/-- The place of an element of a list with a body of a type of an element. -/
theorem readConcl_element (H : Hyp w A L) {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a)
    (hb : e.bodyOp? = some (l, b)) {E E' : Elem} (hl : Typed w.ctx.prog Γ l (.list E))
    (hbT : Typed w.ctx.prog (Γ.push (.elem E)) b (.elem E')) {op : Expr} {ts : List Thunk}
    (hts : ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0) {r : Place}
    (hr : r ∈ elementPlaces op Φ ts b) : ReadConcl w A ⟨Φ, e⟩ r Γ := by
  obtain ⟨t, ht, j, rfl⟩ := mem_elementPlaces hr
  obtain ⟨ab, hab⟩ := placed_body H hP hb hl hbT (hts t ht) (Nat.succ_ne_zero j)
  exact readConcl_elem hab hbT

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | _, _, .nil, y, hy => by simp at hy
  | _, _, .cons (a := x) h t, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self .., h⟩
    · obtain ⟨x', hx', hR⟩ := forall₂_mem_right t y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hR⟩

theorem getJunction_sub {M : Memo} {b : Bool} :
    ∀ {ps rs : List Place} {os : List Outcome}, GetJunction M b ps rs os → ∀ r ∈ rs, r ∈ ps
  | _, _, _, .nil, r, hr => by simp at hr
  | _, _, _, .hit _ _, r, hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact List.mem_cons_self ..
  | _, _, _, .next _ _ h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (getJunction_sub h r hr)

/-- A sublist of the elements of a list operand, within its length, as the value of a list
operator with a body whose type is the list type of its operand. -/
theorem outOK_sublist (H : Hyp w A L) {Φ : Frame} {e l b : Expr} {v : Value} {ts us : List Thunk}
    (hbo : e.bodyOp? = some (l, b)) (hr : OutOK w A ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hsub : ∀ t ∈ us, t ∈ ts) (hlen : us.length ≤ ts.length)
    (hT : ∀ Γ T0, TypedP w.ctx.prog Γ e T0 → ∃ E, T0 = .list E ∧ Typed w.ctx.prog Γ l (.list E))
    (hself : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a →
      ∀ x y, a.parts = [x, y] → x.length ≤ a.length) :
    OutOK w A ⟨Φ, e⟩ (.val (.list us)) := by
  refine outOK_of (fun v' hv' _ d Γ ns a hP T0 hT0 => ?_)
  cases hv'
  obtain ⟨E, rfl, hlT⟩ := hT Γ T0 hT0
  obtain ⟨al, ab, hp, hal⟩ := occ_operand H hP.1 hbo
  have hl := hself d Γ ns a hP al ab hp
  obtain ⟨h1, h2⟩ := operand_elems hr hv ⟨hal, hP.2⟩ hlT
  exact ValTyW.list (by omega) (fun t ht => h2 t (hsub t ht))

/-! ## `and`, `or`, `choose`, `append` -/

theorem stepOK_and (H : Hyp w A L) {M : Memo} {Φ : Frame} {es : List Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .and es⟩ rs o) : StepOK w A M ⟨Φ, .and es⟩ rs o := by
  intro _
  cases h with
  | and hG ho =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOK_rigid (QuerySimStepList.junction_scalar ho)⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (getJunction_sub hG r hr')
    exact readConcl_part H hP (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (by simpa [Expr.parts] using hx) (fun hfl => by simp [Place.Flows] at hfl)

theorem stepOK_or (H : Hyp w A L) {M : Memo} {Φ : Frame} {es : List Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .or es⟩ rs o) : StepOK w A M ⟨Φ, .or es⟩ rs o := by
  intro _
  cases h with
  | or hG ho =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOK_rigid (QuerySimStepList.junction_scalar ho)⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (getJunction_sub hG r hr')
    exact readConcl_part H hP (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (by simpa [Expr.parts] using hx) (fun hfl => by simp [Place.Flows] at hfl)

/-- What `choose` reads: its default, its conditions and its bodies. -/
theorem chooses_reads {M : Memo} {Φ : Frame} {dd : Expr} :
    ∀ {rest : List (Expr × Expr)} {rs : List Place} {o : Outcome}, Chooses M Φ rest dd rs o →
      ∀ r ∈ rs, ∃ x, r = ⟨Φ, x⟩ ∧ (x = dd ∨ ∃ y, (x, y) ∈ rest ∨ (y, x) ∈ rest)
  | _, _, _, .default _, r, hr => by
    simp only [List.mem_singleton] at hr
    exact ⟨dd, hr, Or.inl rfl⟩
  | _, _, _, .isTrue (cond := c) (body := b) _ _, r, hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨c, rfl, Or.inr ⟨b, Or.inl (List.mem_cons_self ..)⟩⟩
    · exact ⟨b, rfl, Or.inr ⟨c, Or.inr (List.mem_cons_self ..)⟩⟩
  | _, _, _, .isFalse (cond := c) (body := b) _ h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨c, rfl, Or.inr ⟨b, Or.inl (List.mem_cons_self ..)⟩⟩
    · obtain ⟨x, hx, hx'⟩ := chooses_reads h r hr
      refine ⟨x, hx, ?_⟩
      rcases hx' with hx' | ⟨y, hy | hy⟩
      · exact Or.inl hx'
      · exact Or.inr ⟨y, Or.inl (List.mem_cons_of_mem _ hy)⟩
      · exact Or.inr ⟨y, Or.inr (List.mem_cons_of_mem _ hy)⟩
  | _, _, _, .other (cond := c) (body := b) _ _, r, hr => by
    simp only [List.mem_singleton] at hr
    exact ⟨c, hr, Or.inr ⟨b, Or.inl (List.mem_cons_self ..)⟩⟩

/-- What `choose` gives: the outcome of its default or of a body that it reads, or no value. -/
theorem chooses_out {M : Memo} {Φ : Frame} {dd : Expr} :
    ∀ {rest : List (Expr × Expr)} {rs : List Place} {o : Outcome}, Chooses M Φ rest dd rs o →
      o.NoValue ∨ ∃ x, (⟨Φ, x⟩ : Place) ∈ rs ∧ M ⟨Φ, x⟩ = some o ∧
        (x = dd ∨ ∃ c, (c, x) ∈ rest)
  | _, _, _, .default h => Or.inr ⟨dd, List.mem_singleton_self _, h, Or.inl rfl⟩
  | _, _, _, .isTrue (cond := c) (body := b) _ h => Or.inr ⟨b, by simp, h,
      Or.inr ⟨c, List.mem_cons_self ..⟩⟩
  | _, _, _, .isFalse _ h => by
    rcases chooses_out h with hn | ⟨x, hx, hm, hx'⟩
    · exact Or.inl hn
    · refine Or.inr ⟨x, List.mem_cons_of_mem _ hx, hm, ?_⟩
      rcases hx' with hx' | ⟨c, hc⟩
      · exact Or.inl hx'
      · exact Or.inr ⟨c, List.mem_cons_of_mem _ hc⟩
  | _, _, _, .other _ hn => Or.inl hn

/-- The rule of `choose`, for any predicate `R`. -/
theorem stepOKP_choose (H : Hyp w A L) {R : Value → Prop} {M : Memo} {Φ : Frame} {dd : Expr}
    {bs : List (Expr × Expr)}
    {ty : Ty} {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .choose dd bs ty⟩ rs o) :
    StepOKP R w A M ⟨Φ, .choose dd bs ty⟩ rs o := by
  intro hr
  have hn : (Expr.choose dd bs ty).bodyOp? = none := by simp [Expr.bodyOp?]
  have hg : ¬ (Expr.choose dd bs ty).IsGiven := by simp [Expr.IsGiven]
  cases h with
  | choose hC =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, ?_⟩
    · obtain ⟨x, rfl, hx⟩ := chooses_reads hC r hr'
      have hxp : x ∈ (Expr.choose dd bs ty).parts := by
        simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
        rcases hx with rfl | ⟨y, hy | hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨(x, y), List.mem_reverse.mp hy, by simp⟩
        · exact Or.inr ⟨(y, x), List.mem_reverse.mp hy, by simp⟩
      refine readConcl_part H hP hn hg hxp (fun hfl T0 hT0 => ?_)
      have hfl' : x = dd ∨ x ∈ bs.map (·.2) := hfl.2
      cases hT0 with
      | choose hd hc hb hw =>
        rcases hfl' with rfl | hx'
        · exact ⟨_, hd, fun _ h => h⟩
        · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hx'
          exact ⟨_, hb b hb', fun _ h => h⟩
    · rcases chooses_out hC with hnv | ⟨x, hx, hm, hx'⟩
      · exact fun v hv _ => (hnv v hv).elim
      · have hox := hr _ hx _ hm
        refine outOKP_of (fun v hv hrig d Γ ns a hP T0 hT0 => ?_)
        subst hv
        cases hT0 with
        | choose hd hc hb hw =>
          have hl := PlacedFramed.ann_parts infra H.setup hP.1
          obtain ⟨ad, ys, hay⟩ : ∃ ad ys, a.parts = ad :: ys := by
            cases hh : a.parts with
            | nil => simp [hh, Expr.parts] at hl
            | cons ad ys => exact ⟨ad, ys, rfl⟩
          have hself : (∀ x, a.parts[0]? = some x → x.length ≤ a.length) ∧
              ∀ j x, a.parts[2 + 2 * j]? = some x → x.length ≤ a.length := occ_self H hP.1
          have hlys : ys.length = (bs.flatMap fun b => [b.1, b.2]).length := by
            simp only [hay, Expr.parts, List.length_cons] at hl
            omega
          have hzip : ∀ x y, (x, y) ∈ (bs.flatMap fun b => [b.1, b.2]).zip ys →
              (x, y) ∈ (Expr.choose dd bs ty).parts.zip a.parts := by
            intro x y h
            rw [hay]
            simp only [Expr.parts, List.zip_cons_cons]
            exact List.mem_cons_of_mem _ h
          rcases hx' with rfl | ⟨c, hc'⟩
          · have hdmem : (x, ad) ∈ (Expr.choose x bs ty).parts.zip a.parts := by
              rw [hay]; simp [Expr.parts]
            have hv := hox v rfl hrig d Γ ns ad ⟨Occ.part hP.1 hdmem hn hg, hP.2⟩ _ hd
            exact valTyW_mono hv (hself.1 ad (by simp [hay]))
          · have hcr : (c, x) ∈ bs := List.mem_reverse.mp hc'
            obtain ⟨ca, ba, j, -, h2, h3⟩ := FLogic.choose_parts hlys _ hcr
            have hbl : ba.length ≤ a.length := by
              refine hself.2 j ba ?_
              rw [hay, show 2 + 2 * j = (2 * j + 1) + 1 by omega]
              exact h3
            have hv := hox v rfl hrig d Γ ns ba
              ⟨Occ.part hP.1 (hzip _ _ h2) hn hg, hP.2⟩ _ (hb _ hcr)
            exact valTyW_mono hv hbl

theorem stepOK_choose (H : Hyp w A L) {M : Memo} {Φ : Frame} {dd : Expr} {bs : List (Expr × Expr)}
    {ty : Ty} {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .choose dd bs ty⟩ rs o) :
    StepOK w A M ⟨Φ, .choose dd bs ty⟩ rs o :=
  stepOKP_choose H h

theorem stepOK_append (H : Hyp w A L) {M : Memo} {Φ : Frame} {x y : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .append x y⟩ rs o) :
    StepOK w A M ⟨Φ, .append x y⟩ rs o := by
  intro hr
  have hn : (Expr.append x y).bodyOp? = none := by simp [Expr.bodyOp?]
  have hg : ¬ (Expr.append x y).IsGiven := by simp [Expr.IsGiven]
  cases h with
  | append hG ho =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · refine readConcl_part H hP hn hg (by simp [Expr.parts]) (fun _ T0 hT0 => ?_)
        cases hT0 with
        | append ha hb hw => exact ⟨_, ha, fun _ h => h⟩
      · refine readConcl_part H hP hn hg (by simp [Expr.parts]) (fun _ T0 hT0 => ?_)
        cases hT0 with
        | append ha hb hw => exact ⟨_, hb, fun _ h => h⟩
    · rcases FLogic.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hvs, hap⟩
      · exact outOK_violation
      · obtain ⟨va, vb, t1, t2, rfl, hva, hvb, rfl⟩ := FLogic.appendOut_cases hap
        have hF := FLogic.Gets.values hG hvs
        cases hF with
        | cons h1 t =>
          cases t with
          | cons h2 _ =>
            have hoa := hr _ (by simp) _ h1
            have hob := hr _ (by simp) _ h2
            refine outOK_of (fun v hv _ d Γ ns a hP T0 hT0 => ?_)
            cases hv
            cases hT0 with
            | append hxT hyT hw =>
              have hl := PlacedFramed.ann_parts infra H.setup hP.1
              obtain ⟨pa, pb, hay⟩ : ∃ pa pb, a.parts = [pa, pb] :=
                List.length_eq_two.mp (by simpa [Expr.parts] using hl)
              have hlen : pa.length + pb.length ≤ a.length := occ_self H hP.1 pa pb hay
              have hmx : (x, pa) ∈ (Expr.append x y).parts.zip a.parts := by
                rw [hay]; simp [Expr.parts]
              have hmy : (y, pb) ∈ (Expr.append x y).parts.zip a.parts := by
                rw [hay]; simp [Expr.parts]
              obtain ⟨l1, e1⟩ := valTyW_elems (hoa va rfl (not_rigid_of_asList hva) d Γ ns pa
                ⟨Occ.part hP.1 hmx hn hg, hP.2⟩ _ hxT) hva
              obtain ⟨l2, e2⟩ := valTyW_elems (hob vb rfl (not_rigid_of_asList hvb) d Γ ns pb
                ⟨Occ.part hP.1 hmy hn hg, hP.2⟩ _ hyT) hvb
              refine ValTyW.list (by simp only [List.length_append]; omega) ?_
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · exact e1 t ht
              · exact e2 t ht

theorem stepOK_logic (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.logic e) : StepOK w A M ⟨Φ, e⟩ rs o := by
  cases e with
  | and es => exact stepOK_and H h
  | or es => exact stepOK_or H h
  | choose dd bs ty => exact stepOK_choose H h
  | append x y => exact stepOK_append H h
  | _ => exact hf.elim

/-! ## `map`, `filter`, `sort` -/

theorem stepOK_map (H : Hyp w A L) {M : Memo} {Φ : Frame} {l b : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .map l b⟩ rs o) : StepOK w A M ⟨Φ, .map l b⟩ rs o := by
  intro hr
  have hbo : (Expr.map l b).bodyOp? = some (l, b) := rfl
  have hreads : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .map l b⟩ d Γ ns a →
      ∀ r ∈ [(⟨Φ, l⟩ : Place)], ReadConcl w A ⟨Φ, .map l b⟩ r Γ := by
    intro d Γ ns a hP r hr'
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact readConcl_operand H hP hbo (fun hfl => by simp [Place.Flows] at hfl)
  cases h with
  | map hl hv =>
    refine ⟨hreads, outOK_of (fun v' hv' _ d Γ ns a hP T0 hT0 => ?_)⟩
    cases hv'
    cases hT0 with
    | map hlT hbT =>
      obtain ⟨al, ab, hp, hal⟩ := occ_operand H hP.1 hbo
      have hlen : al.length ≤ a.length := occ_self H hP.1 al ab hp
      obtain ⟨h1, h2⟩ := operand_elems (hr _ (List.mem_singleton_self _) _ hl) hv ⟨hal, hP.2⟩ hlT
      refine ValTyW.list (by rw [List.length_mapIdx]; omega) (fun t ht => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp ht
      obtain ⟨ab', hab⟩ := placed_body H hP hbo hlT hbT (op := .map l b)
        (h2 _ (List.getElem_mem hi)) (Nat.succ_ne_zero i)
      exact ThunkTyW.pending hab.2 hab.1 hbT (fun hs => hs.elim)
        (transports_same (Ty.Sub.refl _) rfl)
  | mapNone hl hn => exact ⟨hreads, outOK_noValue hn⟩

theorem stepOK_filter (H : Hyp w A L) {M : Memo} {Φ : Frame} {l c : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, .filter l c⟩ rs o) :
    StepOK w A M ⟨Φ, .filter l c⟩ rs o := by
  intro hr
  have hbo : (Expr.filter l c).bodyOp? = some (l, c) := rfl
  have hop : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .filter l c⟩ d Γ ns a →
      ReadConcl w A ⟨Φ, .filter l c⟩ ⟨Φ, l⟩ Γ := by
    intro d Γ ns a hP
    refine readConcl_operand H hP hbo (fun _ T0 hT0 => ?_)
    cases hT0 with
    | filter hlT hcT => exact ⟨_, hlT, fun _ h => h⟩
  cases h with
  | filter hl hv hG ho =>
    have hrl := hr _ (List.mem_cons_self ..) _ hl
    refine ⟨fun d Γ ns a hP r hr' => ?_, ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hop d Γ ns a hP
      · obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
        cases hT0 with
        | filter hlT hcT =>
          obtain ⟨al, ab, hp, hal⟩ := occ_operand H hP.1 hbo
          exact readConcl_element H hP hbo hlT hcT (operand_elems hrl hv ⟨hal, hP.2⟩ hlT).2 hr'
    · rcases FIter.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, -, hvs⟩
      · exact outOK_violation
      · cases hvs
        refine outOK_sublist H hbo hrl hv (fun t ht => FIter.keep_mem ht) (FIter.keep_length _ _)
          (fun Γ T0 hT0 => ?_) (fun d Γ ns a hP => occ_self H hP.1)
        cases hT0 with
        | filter hlT hcT => exact ⟨_, rfl, hlT⟩
  | filterNone hl hn =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOK_noValue hn⟩
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hop d Γ ns a hP

theorem stepOK_sort (H : Hyp w A L) {M : Memo} {Φ : Frame} {l k : Expr} {dir : Direction}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .sort l k dir⟩ rs o) :
    StepOK w A M ⟨Φ, .sort l k dir⟩ rs o := by
  intro hr
  have hbo : (Expr.sort l k dir).bodyOp? = some (l, k) := rfl
  have hop : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .sort l k dir⟩ d Γ ns a →
      ReadConcl w A ⟨Φ, .sort l k dir⟩ ⟨Φ, l⟩ Γ := by
    intro d Γ ns a hP
    refine readConcl_operand H hP hbo (fun _ T0 hT0 => ?_)
    cases hT0 with
    | sort hlT hkT ho => exact ⟨_, hlT, fun _ h => h⟩
  cases h with
  | sort hl hv hG ho =>
    have hrl := hr _ (List.mem_cons_self ..) _ hl
    refine ⟨fun d Γ ns a hP r hr' => ?_, ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hop d Γ ns a hP
      · obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
        cases hT0 with
        | sort hlT hkT hO =>
          obtain ⟨al, ab, hp, hal⟩ := occ_operand H hP.1 hbo
          exact readConcl_element H hP hbo hlT hkT (operand_elems hrl hv ⟨hal, hP.2⟩ hlT).2 hr'
    · rcases FIter.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, -, hvs⟩
      · exact outOK_violation
      · cases hvs
        refine outOK_sublist H hbo hrl hv (fun t ht => FIter.sortThunks_mem ht)
          (FIter.sortThunks_length _ _ _) (fun Γ T0 hT0 => ?_) (fun d Γ ns a hP => occ_self H hP.1)
        cases hT0 with
        | sort hlT hkT hO => exact ⟨_, rfl, hlT⟩
  | sortNone hl hn =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOK_noValue hn⟩
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hop d Γ ns a hP

theorem stepOK_iter (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.iter e) : StepOK w A M ⟨Φ, e⟩ rs o := by
  cases e with
  | map l b => exact stepOK_map H h
  | filter l c => exact stepOK_filter H h
  | sort l k dir => exact stepOK_sort H h
  | _ => exact hf.elim

/-! ## `sum`, `product` -/

theorem stepOK_sum (H : Hyp w A L) {M : Memo} {Φ : Frame} {l b : Expr} {ty : Elem}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .sum l b ty⟩ rs o) :
    StepOK w A M ⟨Φ, .sum l b ty⟩ rs o := by
  intro hr
  have hbo : (Expr.sum l b ty).bodyOp? = some (l, b) := rfl
  have hop : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .sum l b ty⟩ d Γ ns a →
      ReadConcl w A ⟨Φ, .sum l b ty⟩ ⟨Φ, l⟩ Γ := fun d Γ ns a hP =>
    readConcl_operand H hP hbo (fun hfl => by simp [Place.Flows] at hfl)
  cases h with
  | sum hl hv hG ho =>
    have hrl := hr _ (List.mem_cons_self ..) _ hl
    refine ⟨fun d Γ ns a hP r hr' => ?_, ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hop d Γ ns a hP
      · obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
        cases hT0 with
        | sum hlT hbT hT hw =>
          obtain ⟨al, ab, hp, hal⟩ := occ_operand H hP.1 hbo
          exact readConcl_element H hP hbo hlT hbT (operand_elems hrl hv ⟨hal, hP.2⟩ hlT).2 hr'
    · rcases FIter.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, -, hvs⟩
      · exact outOK_violation
      · exact outOK_rigid (fun v hv => QuerySimStepList.sumOut_scalar (hv ▸ hvs))
  | sumNone hl hn =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOK_noValue hn⟩
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hop d Γ ns a hP

theorem stepOK_product (H : Hyp w A L) {M : Memo} {Φ : Frame} {l b : Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .product l b⟩ rs o) :
    StepOK w A M ⟨Φ, .product l b⟩ rs o := by
  intro hr
  have hbo : (Expr.product l b).bodyOp? = some (l, b) := rfl
  have hop : ∀ d Γ ns a, PlaceTyW w.ctx.prog A ⟨Φ, .product l b⟩ d Γ ns a →
      ReadConcl w A ⟨Φ, .product l b⟩ ⟨Φ, l⟩ Γ := by
    intro d Γ ns a hP
    refine readConcl_operand H hP hbo (fun hfl => ?_)
    obtain ⟨-, t, j, hfr⟩ := hfl
    have := congrArg (fun F => F.bound.length) hfr
    simp [Frame.extend, Frame.bound] at this
  cases h with
  | product hl hv hG ho =>
    have hrl := hr _ (List.mem_cons_self ..) _ hl
    refine ⟨fun d Γ ns a hP r hr' => ?_, ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hop d Γ ns a hP
      · obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
        cases hT0 with
        | product hlT hbT hT =>
          obtain ⟨al, ab, hp, hal⟩ := occ_operand H hP.1 hbo
          exact readConcl_element H hP hbo hlT hbT (operand_elems hrl hv ⟨hal, hP.2⟩ hlT).2 hr'
    · rcases FIter.strict_cases ho with ⟨S, h', rfl⟩ | ⟨vs, hm, hvs⟩
      · exact outOK_violation
      · refine outOK_of (fun v hv hrig d Γ ns a hP T0 hT0 => ?_)
        subst hv
        rcases QuerySimStepList.productOut_single hvs with hR | rfl
        · exact (hrig hR).elim
        · obtain ⟨r, hr', hM⟩ := forall₂_mem_right (FLogic.Gets.values hG hm) v
            (List.mem_singleton_self _)
          cases hT0 with
          | product hlT hbT hT =>
            obtain ⟨al, ab, hp, hal⟩ := occ_operand H hP.1 hbo
            obtain ⟨t, ht, j, rfl⟩ := mem_elementPlaces hr'
            obtain ⟨ab', hab⟩ := placed_body H hP hbo hlT hbT
              ((operand_elems hrl hv ⟨hal, hP.2⟩ hlT).2 t ht) (Nat.succ_ne_zero j)
            have hor := hr _ (List.mem_cons_of_mem _ hr') _ hM
            obtain ⟨jj, -, -, S, hS, -⟩ := outOK_elem_val hor hrig hab hbT
            rcases hT with rfl | rfl <;> simp [Elem.instDefs] at hS
  | productNone hl hn =>
    refine ⟨fun d Γ ns a hP r hr' => ?_, outOK_noValue hn⟩
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hop d Γ ns a hP

theorem stepOK_fold (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.fold e) : StepOK w A M ⟨Φ, e⟩ rs o := by
  cases e with
  | sum l b ty => exact stepOK_sum H h
  | product l b => exact stepOK_product H h
  | _ => exact hf.elim

end TS

end QueryDepthW

end Lemma.Ir
