module
public import Proofs.QueryRenameOwnFns
public import Proofs.BoundCoverStep2

/-! The rule of a place of a region, renamed: `Step` is equivariant under a renaming of the keys of
two regions (`Laws`), and a rule at a place of the regions reads places of the regions and gives an
outcome of the regions, when the places it reads have outcomes of the regions in the memo (`HM`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

/-- The laws of a renaming `fk` of the keys `K` of two regions: an involution that keeps `K`, renames
only the prefix (a key of `K` extended is renamed by its prefix), `K` is closed under extension, and
no key of `K` or below is supplied. -/
structure Laws (c : Ctx) (fk : Key → Key) (K : Key → Prop) : Prop where
  inv : ∀ k, fk (fk k) = k
  keep : ∀ k, K k → K (fk k)
  app : ∀ k x, K k → fk (k ++ x) = fk k ++ x
  ext : ∀ k x, K k → K (k ++ x)
  req : ∀ k x, K k → c.req (k ++ x) = none

/-- The places read that are of the regions have outcomes of the regions in `M`. -/
def HM (K : Key → Prop) (M : Memo) (rs : List Place) : Prop :=
  ∀ r ∈ rs, oP K r → ∀ o, M r = some o → oO K o

variable {fk : Key → Key} {K : Key → Prop}

theorem HM.sub {M : Memo} {rs rs' : List Place} (h : HM K M rs) (hs : ∀ r ∈ rs', r ∈ rs) :
    HM K M rs' := fun r hr => h r (hs r hr)

theorem rM_some (hk : ∀ k, fk (fk k) = k) {M : Memo} {π : Place} {o : Outcome} (h : M π = some o) :
    rM fk M (rP fk π) = some (rO fk o) := by
  rw [rM_rP hk, h]; rfl

theorem rM_mk (hk : ∀ k, fk (fk k) = k) (M : Memo) (Φ : Frame) (e : Expr) :
    rM fk M ⟨rF fk Φ, e⟩ = (M ⟨Φ, e⟩).map (rO fk) := rM_rP hk M ⟨Φ, e⟩

theorem mem_keyPlaces_own {P : Program} {j : Instance} {ps : List Place} (h : keyPlaces P j = some ps)
    (hj : oI K j) : ∀ p ∈ ps, oP K p := by
  obtain ⟨D, -, hp⟩ := BoundProof.keyPlaces_mem h
  intro p hp'
  obtain ⟨l, m, -, rfl⟩ := hp p hp'
  exact oI_frame K hj l

theorem sizePlaces_own {names : List (Nat × Nat)} {os : List Outcome} (hos : ∀ o ∈ os, oO K o) :
    ∀ p ∈ sizePlaces names os, oP K p := by
  intro p hp
  unfold sizePlaces at hp
  obtain ⟨x, hx, hpx⟩ := List.mem_filterMap.mp hp
  split at hpx
  · rename_i j hj
    simp only [Option.some.injEq] at hpx
    subst hpx
    have := hos _ (hj ▸ (List.of_mem_zip hx).2)
    exact oI_sizeFrame K ((oV_inst K j).1 ((oO_val K).1 this))
  · simp at hpx

theorem elementPlaces_own {op : Expr} {Φ : Frame} {ts : List Thunk} {e : Expr} (hΦ : oF K Φ)
    (ht : ∀ t ∈ ts, oT K t) : ∀ p ∈ elementPlaces op Φ ts e, oP K p := by
  intro p hp
  unfold elementPlaces at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
  exact oF_extend K hΦ op (ht _ (List.getElem_mem hi)) (i + 1)

theorem rM_some_ext (hk : ∀ k, fk (fk k) = k) {M : Memo} {Φ : Frame} {op : Expr} {t : Thunk}
    {j : Nat} {e : Expr} {o : Outcome} (h : M ⟨Φ.extend op t j, e⟩ = some o) :
    rM fk M ⟨(rF fk Φ).extend op (rT fk t) j, e⟩ = some (rO fk o) := by
  rw [← rF_extend]; exact rM_some hk h

theorem mapIdx_rT (Φ : Frame) (op body : Expr) (ts : List Thunk) :
    (ts.map (rT fk)).mapIdx (fun j t => Thunk.pending body ((rF fk Φ).extend op t (j + 1))) =
      (ts.mapIdx fun j t => Thunk.pending body (Φ.extend op t (j + 1))).map (rT fk) := by
  simp [List.mapIdx_eq_zipIdx_map, List.zipIdx_map]

/-! ## The relations a rule reads with -/

theorem forces_ren (hk : ∀ k, fk (fk k) = k) {M : Memo} {t : Thunk} {rs : List Place}
    {o : Outcome} (h : Forces M t rs o) :
    Forces (rM fk M) (rT fk t) (rs.map (rP fk)) (rO fk o) := by
  cases h with
  | ready => exact .ready
  | pending h => exact .pending (rM_some hk h)

theorem forces_own {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome} (h : Forces M t rs o)
    (ht : oT K t) (hM : HM K M rs) : (∀ r ∈ rs, oP K r) ∧ oO K o := by
  cases h with
  | ready => exact ⟨by simp, (oO_val K).2 ((oT_ready K _).1 ht)⟩
  | pending h =>
    rename_i e Φ
    have hp : oP K ⟨Φ, e⟩ := (oT_pending K e Φ).1 ht
    exact ⟨by simpa using hp, hM _ (by simp) hp _ h⟩

theorem gets_ren (hk : ∀ k, fk (fk k) = k) {M : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) : Gets (rM fk M) (ps.map (rP fk)) (os.map (rO fk)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (rM_some hk h) ih

theorem gets_own {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os)
    (hp : ∀ p ∈ ps, oP K p) (hM : HM K M ps) : ∀ o ∈ os, oO K o := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hM _ (by simp) (hp _ (by simp)) _ h
    · exact ih (fun p hp' => hp p (by simp [hp'])) (hM.sub (fun r hr => by simp [hr])) o ho

theorem getJunction_ren (hk : ∀ k, fk (fk k) = k) {M : Memo} {b : Bool} {ps rs : List Place}
    {os : List Outcome} (h : GetJunction M b ps rs os) :
    GetJunction (rM fk M) b (ps.map (rP fk)) (rs.map (rP fk)) (os.map (rO fk)) := by
  induction h with
  | nil => exact .nil
  | hit h hd => exact .hit (rM_some hk h) (by rw [isBool_rO]; exact hd)
  | next h hd _ ih => exact .next (rM_some hk h) (by rw [isBool_rO]; exact hd) ih

theorem getJunction_sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ r ∈ rs, r ∈ ps := by
  induction h with
  | nil => simp
  | hit => simp
  | next _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (ih r hr)

theorem getJunction_own {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) (hp : ∀ p ∈ ps, oP K p) (hM : HM K M rs) :
    (∀ r ∈ rs, oP K r) ∧ ∀ o ∈ os, oO K o := by
  induction h with
  | nil => simp
  | hit h =>
    refine ⟨fun r hr => by simp at hr; subst hr; exact hp _ (by simp), fun o ho => ?_⟩
    simp at ho; subst ho
    exact hM _ (by simp) (hp _ (by simp)) _ h
  | next h _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun p hp' => hp p (by simp [hp'])) (hM.sub (fun r hr => by simp [hr]))
    refine ⟨fun r hr => ?_, fun o ho => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hp _ (by simp)
      · exact ih1 r hr
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact hM _ (by simp) (hp _ (by simp)) _ h
      · exact ih2 o ho

theorem keys_ren (hk : ∀ k, fk (fk k) = k) {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) :
    Keys c (rM fk M) (ts.map (rT fk)) (rs.map (rP fk)) (os.map (rO fk)) := by
  induction h with
  | nil => exact .nil
  | cons hf hp hg _ ih =>
    rw [List.map_cons, List.map_append, List.map_append, List.map_cons, List.map_append]
    exact Keys.cons (forces_ren hk hf) (by rw [keyPlaces_rI, hp]; rfl) (gets_ren hk hg) ih
  | none hf hn _ ih =>
    rw [List.map_cons, List.map_append, List.map_cons]
    exact Keys.none (forces_ren hk hf) ((noValue_rO _).2 hn) ih

theorem keys_own {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) (ht : ∀ t ∈ ts, oT K t) (hM : HM K M rs) :
    (∀ r ∈ rs, oP K r) ∧ ∀ o ∈ os, oO K o := by
  induction h with
  | nil => simp
  | cons hf hp hg _ ih =>
    obtain ⟨hf1, hf2⟩ := forces_own hf (ht _ (by simp)) (hM.sub (fun r hr => by simp [hr]))
    have hj := (oV_inst K _).1 ((oO_val K).1 hf2)
    have hps := mem_keyPlaces_own hp hj
    have hg' := gets_own hg hps (hM.sub (fun r hr => by simp [hr]))
    obtain ⟨ih1, ih2⟩ := ih (fun t ht' => ht t (by simp [ht'])) (hM.sub (fun r hr => by simp [hr]))
    refine ⟨fun r hr => ?_, fun o ho => ?_⟩
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact hf1 r hr
      · exact hps r hr
      · exact ih1 r hr
    · simp only [List.mem_cons, List.mem_append] at ho
      rcases ho with rfl | ho | ho
      · exact hf2
      · exact hg' o ho
      · exact ih2 o ho
  | none hf _ _ ih =>
    obtain ⟨hf1, hf2⟩ := forces_own hf (ht _ (by simp)) (hM.sub (fun r hr => by simp [hr]))
    obtain ⟨ih1, ih2⟩ := ih (fun t ht' => ht t (by simp [ht'])) (hM.sub (fun r hr => by simp [hr]))
    refine ⟨fun r hr => ?_, fun o ho => ?_⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact hf1 r hr
      · exact ih1 r hr
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact hf2
      · exact ih2 o ho

theorem chooses_ren (hk : ∀ k, fk (fk k) = k) {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)}
    {d : Expr} {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) :
    Chooses (rM fk M) (rF fk Φ) bs d (rs.map (rP fk)) (rO fk o) := by
  induction h with
  | default h => exact .default (rM_some hk h)
  | isTrue hc hb => exact .isTrue (rM_some hk hc) (rM_some hk hb)
  | isFalse hc _ ih => exact .isFalse (rM_some hk hc) ih
  | other hc hn => exact .other (rM_some hk hc) ((noValue_rO _).2 hn)

theorem chooses_own {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {rs : List Place}
    {o : Outcome} (h : Chooses M Φ bs d rs o) (hΦ : oF K Φ) (hM : HM K M rs) :
    (∀ r ∈ rs, oP K r) ∧ oO K o := by
  induction h with
  | default h => exact ⟨by simpa [oP] using hΦ, hM _ (by simp) (by exact hΦ) _ h⟩
  | isTrue _ hb => exact ⟨by simp [oP, hΦ], hM _ (by simp) (by exact hΦ) _ hb⟩
  | isFalse _ _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (hM.sub (fun r hr => by simp [hr]))
    exact ⟨fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hΦ
      · exact ih1 r hr, ih2⟩
  | other hc => exact ⟨by simpa [oP] using hΦ, hM _ (by simp) (by exact hΦ) _ hc⟩

theorem finds_ren (hk : ∀ k, fk (fk k) = k) {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame}
    {cond : Expr} {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome}
    (h : Finds c M op Φ cond k ts rs o) :
    Finds c (rM fk M) op (rF fk Φ) cond k (ts.map (rT fk)) (rs.map (rP fk)) (rO fk o) := by
  induction h with
  | nil =>
    rw [← raise_rF' c _ _ rfl]
    exact .nil
  | isTrue hc hf =>
    simp only [List.map_cons, rP_mk, rF_extend]
    exact .isTrue (by simpa using rM_some_ext hk hc) (forces_ren hk hf)
  | isFalse hc _ ih =>
    simp only [List.map_cons, rP_mk, rF_extend]
    exact .isFalse (by simpa using rM_some_ext hk hc) ih
  | other hc hn =>
    simp only [List.map_cons, List.map_nil, rP_mk, rF_extend]
    exact .other (rM_some_ext hk hc) ((noValue_rO _).2 hn)

theorem finds_own {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hΦ : oF K Φ) (ht : ∀ t ∈ ts, oT K t) (hM : HM K M rs) : (∀ r ∈ rs, oP K r) ∧ oO K o := by
  induction h with
  | nil => exact ⟨by simp, oO_raise K _ _ _⟩
  | @isTrue k' t rest rt o' _ hf =>
    have he : oP K ⟨Φ.extend op t k', cond⟩ := oF_extend K hΦ op (ht _ (by simp)) _
    obtain ⟨h1, h2⟩ := forces_own hf (ht _ (by simp)) (hM.sub (fun r hr => by simp [hr]))
    exact ⟨fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact he
      · exact h1 r hr, h2⟩
  | @isFalse k' t rest rs' o' _ _ ih =>
    have he : oP K ⟨Φ.extend op t k', cond⟩ := oF_extend K hΦ op (ht _ (by simp)) _
    obtain ⟨ih1, ih2⟩ := ih (fun t ht' => ht t (by simp [ht'])) (hM.sub (fun r hr => by simp [hr]))
    exact ⟨fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact he
      · exact ih1 r hr, ih2⟩
  | @other k' t rest o' hc _ =>
    have he : oP K ⟨Φ.extend op t k', cond⟩ := oF_extend K hΦ op (ht _ (by simp)) _
    exact ⟨by simpa using he, hM _ (by simp) he _ hc⟩

end Ren

end Lemma.Ir
