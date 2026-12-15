module
public import Proofs.QueryFiniteParts

/-! Part Fin (b) of the finite world, the base: the places that the rule of a good place reads
(`finBReads`), the places good and below it (`finBLow`), the instances and lists of such a place,
finite when the places below it are (`finIH`), and where the reads of the parts of a rule (`Forces`,
`GetJunction`, `Chooses`, `Finds`, `Keys`, `KeysW`) come from. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-- The places that the rule of a place reads (`finStepReads`). -/
def finBReads (w : World) (π : Place) : Set Place :=
  {ρ | ∃ M rs o, AStep w M π rs o ∧ (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') ∧ ρ ∈ rs}

/-- A place good and below `π`. -/
def finBLow (w : World) (A : Annotations) (π q : Place) : Prop :=
  GoodP w A q ∧ μ w A q < μ w A π

/-- The instances that a place below `π` may be. -/
def finBInsts (w : World) (A : Annotations) (π q : Place) : Set Instance :=
  {j | finBLow w A π q ∧ MayOut w q (.val (.inst j))}

/-- The lists of the values that a place below `π` may have. -/
def finBLists (w : World) (A : Annotations) (π q : Place) : Set (List Thunk) :=
  {ts | finBLow w A π q ∧ ∃ v, MayOut w q (.val v) ∧ v.asList? = some ts}

/-- The elements of the lists of the values that a place below `π` may have. -/
def finBElems (w : World) (A : Annotations) (π q : Place) : Set Thunk :=
  {t | ∃ ts ∈ finBLists w A π q, t ∈ ts}

/-! ## Finiteness -/

theorem finB_cond {α : Type} {p : Prop} {s : Set α} (h : p → s.Finite) :
    {x | p ∧ x ∈ s}.Finite := by
  by_cases hp : p
  · exact (h hp).subset fun x hx => hx.2
  · exact Set.finite_empty.subset fun x hx => absurd hx.1 hp

theorem finB_insts_finite {π q : Place} (hIH : finIH w A π) :
    (finBInsts w A π q).Finite := by
  refine (finB_cond (p := finBLow w A π q) (s := {j | MayOut w q (.val (.inst j))})
    fun hq => ?_).subset fun j hj => hj
  refine ((hIH q hq.1 hq.2).2.1.preimage
    (f := fun j : Instance => [Thunk.ready (.inst j)]) ?_).subset ?_
  · intro j _ j' _ h
    simpa using h
  · intro j hj
    exact ⟨_, hj, .inst⟩

theorem finB_lists_finite {π q : Place} (hIH : finIH w A π) :
    (finBLists w A π q).Finite := by
  refine (finB_cond (p := finBLow w A π q)
    (s := {ts | ∃ v, MayOut w q (.val v) ∧ v.asList? = some ts}) fun hq => ?_).subset
    fun ts hts => hts
  refine (hIH q hq.1 hq.2).2.1.subset ?_
  rintro ts ⟨v, h, hv⟩
  exact ⟨v, h, fin_skel_asList hv⟩

theorem finB_elems_finite {π q : Place} (hIH : finIH w A π) :
    (finBElems w A π q).Finite := by
  refine (Set.Finite.biUnion (finB_lists_finite (q := q) hIH)
    fun ts _ => List.finite_toSet ts).subset ?_
  rintro t ⟨ts, hts, ht⟩
  exact Set.mem_biUnion hts ht

/-- A set of places determined by a proposition: at most one. -/
theorem finB_sub {α : Type} {s : Set α} (h : ∀ x ∈ s, ∀ y ∈ s, x = y) : s.Finite :=
  Set.Subsingleton.finite fun x hx y hy => h x hx y hy

/-! ## Membership -/

theorem finB_low (hR : RankedWorld w A) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hg : GoodP w A π) (h : AStep w M π rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') {ρ : Place} (hρ : ρ ∈ rs) :
    finBLow w A π ρ :=
  hR.step hg h hr ρ hρ

theorem finB_forces_reads {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) : rt = t.reads := by
  cases h <;> rfl

theorem finB_forceOut {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o)
    (hr : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o') : ForceOut w t o := by
  cases h with
  | ready => exact .ready
  | pending hM => exact .pending (hr _ List.mem_cons_self _ hM)

theorem finB_junction_sub {M : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ ρ ∈ rs, ρ ∈ ps := by
  induction h with
  | nil => intro ρ hρ; exact hρ
  | hit => intro ρ hρ; simp only [List.mem_singleton] at hρ; subst hρ; exact List.mem_cons_self
  | next _ _ _ ih =>
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ρ hρ)

theorem finB_chooses_sub {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) :
    ∀ ρ ∈ rs, ∃ p, (p = d ∨ ∃ b ∈ bs, p = b.1 ∨ p = b.2) ∧ ρ = ⟨Φ, p⟩ := by
  induction h with
  | default => intro ρ hρ; simp only [List.mem_singleton] at hρ; exact ⟨_, Or.inl rfl, hρ⟩
  | isTrue =>
    intro ρ hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact ⟨_, Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨_, List.mem_cons_self, Or.inr rfl⟩, rfl⟩
  | isFalse _ _ ih =>
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨_, Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := ih ρ hρ
      refine ⟨p, ?_, rfl⟩
      rcases hp with hp | ⟨b, hb, hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hp⟩
  | other =>
    intro ρ hρ
    simp only [List.mem_singleton] at hρ
    exact ⟨_, Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩, hρ⟩

theorem finB_finds_mem {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o) :
    ∀ ρ ∈ rs, (∃ j t, ts[j]? = some t ∧ ρ = ⟨Φ.extend op t (k + j), cond⟩) ∨
      ∃ t ∈ ts, ρ ∈ t.reads := by
  induction h with
  | nil => intro ρ hρ; simp at hρ
  | isTrue _ hF =>
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact Or.inl ⟨0, _, rfl, rfl⟩
    · rw [finB_forces_reads hF] at hρ
      exact Or.inr ⟨_, List.mem_cons_self, hρ⟩
  | isFalse _ _ ih =>
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact Or.inl ⟨0, _, rfl, rfl⟩
    · rcases ih ρ hρ with ⟨j, t', hj, rfl⟩ | ⟨t', ht', hρ'⟩
      · exact Or.inl ⟨j + 1, t', by simpa using hj, by simp [Nat.add_assoc, Nat.add_comm 1 j]⟩
      · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', hρ'⟩
  | other =>
    intro ρ hρ
    simp only [List.mem_singleton] at hρ
    exact Or.inl ⟨0, _, rfl, hρ⟩

theorem finB_keys_mem {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys w.ctx M ts rs os) (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') :
    ∀ ρ ∈ rs, ∃ t ∈ ts, ρ ∈ t.reads ∨
      ∃ j ps, ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧ ρ ∈ ps := by
  induction h with
  | nil => intro ρ hρ; simp at hρ
  | @cons t rest j ps rt rr oks os hF hp _ _ ih =>
    intro ρ hρ
    have hrt : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut w r o' :=
      fun r h' => hr r (List.mem_append_left _ (List.mem_append_left _ h'))
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · rw [finB_forces_reads hF] at hρ
        exact ⟨t, List.mem_cons_self, Or.inl hρ⟩
      · exact ⟨t, List.mem_cons_self, Or.inr ⟨j, ps, finB_forceOut hF hrt, hp, hρ⟩⟩
    · obtain ⟨t', ht', h'⟩ := ih (fun r h' => hr r (List.mem_append_right _ h')) ρ hρ
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩
  | none hF _ _ ih =>
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rw [finB_forces_reads hF] at hρ
      exact ⟨_, List.mem_cons_self, Or.inl hρ⟩
    · obtain ⟨t', ht', h'⟩ := ih (fun r h' => hr r (List.mem_append_right _ h')) ρ hρ
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

theorem finB_keysW_mem : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    KeysW w ts rs os →
    ∀ ρ ∈ rs, ∃ t ∈ ts, ρ ∈ t.reads ∨
      ∃ j ps, ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧ ρ ∈ ps
  | _, _, _, .nil, ρ, hρ => by simp at hρ
  | _, _, _, .cons hF hp _ _ hr, ρ, hρ => by
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · exact ⟨_, List.mem_cons_self, Or.inl hρ⟩
      · exact ⟨_, List.mem_cons_self, Or.inr ⟨_, _, hF, hp, hρ⟩⟩
    · obtain ⟨t', ht', h'⟩ := finB_keysW_mem hr ρ hρ
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩
  | _, _, _, .none _ _ hr, ρ, hρ => by
    rcases List.mem_append.mp hρ with hρ | hρ
    · exact ⟨_, List.mem_cons_self, Or.inl hρ⟩
    · obtain ⟨t', ht', h'⟩ := finB_keysW_mem hr ρ hρ
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

/-- An element place of a list is at a position at most its length. -/
theorem finB_elementPlaces_mem {op e : Expr} {Φ : Frame} {ts : List Thunk} {ρ : Place}
    (h : ρ ∈ elementPlaces op Φ ts e) :
    ∃ t ∈ ts, ∃ n ≤ ts.length, ρ = ⟨Φ.extend op t n, e⟩ := by
  unfold elementPlaces at h
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp h
  exact ⟨ts[j], List.getElem_mem hj, j + 1, hj, rfl⟩

/-- The element places of a list with positions up to its length. -/
def finBElemPlaces (op e : Expr) (Φ : Frame) (ts : List Thunk) : Set Place :=
  {ρ | ∃ t ∈ ts, ∃ n ≤ ts.length, ρ = ⟨Φ.extend op t n, e⟩}

theorem finB_elemPlaces_finite (op e : Expr) (Φ : Frame) (ts : List Thunk) :
    (finBElemPlaces op e Φ ts).Finite := by
  refine (Set.Finite.biUnion (List.finite_toSet ts) fun t _ =>
    Set.Finite.image (fun n => (⟨Φ.extend op t n, e⟩ : Place))
      (Set.finite_Iic ts.length)).subset ?_
  rintro ρ ⟨t, ht, n, hn, rfl⟩
  exact Set.mem_biUnion ht ⟨n, hn, rfl⟩

end Rank

end QueryDepthW

end Lemma.Ir
