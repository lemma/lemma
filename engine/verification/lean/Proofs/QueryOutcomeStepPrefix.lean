module

public import Proofs.Steps.SizeNumber
public import Proofs.Steps.WitnessTyped
public import Proofs.QueryAbsStepSup

/-! **What a step reads after a prefix** (the prefix form of `step_hold`
and of the ranks of `RankedWorld.step`).

A step `Step c M π rs o` reads `rs[k]` from the place `π` and the outcomes in `M` of the reads
before it, `rs.take k`, only (`step_readVia`): `ReadVia c M pre π σ` says how, with every outcome it
uses at a place of `pre`. So a property of the reads that a rule gives from properties of the
outcomes it uses holds of `rs[k]` from those of `rs.take k` alone, whatever the outcomes of the
reads after it. `RankedWorld.step` and `step_hold` ask for the outcomes of every read of a complete
step; a read after a prefix (`OutcomeReach.ReadsAfter`) has outcomes of the world only before it.

`readVia_hold` is the prefix form of `step_hold`: the frame of `σ` satisfies a check `C` when the
frame of `π` does and the outcomes of `pre` in frames that satisfy `C` satisfy it.

The ways a rule reads a place (`ReadVia`):

- `part`: an operand of its expression in its frame (never a body: `Expr.parts` minus the body of
  a list operator);
- `size`: the expression of the size of a unit (`Step.sizeOf`), in its frame;
- `name`: the member of the instance of its frame;
- `binder`, `arg`: the place of the thunk of a binder of its frame, or of an argument of its
  instance;
- `member`: the member of an instance that the operand of a projection is in `pre`;
- `elem`: the body of a list operator at an element of the list that its list operand is in `pre`;
- `pick`: the place of an element of that list, forced by `first`, `last`, `find`, `unique`,
  `index`;
- `keyPlace`: a member of the key of an instance that forcing an element of that list gives, the
  reads of the forcing in `pre`;
- `unitSize`: the size of a unit in an instance that a unit of `unit` is in `pre`;
- `supplied`: what reading a supplied value reads (`SupVia`): the next place on the way to the
  instance at a path it names, from an instance found at a prefix of the path with its reads in
  `pre` (`InstNext`), or the size of a unit in the instance at the path. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace StepPrefix

/-! ## The ways a rule reads a place -/

/-- What finding an instance along a path reads next, from the instance `i` found at a prefix, with
the segment `s` of the path it follows: the place of the application `n`; the place of the list of
the member `l` at the row `j`; a read of the row `k + 1` of that list, whose outcome is in `pre`. -/
inductive InstNext (c : Ctx) (M : Memo) (pre : List Place) (i : Instance) : Key → Place → Prop where
  | app {n : Nat} {l : Option Nat} {e : Expr}
      (he : c.evidence.application i.definition n = some (l, e)) :
      InstNext c M pre i [.application n] ⟨i.frameOf l, e⟩
  | list {l j : Nat} {D : Definition} {m : MemberDecl}
      (hD : c.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m) :
      InstNext c M pre i [.label l, .position j] ⟨i.frame l, m.expr⟩
  | row {l k : Nat} {D : Definition} {m : MemberDecl} {ts : List Thunk} {t : Thunk} {σ : Place}
      (hD : c.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
      (hp : (⟨i.frame l, m.expr⟩ : Place) ∈ pre)
      (hm : M ⟨i.frame l, m.expr⟩ = some (.val (.list ts))) (ht : ts[k]? = some t)
      (hσ : σ ∈ t.reads) : InstNext c M pre i [.label l, .position (k + 1)] σ

/-- What reading the supplied value `rv` reads: the next place on the way to the instance at a path
`rv` names (`f.1`), from the instance at a prefix `p`; or the size of a unit that `rv` names in the
instance at its path. The reads that found the instances are in `pre`. -/
inductive SupVia (c : Ctx) (M : Memo) (pre : List Place) (rv : ReqVal) : Place → Prop where
  | next {f : Key × Nat × Nat × Int} {p s rest : Key} {i : Instance} {rsI : List Place}
      {σ : Place} (hf : rv.Names f) (hq : f.1 = p ++ s ++ rest) (hi : InstanceAt c M p i rsI)
      (hrs : ∀ r ∈ rsI, r ∈ pre) (hn : InstNext c M pre i s σ) : SupVia c M pre rv σ
  | size {f : Key × Nat × Nat × Int} {j : Instance} {rsI : List Place} (hf : rv.Names f)
      (hi : InstanceAt c M f.1 j rsI) (hrs : ∀ r ∈ rsI, r ∈ pre) :
      SupVia c M pre rv ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩

/-- **How the rule of `π` reads `σ`** after the reads `pre`, with every outcome it uses at a
place of `pre`. -/
inductive ReadVia (c : Ctx) (M : Memo) (pre : List Place) (π : Place) : Place → Prop where
  | part {x : Expr} (hx : x ∈ π.expr.parts) (hb : ∀ l b, π.expr.bodyOp? = some (l, b) → x = l) :
      ReadVia c M pre π ⟨π.frame, x⟩
  | size {m u : Nat} {D : Definition} {x : Expr} (he : π.expr = .sizeOf m u)
      (hΦ : π.frame = π.frame.instance.sizeFrame)
      (hD : c.prog.definitions[π.frame.instance.definition]? = some D)
      (hs : D.size m u = some x) : ReadVia c M pre π ⟨π.frame, x⟩
  | name {l : Nat} {D : Definition} {m : MemberDecl} (he : π.expr = .name l)
      (hD : c.prog.definitions[π.frame.instance.definition]? = some D)
      (hm : D.member l = some m) : ReadVia c M pre π ⟨π.frame.instance.frame l, m.expr⟩
  | binder {k : Nat} {t : Thunk} {σ : Place} (he : π.expr = .binder k)
      (ht : π.frame.binders[k]? = some t) (hσ : σ ∈ t.reads) : ReadVia c M pre π σ
  | arg {l : Nat} {fb : Option Expr} {t : Thunk} {σ : Place} (he : π.expr = .given l fb)
      (hb : π.frame.instance.argument l = some t) (hσ : σ ∈ t.reads) : ReadVia c M pre π σ
  | member {x : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance} {D : Definition}
      {m : MemberDecl} (he : π.expr = .project x l ds ty) (hp : (⟨π.frame, x⟩ : Place) ∈ pre)
      (hj : M ⟨π.frame, x⟩ = some (.val (.inst j)))
      (hD : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
      ReadVia c M pre π ⟨j.frame l, m.expr⟩
  | elem {l b : Expr} {v : Value} {ts : List Thunk} {i : Nat} {t : Thunk}
      (hb : π.expr.bodyOp? = some (l, b)) (hp : (⟨π.frame, l⟩ : Place) ∈ pre)
      (hl : M ⟨π.frame, l⟩ = some (.val v)) (hv : v.asList? = some ts) (ht : ts[i]? = some t) :
      ReadVia c M pre π ⟨π.frame.extend π.expr t (i + 1), b⟩
  | pick {l : Expr} {v : Value} {ts : List Thunk} {t : Thunk} {σ : Place}
      (hx : π.expr = .first l ∨ π.expr = .last l ∨ (∃ cnd, π.expr = .find l cnd) ∨
        π.expr = .unique l ∨ π.expr = .index l)
      (hp : (⟨π.frame, l⟩ : Place) ∈ pre) (hl : M ⟨π.frame, l⟩ = some (.val v))
      (hv : v.asList? = some ts) (ht : t ∈ ts) (hσ : σ ∈ t.reads) : ReadVia c M pre π σ
  | keyPlace {l : Expr} {v : Value} {ts : List Thunk} {t : Thunk} {rt : List Place}
      {j : Instance} {ps : List Place} {σ : Place} (hx : π.expr = .unique l ∨ π.expr = .index l)
      (hp : (⟨π.frame, l⟩ : Place) ∈ pre) (hl : M ⟨π.frame, l⟩ = some (.val v))
      (hv : v.asList? = some ts) (ht : t ∈ ts) (hj : Forces M t rt (.val (.inst j)))
      (hrt : ∀ r ∈ rt, r ∈ pre) (hk : keyPlaces c.prog j = some ps) (hσ : σ ∈ ps) :
      ReadVia c M pre π σ
  | unitSize {fs : List (Expr × Nat × Nat × Int)} {f : Expr × Nat × Nat × Int} {j : Instance}
      (he : π.expr = .unit fs) (hf : f ∈ fs) (hp : (⟨π.frame, f.1⟩ : Place) ∈ pre)
      (hj : M ⟨π.frame, f.1⟩ = some (.val (.inst j))) :
      ReadVia c M pre π ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩
  | supplied {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
      {σ : Place} (he : π.expr = .given l fb) (hb : π.frame.instance.argument l = none)
      (hD : c.prog.definitions[π.frame.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : c.req (π.frame.instance.path ++ [.label l]) = some rv)
      (hv : SupVia c M pre rv σ) : ReadVia c M pre π σ

variable {c : Ctx} {M : Memo}

/-! ## More reads before -/

theorem InstNext.mono {pre pre' : List Place} {i : Instance} {s : Key} {σ : Place}
    (h : InstNext c M pre i s σ) (hs : ∀ r ∈ pre, r ∈ pre') : InstNext c M pre' i s σ := by
  cases h with
  | app he => exact .app he
  | list hD hmm => exact .list hD hmm
  | row hD hmm hp hm ht hσ => exact .row hD hmm (hs _ hp) hm ht hσ

theorem SupVia.mono {pre pre' : List Place} {rv : ReqVal} {σ : Place}
    (h : SupVia c M pre rv σ) (hs : ∀ r ∈ pre, r ∈ pre') : SupVia c M pre' rv σ := by
  cases h with
  | next hf hq hi hrs hn => exact .next hf hq hi (fun r h => hs r (hrs r h)) (hn.mono hs)
  | size hf hi hrs => exact .size hf hi (fun r h => hs r (hrs r h))

theorem SupVia.names {pre : List Place} {rv rv' : ReqVal} {σ : Place} (h : SupVia c M pre rv σ)
    (hn : ∀ f, rv.Names f → rv'.Names f) : SupVia c M pre rv' σ := by
  cases h with
  | next hf hq hi hrs hn' => exact .next (hn _ hf) hq hi hrs hn'
  | size hf hi hrs => exact .size (hn _ hf) hi hrs

theorem ReadVia.mono {pre pre' : List Place} {π σ : Place} (h : ReadVia c M pre π σ)
    (hs : ∀ r ∈ pre, r ∈ pre') : ReadVia c M pre' π σ := by
  cases h with
  | part hx hb => exact .part hx hb
  | size he hΦ hD hs' => exact .size he hΦ hD hs'
  | «name» he hD hm => exact ReadVia.name he hD hm
  | binder he ht hσ => exact .binder he ht hσ
  | arg he hb hσ => exact .arg he hb hσ
  | member he hp hj hD hm => exact .member he (hs _ hp) hj hD hm
  | elem hb hp hl hv ht => exact .elem hb (hs _ hp) hl hv ht
  | pick hx hp hl hv ht hσ => exact .pick hx (hs _ hp) hl hv ht hσ
  | keyPlace hx hp hl hv ht hj hrt hk hσ =>
    exact .keyPlace hx (hs _ hp) hl hv ht hj (fun r hr => hs r (hrt r hr)) hk hσ
  | unitSize he hf hp hj => exact .unitSize he hf (hs _ hp) hj
  | supplied he hb hD hm hr hv => exact .supplied he hb hD hm hr (hv.mono hs)

/-! ## Positions -/

theorem take_append_mem {α : Type} {a b : List α} {k : Nat} {x : α} (h : x ∈ a.take k) :
    x ∈ (a ++ b).take k := by
  rw [List.take_append]
  exact List.mem_append_left _ h

/-- A read of `a ++ b` at the position `k` is a read of `a` with the reads of `a` before it before
it, or a read of `b` with all of `a` and the reads of `b` before it before it. -/
theorem split_append {α : Type} {a b : List α} {k : Nat} {x : α} (h : (a ++ b)[k]? = some x) :
    (a[k]? = some x ∧ ∀ r ∈ a.take k, r ∈ (a ++ b).take k) ∨
    ∃ k', b[k']? = some x ∧ (∀ r ∈ a, r ∈ (a ++ b).take k) ∧
      ∀ r ∈ b.take k', r ∈ (a ++ b).take k := by
  by_cases hk : k < a.length
  · exact Or.inl ⟨by rwa [List.getElem?_append_left hk] at h, fun r hr => take_append_mem hr⟩
  · have hk' : a.length ≤ k := Nat.le_of_not_lt hk
    refine Or.inr ⟨k - a.length, by rwa [List.getElem?_append_right hk'] at h, ?_, ?_⟩
    · intro r hr
      rw [List.take_append, List.take_of_length_le hk']
      exact List.mem_append_left _ hr
    · intro r hr
      rw [List.take_append, List.take_of_length_le hk']
      exact List.mem_append_right _ hr

theorem split_cons {α : Type} {a : α} {b : List α} {k : Nat} {x : α} (h : (a :: b)[k]? = some x) :
    (k = 0 ∧ x = a) ∨ ∃ k', b[k']? = some x ∧ a ∈ (a :: b).take k ∧
      ∀ r ∈ b.take k', r ∈ (a :: b).take k := by
  rcases split_append (a := [a]) (b := b) h with ⟨h1, -⟩ | ⟨k', h1, h2, h3⟩
  · cases k with
    | zero => exact Or.inl ⟨rfl, by simpa using h1.symm⟩
    | succ k => simp at h1
  · exact Or.inr ⟨k', h1, h2 a (by simp), h3⟩

theorem mem_of_getElem? {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : x ∈ l :=
  List.mem_of_getElem? h

/-! ## The relations a rule reads with -/

theorem forces_reads' {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o) :
    rt = t.reads := by
  cases h with
  | ready => rfl
  | pending _ => rfl

theorem gets_mem {ps : List Place} {os : List Outcome} (_h : Gets M ps os) {σ : Place}
    (hσ : σ ∈ ps) : σ ∈ ps := hσ

theorem gets_index {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ {k : Nat} {o : Outcome}, os[k]? = some o → ∃ p, ps[k]? = some p ∧ M p = some o := by
  induction h with
  | nil => intro k o h; simp at h
  | cons hm _ ih =>
    intro k o h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, hm⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact ih h

theorem getJunction_sub {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) : ∀ σ ∈ rs, σ ∈ ps := by
  induction h with
  | nil => simp
  | hit _ _ => intro σ hσ; simp at hσ; simp [hσ]
  | next _ _ _ ih =>
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ
    · simp
    · exact List.mem_cons_of_mem _ (ih σ hσ)

theorem chooses_mem {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {rs : List Place}
    {o : Outcome} (h : Chooses M Φ bs d rs o) :
    ∀ σ ∈ rs, ∃ x, σ = ⟨Φ, x⟩ ∧ (x = d ∨ ∃ b ∈ bs, x = b.1 ∨ x = b.2) := by
  induction h with
  | default _ => intro σ hσ; simp at hσ; exact ⟨_, hσ, Or.inl rfl⟩
  | isTrue _ _ =>
    intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨_, rfl, Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩⟩
    · exact ⟨_, rfl, Or.inr ⟨_, List.mem_cons_self, Or.inr rfl⟩⟩
  | isFalse _ _ ih =>
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact ⟨_, rfl, Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩⟩
    · obtain ⟨x, hx, hd⟩ := ih σ hσ
      refine ⟨x, hx, ?_⟩
      rcases hd with hd | ⟨b, hb, hb'⟩
      · exact Or.inl hd
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
  | other _ _ =>
    intro σ hσ
    simp at hσ
    exact ⟨_, hσ, Or.inr ⟨_, List.mem_cons_self, Or.inl rfl⟩⟩

theorem finds_mem {op : Expr} {Φ : Frame} {cond : Expr} {k0 : Nat} {ts : List Thunk}
    {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k0 ts rs o) :
    ∀ σ ∈ rs, (∃ i t, ts[i]? = some t ∧ σ = ⟨Φ.extend op t (k0 + i), cond⟩) ∨
      ∃ t ∈ ts, σ ∈ t.reads := by
  induction h with
  | nil => simp
  | isTrue _ hf =>
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact Or.inl ⟨0, _, rfl, by simp⟩
    · rw [forces_reads' hf] at hσ
      exact Or.inr ⟨_, List.mem_cons_self, hσ⟩
  | isFalse _ _ ih =>
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact Or.inl ⟨0, _, rfl, by simp⟩
    · rcases ih σ hσ with ⟨i, t, ht, rfl⟩ | ⟨t, ht, hr⟩
      · exact Or.inl ⟨i + 1, t, by simpa using ht, by simp [Nat.add_assoc, Nat.add_comm 1 i]⟩
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hr⟩
  | other _ _ =>
    intro σ hσ
    simp at hσ
    exact Or.inl ⟨0, _, rfl, by simp [hσ]⟩

theorem keys_via {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : Keys c M ts rs os) :
    ∀ {k : Nat} {σ : Place}, rs[k]? = some σ → (∃ t ∈ ts, σ ∈ t.reads) ∨
      ∃ t ∈ ts, ∃ rt j ps, Forces M t rt (.val (.inst j)) ∧ (∀ r ∈ rt, r ∈ rs.take k) ∧
        keyPlaces c.prog j = some ps ∧ σ ∈ ps := by
  induction h with
  | nil => intro k σ h; simp at h
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro k σ h
    rw [List.append_assoc] at h ⊢
    rcases split_append h with ⟨h1, -⟩ | ⟨k', h1, h2, h3⟩
    · rw [forces_reads' hf] at h1
      exact Or.inl ⟨t, List.mem_cons_self, mem_of_getElem? h1⟩
    · rcases split_append h1 with ⟨h4, -⟩ | ⟨k'', h4, -, h6⟩
      · exact Or.inr ⟨t, List.mem_cons_self, rt, j, ps, hf, h2, hp, mem_of_getElem? h4⟩
      · rcases ih h4 with ⟨t', ht', hr'⟩ | ⟨t', ht', rt', j', ps', hf', hrt', hp', hσ'⟩
        · exact Or.inl ⟨t', List.mem_cons_of_mem _ ht', hr'⟩
        · refine Or.inr ⟨t', List.mem_cons_of_mem _ ht', rt', j', ps', hf', fun r hr => ?_,
            hp', hσ'⟩
          exact h3 r (h6 r (hrt' r hr))
  | @none t rest o rt rr os hf hn hr ih =>
    intro k σ h
    rcases split_append h with ⟨h1, -⟩ | ⟨k', h1, -, h3⟩
    · rw [forces_reads' hf] at h1
      exact Or.inl ⟨t, List.mem_cons_self, mem_of_getElem? h1⟩
    · rcases ih h1 with ⟨t', ht', hr'⟩ | ⟨t', ht', rt', j', ps', hf', hrt', hp', hσ'⟩
      · exact Or.inl ⟨t', List.mem_cons_of_mem _ ht', hr'⟩
      · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', rt', j', ps', hf',
          fun r hr => h3 r (hrt' r hr), hp', hσ'⟩

/-! ## Finding instances along a path -/

/-- **A read of finding the instance at `q`**: the next read from an instance found at a prefix of
`q`, with the reads that found it before it. -/
theorem instanceAt_via {q : Key} {i : Instance} {rs : List Place} (h : InstanceAt c M q i rs) :
    ∀ {k : Nat} {σ : Place}, rs[k]? = some σ → ∃ p s rest i' rsI, q = p ++ s ++ rest ∧
      InstanceAt c M p i' rsI ∧ (∀ r ∈ rsI, r ∈ rs.take k) ∧ InstNext c M (rs.take k) i' s σ := by
  induction h with
  | root _ => intro k σ h; simp at h
  | @app q p i j n l e rs hi he hm hp hq ih =>
    intro k σ h
    rcases split_append h with ⟨h1, h2⟩ | ⟨k', h1, h2, -⟩
    · obtain ⟨p', s, rest, i', rsI, hpq, hi', hrs, hn⟩ := ih h1
      exact ⟨p', s, rest ++ [.application n], i', rsI, by rw [hq, hpq]; simp,
        hi', fun r hr => h2 r (hrs r hr), hn.mono h2⟩
    · cases k' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        exact ⟨p, [.application n], [], i, rs, by rw [hq]; simp, hi, h2, .app he⟩
      | succ k' => simp at h1
  | @row q p i r l k0 D m ts t rs rt hi hD hmm hm ht hf hp hq ih =>
    intro k σ h
    rcases split_append h with ⟨h1, h2⟩ | ⟨k', h1, h2, -⟩
    · rcases split_append h1 with ⟨h3, h4⟩ | ⟨k'', h3, h4, -⟩
      · obtain ⟨p', s, rest, i', rsI, hpq, hi', hrs, hn⟩ := ih h3
        exact ⟨p', s, rest ++ [.label l, .position (k0 + 1)], i', rsI, by rw [hq, hpq]; simp,
          hi', fun r hr => h2 r (h4 r (hrs r hr)), hn.mono (fun r hr => h2 r (h4 r hr))⟩
      · cases k'' with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h3
          subst h3
          exact ⟨p, [.label l, .position (k0 + 1)], [], i, rs, by rw [hq]; simp, hi,
            fun r hr => h2 r (h4 r hr), .list hD hmm⟩
        | succ k'' => simp at h3
    · rw [forces_reads' hf] at h1
      have hlp : (⟨i.frame l, m.expr⟩ : Place) ∈
          (rs ++ [(⟨i.frame l, m.expr⟩ : Place)] ++ rt).take k := h2 _ (by simp)
      exact ⟨p, [.label l, .position (k0 + 1)], [], i, rs, by rw [hq]; simp, hi,
        fun r hr => h2 r (by simp [hr]), .row hD hmm hlp hm ht (mem_of_getElem? h1)⟩

/-- **A read of what a path gives** (`PathRead`): the next read from an instance found at a prefix
of the path, with the reads that found it before it. -/
theorem pathRead_via {q : Key} {o : Outcome} {rs : List Place} (h : PathRead c M q o rs) :
    ∀ {k : Nat} {σ : Place}, rs[k]? = some σ → ∃ p s rest i' rsI, q = p ++ s ++ rest ∧
      InstanceAt c M p i' rsI ∧ (∀ r ∈ rsI, r ∈ rs.take k) ∧ InstNext c M (rs.take k) i' s σ := by
  cases h with
  | inst hi _ => exact instanceAt_via hi
  | @missing p i rest l j D m rs hi hm hD hmm hg hb hr hq h =>
    intro k σ h'
    rcases split_append h' with ⟨h1, h2⟩ | ⟨k', h1, h2, -⟩
    · obtain ⟨p', s, rest', i', rsI, hpq, hi', hrs, hn⟩ := instanceAt_via hi h1
      exact ⟨p', s, rest' ++ ([.label l, .position j] ++ rest), i', rsI,
        by rw [hq, hpq]; simp, hi', fun r hr => h2 r (hrs r hr), hn.mono h2⟩
    · cases k' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        exact ⟨p, [.label l, .position j], rest, i, rs, hq, hi, h2, .list hD hmm⟩
      | succ k' => simp at h1

theorem pathsReadW_via {w : Outcome} {ks : List Key} {os : List Outcome} {rs : List Place}
    (h : PathsReadW c M w ks os rs) :
    ∀ {k : Nat} {σ : Place}, rs[k]? = some σ → ∃ q ∈ ks, ∃ p s rest i' rsI,
      q = p ++ s ++ rest ∧ InstanceAt c M p i' rsI ∧ (∀ r ∈ rsI, r ∈ rs.take k) ∧
        InstNext c M (rs.take k) i' s σ := by
  induction h with
  | nil => intro k σ h; simp at h
  | read _ hp _ ih =>
    intro k σ h
    rcases split_append h with ⟨h1, h2⟩ | ⟨k', h1, -, h3⟩
    · obtain ⟨p, s, rest, i', rsI, hq, hi, hrs, hn⟩ := pathRead_via hp h1
      exact ⟨_, List.mem_cons_self, p, s, rest, i', rsI, hq, hi, fun r hr => h2 r (hrs r hr),
        hn.mono h2⟩
    · obtain ⟨q, hq, p, s, rest, i', rsI, hq', hi, hrs, hn⟩ := ih h1
      exact ⟨q, List.mem_cons_of_mem _ hq, p, s, rest, i', rsI, hq', hi,
        fun r hr => h3 r (hrs r hr), hn.mono h3⟩
  | wrong _ _ ih =>
    intro k σ h
    obtain ⟨q, hq, rest⟩ := ih h
    exact ⟨q, List.mem_cons_of_mem _ hq, rest⟩

theorem pathRead_inst {q : Key} {o : Outcome} {rs : List Place} (h : PathRead c M q o rs)
    {j : Instance} (ho : o = .val (.inst j)) : InstanceAt c M q j rs := by
  cases h with
  | inst hi _ =>
    simp only [Outcome.val.injEq, Value.inst.injEq] at ho
    subst ho
    exact hi
  | missing _ _ _ _ _ _ _ _ _ => simp [Ctx.raise] at ho

theorem pathsReadW_inst {w : Outcome} {ks : List Key} {os : List Outcome} {rs : List Place}
    (h : PathsReadW c M w ks os rs) (hw : ∀ v, w ≠ .val v) :
    ∀ {k : Nat} {j : Instance}, os[k]? = some (.val (.inst j)) →
      ∃ q rsI, ks[k]? = some q ∧ InstanceAt c M q j rsI ∧ ∀ r ∈ rsI, r ∈ rs := by
  induction h with
  | nil => intro k j h; simp at h
  | read _ hp _ ih =>
    intro k j h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨_, _, rfl, pathRead_inst hp h, fun r hr => List.mem_append_left _ hr⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at h ⊢
      obtain ⟨q, rsI, hq, hi, hrs⟩ := ih h
      exact ⟨q, rsI, hq, hi, fun r hr => List.mem_append_right _ (hrs r hr)⟩
  | wrong _ _ ih =>
    intro k j h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact absurd h (hw _)
    | succ k =>
      simp only [List.getElem?_cons_succ] at h ⊢
      exact ih h

/-! ## Reading a supplied value -/

mutual

/-- **A read of a supplied value**: the next read on the way to the instance at a path it names, or
the size of a unit it names in that instance (`SupVia`). -/
theorem readsSup_via {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    ∀ {k : Nat} {σ : Place}, rs[k]? = some σ → SupVia c M (rs.take k) rv σ :=
  match h with
  | .wrong _ => fun h => by simp at h
  | .bool => fun h => by simp at h
  | .num _ => fun h => by simp at h
  | .text _ => fun h => by simp at h
  | .amount _ hj _ _ => fun h => by
    rcases split_append h with ⟨h1, h2⟩ | ⟨k', h1, h2, -⟩
    · obtain ⟨q, hq, p, s, rest, i', rsI, hq', hi, hrs, hn⟩ := pathsReadW_via hj h1
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact SupVia.next (.amount hf) hq' hi (fun r hr => h2 r (hrs r hr)) (hn.mono h2)
    · obtain ⟨k'', nm, j, hnm, hos, rfl⟩ :=
        Lemma.Ir.QuerySimGiven.sizePlaces_mem (List.mem_of_getElem? h1)
      obtain ⟨q, rsI, hq, hi, hrs⟩ :=
        pathsReadW_inst hj (fun v hv => by simp [Ctx.raise] at hv) hos
      rw [List.getElem?_map] at hnm hq
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hnm
      rw [hf] at hq
      simp only [Option.map_some, Option.some.injEq] at hq
      subst hq
      exact SupVia.size (.amount (List.mem_of_getElem? hf)) hi (fun r hr => h2 r (hrs r hr))
  | .ratio _ _ => fun h => by simp at h
  | .range _ ha hb _ => fun h => by
    rcases split_append h with ⟨h1, h2⟩ | ⟨k', h1, -, h3⟩
    · exact ((readsSup_via ha h1).mono h2).names (fun _ hf => .rangeLo hf)
    · exact ((readsSup_via hb h1).mono h3).names (fun _ hf => .rangeHi hf)
  | .list _ hI _ => fun h => by
    obtain ⟨x, hx, hv⟩ := readsItems_via hI h
    exact hv.names (fun _ hf => .item hx hf)
  | .rowsInst _ => fun h => by simp at h
  | .rowsRow => fun h => by simp at h
termination_by structural h

theorem readsItems_via {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {items : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e items rs os) :
    ∀ {k : Nat} {σ : Place}, rs[k]? = some σ → ∃ x ∈ items, SupVia c M (rs.take k) x σ :=
  match h with
  | .nil => fun h => by simp at h
  | .cons hx hr => fun h => by
    rcases split_append h with ⟨h1, h2⟩ | ⟨k', h1, -, h3⟩
    · exact ⟨_, List.mem_cons_self, (readsSup_via hx h1).mono h2⟩
    · obtain ⟨x, hx', hv⟩ := readsItems_via hr h1
      exact ⟨x, List.mem_cons_of_mem _ hx', hv.mono h3⟩
termination_by structural h

end

/-! ## The read of a step at a position -/

theorem single_get {α : Type} {x σ : α} {k : Nat} (h : [x][k]? = some σ) : σ = x := by
  cases k with
  | zero => simpa using h.symm
  | succ k => simp at h

theorem elementPlaces_index {op e : Expr} {Φ : Frame} {ts : List Thunk} {σ : Place}
    (h : σ ∈ elementPlaces op Φ ts e) :
    ∃ i t, ts[i]? = some t ∧ σ = ⟨Φ.extend op t (i + 1), e⟩ := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  unfold elementPlaces at hi
  rw [List.getElem?_mapIdx] at hi
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨i, t, ht, rfl⟩

theorem part_map {pre : List Place} {Φ : Frame} {e : Expr} {xs : List Expr} {σ : Place}
    (hσ : σ ∈ xs.map (fun x => (⟨Φ, x⟩ : Place))) (hx : ∀ x ∈ xs, x ∈ e.parts)
    (hb : e.bodyOp? = none) : ReadVia c M pre ⟨Φ, e⟩ σ := by
  obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hσ
  exact .part (hx x hx') (by simp [hb])

theorem part_list {pre : List Place} {Φ : Frame} {e : Expr} {xs : List Expr} {σ : Place}
    {k : Nat} (hk : (xs.map (fun x => (⟨Φ, x⟩ : Place)))[k]? = some σ)
    (hx : ∀ x ∈ xs, x ∈ e.parts) (hb : e.bodyOp? = none) : ReadVia c M pre ⟨Φ, e⟩ σ :=
  part_map (List.mem_of_getElem? hk) hx hb

/-- The list operand of a list operator, read first. -/
theorem part_op {pre : List Place} {Φ : Frame} {e l : Expr}
    (hx : l ∈ e.parts) (hb : ∀ l' b, e.bodyOp? = some (l', b) → l = l') :
    ReadVia c M pre ⟨Φ, e⟩ ⟨Φ, l⟩ :=
  .part hx hb

/-- **The read of a step at the position `k` is read after the reads before it** (`ReadVia`, with
`pre = rs.take k`). -/
theorem step_readVia {π : Place} {rs : List Place} {o : Outcome} (h : Step c M π rs o)
    {k : Nat} {σ : Place} (hk : rs[k]? = some σ) : ReadVia c M (rs.take k) π σ := by
  obtain ⟨Φ, e⟩ := π
  cases h with
  | boolean => simp at hk
  | number => simp at hk
  | text => simp at hk
  | self => simp at hk
  | apply => simp at hk
  | list => simp at hk
  | givenPresent _ _ => simp at hk
  | «name» hD hm _ =>
    rw [single_get hk]
    exact ReadVia.name rfl hD hm
  | binder ht hF =>
    rw [forces_reads' hF] at hk
    exact .binder rfl ht (List.mem_of_getElem? hk)
  | project he hD hm _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · rw [single_get h1]
      exact .member rfl hp he hD hm
  | projectNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | givenBound hb hF =>
    rw [forces_reads' hF] at hk
    exact .arg rfl hb (List.mem_of_getElem? hk)
  | givenSupplied hb hD hm hr hR => exact .supplied rfl hb hD hm hr (readsSup_via hR hk)
  | givenFallback _ _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | @unit _ fs os osS _ hg _ _ =>
    rcases split_append hk with ⟨h1, -⟩ | ⟨k', h1, h2, -⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h1)
      exact .part (by simp only [Expr.parts]; exact List.mem_map.mpr ⟨f, hf, rfl⟩)
        (by simp [Expr.bodyOp?])
    · obtain ⟨k'', nm, j, hnm, hos, rfl⟩ :=
        Lemma.Ir.QuerySimGiven.sizePlaces_mem (List.mem_of_getElem? h1)
      obtain ⟨p, hp, hpj⟩ := gets_index hg hos
      rw [List.getElem?_map] at hnm hp
      obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hnm
      rw [hf] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      subst hp
      exact .unitSize rfl (List.mem_of_getElem? hf)
        (h2 _ (List.mem_map.mpr ⟨f, List.mem_of_getElem? hf, rfl⟩)) hpj
  | sizeOf hΦ hD he _ _ =>
    rw [single_get hk]
    exact .size rfl hΦ hD he
  | prim _ _ => exact part_list hk (fun x hx => by simpa [Expr.parts] using hx) rfl
  | violate _ _ => exact part_list hk (fun x hx => by simpa [Expr.parts] using hx) rfl
  | range _ _ =>
    have hσ := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl <;> exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | lower _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | upper _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | member _ _ =>
    have hσ := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl <;> exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | append _ _ =>
    have hσ := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl <;> exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | top _ _ =>
    have hσ := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl <;> exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | lookup _ _ =>
    have hσ := List.mem_of_getElem? hk
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · exact part_map hσ (fun x hx => by simp [Expr.parts, hx]) rfl
  | and hJ _ =>
    exact part_map (getJunction_sub hJ _ (List.mem_of_getElem? hk))
      (fun x hx => by simpa [Expr.parts] using hx) rfl
  | or hJ _ =>
    exact part_map (getJunction_sub hJ _ (List.mem_of_getElem? hk))
      (fun x hx => by simpa [Expr.parts] using hx) rfl
  | choose hC =>
    obtain ⟨x, rfl, hx⟩ := chooses_mem hC _ (List.mem_of_getElem? hk)
    refine .part ?_ (by simp [Expr.bodyOp?])
    rcases hx with rfl | ⟨b, hb, rfl | rfl⟩
    · simp [Expr.parts]
    · simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨b, List.mem_reverse.mp hb, by simp⟩
    · simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨b, List.mem_reverse.mp hb, by simp⟩
  | map _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | mapNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | filter hl hv _ _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · obtain ⟨i, t, ht, rfl⟩ := elementPlaces_index (List.mem_of_getElem? h1)
      exact .elem rfl hp hl hv ht
  | filterNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | sort hl hv _ _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · obtain ⟨i, t, ht, rfl⟩ := elementPlaces_index (List.mem_of_getElem? h1)
      exact .elem rfl hp hl hv ht
  | sortNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | find hl hv hF =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · rcases finds_mem hF _ (List.mem_of_getElem? h1) with ⟨i, t, ht, rfl⟩ | ⟨t, ht, hσ⟩
      · rw [Nat.add_comm 1 i]
        exact .elem rfl hp hl hv ht
      · exact .pick (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) hp hl hv ht hσ
  | findNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | any hl hv hJ _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · obtain ⟨i, t, ht, rfl⟩ :=
        elementPlaces_index (getJunction_sub hJ _ (List.mem_of_getElem? h1))
      exact .elem rfl hp hl hv ht
  | anyNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | all hl hv hJ _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · obtain ⟨i, t, ht, rfl⟩ :=
        elementPlaces_index (getJunction_sub hJ _ (List.mem_of_getElem? h1))
      exact .elem rfl hp hl hv ht
  | allNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | sum hl hv _ _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · obtain ⟨i, t, ht, rfl⟩ := elementPlaces_index (List.mem_of_getElem? h1)
      exact .elem rfl hp hl hv ht
  | sumNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | product hl hv _ _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · obtain ⟨i, t, ht, rfl⟩ := elementPlaces_index (List.mem_of_getElem? h1)
      exact .elem rfl hp hl hv ht
  | productNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | first hl hv hF =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · rw [forces_reads' hF] at h1
      exact .pick (Or.inl rfl) hp hl hv List.mem_cons_self (List.mem_of_getElem? h1)
  | firstEmpty _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | firstNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | last hl hv ht hF =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, -⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · rw [forces_reads' hF] at h1
      exact .pick (Or.inr (Or.inl rfl)) hp hl hv (List.mem_of_getLast? ht)
        (List.mem_of_getElem? h1)
  | lastEmpty _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | lastNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | unique hl hv hK _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, h3⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · rcases keys_via hK h1 with ⟨t, ht, hσ⟩ | ⟨t, ht, rt, j, ps, hj, hrt, hkp, hσ⟩
      · exact .pick (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hp hl hv ht hσ
      · exact .keyPlace (Or.inl rfl) hp hl hv ht hj (fun r hr => h3 r (hrt r hr)) hkp hσ
  | uniqueNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
  | index hl hv hK _ =>
    rcases split_cons hk with ⟨rfl, rfl⟩ | ⟨k', h1, hp, h3⟩
    · exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])
    · rcases keys_via hK h1 with ⟨t, ht, hσ⟩ | ⟨t, ht, rt, j, ps, hj, hrt, hkp, hσ⟩
      · exact .pick (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hp hl hv ht hσ
      · exact .keyPlace (Or.inr rfl) hp hl hv ht hj (fun r hr => h3 r (hrt r hr)) hkp hσ
  | indexNone _ _ =>
    rw [single_get hk]
    exact .part (by simp [Expr.parts]) (by simp [Expr.bodyOp?])

/-! ## The prefix form of `step_hold` -/

section Hold

open FramesSitedProof Ren

variable {C : Check}

theorem reads_hold {t : Thunk} {σ : Place} (ht : HoldT C t) (hσ : σ ∈ t.reads) :
    HoldF C σ.frame := by
  cases t with
  | ready v => simp [Thunk.reads] at hσ
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hσ
    subst hσ
    cases ht with
    | pending hf => exact hf

theorem instNext_hold {pre : List Place} {i : Instance} {s : Key} {σ : Place}
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o) (hi : HoldI C i)
    (h : InstNext c M pre i s σ) : HoldF C σ.frame := by
  cases h with
  | app _ => exact hi.frameOf _
  | list _ _ => exact hi.frame _
  | row _ _ hp hm ht hσ =>
    exact reads_hold (HoldV.list_inv (hM _ hp (hi.frame _) _ hm) _ (List.mem_of_getElem? ht)) hσ

theorem instanceAt_hold_pre {pre : List Place} {q : Key} {i : Instance} {rsI : List Place}
    (hroot : C.inst (.mk c.prog.root [] []))
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o)
    (h : InstanceAt c M q i rsI) (hrs : ∀ r ∈ rsI, r ∈ pre) : HoldI C i :=
  (instanceAt_sit (sound_restrict hM) hroot (h.congr (eqOn_restrict_sub hrs))).1

/-- **The prefix form of `step_hold`**: a read after `pre` is in a frame that satisfies `C` when
the frame of `π` does, the root satisfies `C.inst`, the outcomes of `pre` in frames that satisfy
`C` satisfy it, and `C.bind` holds of the elements of the lists that `π` reads in its frame in
`pre`. -/
theorem readVia_hold {pre : List Place} {π σ : Place} (hroot : C.inst (.mk c.prog.root [] []))
    (hbind : ∀ l v ts, (⟨π.frame, l⟩ : Place) ∈ pre → M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ t ∈ ts, C.bind π.frame.instance t)
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o)
    (hF : HoldF C π.frame) (h : ReadVia c M pre π σ) : HoldF C σ.frame := by
  cases h with
  | part _ _ => exact hF
  | size _ _ _ _ => exact hF
  | «name» _ _ _ => exact hF.instance'.frame _
  | binder _ ht hσ => exact reads_hold (hF.binder ht) hσ
  | arg _ hb hσ => exact reads_hold (hF.instance'.argument hb) hσ
  | member _ hp hj _ _ => exact (HoldV.inst_inv (hM _ hp hF _ hj)).frame _
  | elem _ hp hl hv ht =>
    have hmem := List.mem_of_getElem? ht
    exact HoldF.extend hF (HoldV.asList_inv (hM _ hp hF _ hl) hv _ hmem)
      (hbind _ _ _ hp hl hv _ hmem) _
  | pick _ hp hl hv ht hσ => exact reads_hold (HoldV.asList_inv (hM _ hp hF _ hl) hv _ ht) hσ
  | keyPlace _ hp hl hv ht hj hrt hk hσ =>
    have hT := HoldV.asList_inv (hM _ hp hF _ hl) hv _ ht
    have hJ := HoldV.inst_inv
      (forces_sit (sound_restrict hM) (hj.congr (eqOn_restrict_sub hrt)) hT).1
    exact keyPlaces_sit hJ hk _ hσ
  | unitSize _ _ hp hj => exact (HoldV.inst_inv (hM _ hp hF _ hj)).sizeFrame
  | supplied _ _ _ _ _ hv =>
    cases hv with
    | next _ _ hi hrs hn => exact instNext_hold hM (instanceAt_hold_pre hroot hM hi hrs) hn
    | size _ hi hrs => exact (instanceAt_hold_pre hroot hM hi hrs).sizeFrame

/-- **The prefix form of `step_hold`, at a position of a step**: the read `rs[k]` is in a frame
that satisfies `C` when the outcomes of the reads before it do. -/
theorem step_hold_prefix {π : Place} {rs : List Place} {o : Outcome} {k : Nat} {σ : Place}
    (hroot : C.inst (.mk c.prog.root [] []))
    (hbind : ∀ l v ts, (⟨π.frame, l⟩ : Place) ∈ rs.take k → M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ t ∈ ts, C.bind π.frame.instance t)
    (hM : ∀ r ∈ rs.take k, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o')
    (hF : HoldF C π.frame) (h : Step c M π rs o) (hk : rs[k]? = some σ) : HoldF C σ.frame :=
  readVia_hold hroot hbind hM hF (step_readVia h hk)

end Hold

end StepPrefix

end Lemma.Ir
