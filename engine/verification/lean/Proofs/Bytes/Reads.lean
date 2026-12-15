module
public import Proofs.Machine.TypedFacts
public import Proofs.Machine.CostList
public import Proofs.Machine.RunPlaced
public import Proofs.Determinism

/-! The reads that `run_total` keeps (`PlacedInv`, `KeptRep`): one vector of places for each entry,
as long as the reads of the entry with their repeats. `CostOk` bounds only the distinct reads; the
plain length is bounded here, form by form of `Step`, from the caps of the plan and of the
representation:

* a place whose rule reads the operands of its expression reads at most its parts and the size of
  each of its factors: at most `2 * 2^28` (`Program.Counted`);
* a `given` that reads a supplied value reads at most a place for each part of each path of an
  amount and one for each factor: at most the cost of the value, `2^29`
  (`Ctx.RequestRepresentable`);
* a list operator reads its list and at most one place for each element, and one forced thunk: at
  most `2 + longest` (the list is the value of an entry, `listLen_le_longest`);
* `unique` and `index` read the list, then for each element its thunk and the places of the key of
  its instance: at most `1 + n * (1 + k)` with `n <= longest` and `k < nameLimit` (`D.key`,
  `Program.Counted`), so at most `1 + longest * nameLimit`.

So every entry reads at most `1 + longest * nameLimit` places (`readsLen_of_plan`), and every vector
of the kept reads fits in bytes (`placedInv_kept_bytes`). -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Bytes

open Lemma.Link Lemma.Ir Lemma.Machine

/-- The most places that the rule of an entry reads, with repeats. -/
def readsCap : Nat := 1 + longest * nameLimit

theorem forces_reads_le {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) : rs.length ≤ 1 := by
  cases h <;> simp

theorem getJunction_reads_le {M : Memo} {a : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M a ps rs os) : rs.length ≤ ps.length := by
  induction h with
  | nil => simp
  | hit => simp
  | next _ _ _ ih => simp only [List.length_cons]; omega

theorem mapM_opt_length {α β : Type} {f : α → Option β} {l : List α} {r : List β}
    (h : l.mapM f = some r) : r.length = l.length := by
  induction l generalizing r with
  | nil => simp at h; subst h; rfl
  | cons x l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [ih hys]

/-- The places of the key of an instance are as many as the key of its definition. -/
theorem keyPlaces_length {P : Program} {j : Instance} {ps : List Place}
    (h : keyPlaces P j = some ps) : ∃ D ∈ P.definitions, ps.length = D.key.length := by
  unfold keyPlaces at h
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨D, List.mem_of_getElem? hD, mapM_opt_length hm⟩

theorem keys_reads_le {c : Ctx} {M : Memo} {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (hk : ∀ D ∈ c.prog.definitions, D.key.length < nameLimit) (h : Keys c M ts rs os) :
    rs.length ≤ ts.length * nameLimit := by
  induction h with
  | nil => simp
  | cons hf hp _ _ ih =>
    have h1 := forces_reads_le hf
    obtain ⟨D, hD, hl⟩ := keyPlaces_length hp
    have h2 := hk D hD
    simp only [List.length_append, List.length_cons, Nat.succ_mul]
    omega
  | none hf _ _ ih =>
    have h1 := forces_reads_le hf
    simp only [List.length_append, List.length_cons, Nat.succ_mul]
    unfold nameLimit at *
    omega

theorem chooses_reads_le {M : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) : rs.length ≤ bs.length + 1 := by
  induction h with
  | default => simp
  | isTrue => simp
  | isFalse _ _ ih => simp only [List.length_cons]; omega
  | other => simp

theorem finds_reads_le {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o) :
    rs.length ≤ ts.length + 1 := by
  induction h with
  | nil => simp
  | isTrue _ hf => have := forces_reads_le hf; simp only [List.length_cons]; omega
  | isFalse _ _ ih => simp only [List.length_cons]; omega
  | other => simp

theorem sizePlaces_length_le (names : List (Nat × Nat)) (os : List Outcome) :
    (sizePlaces names os).length ≤ names.length := by
  unfold sizePlaces
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- The places that finding the instance at a path reads are at most the parts of the path. -/
theorem instanceAt_reads_le {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : rs.length ≤ q.length := by
  induction h with
  | root hq => simp
  | app _ _ _ _ hq ih => subst hq; simp only [List.length_append, List.length_cons]; omega
  | row _ _ _ _ _ hf _ hq ih =>
    have := forces_reads_le hf
    subst hq
    simp only [List.length_append, List.length_cons]
    omega

theorem pathRead_reads_le {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) : rs.length ≤ q.length := by
  cases h with
  | inst hi _ => exact instanceAt_reads_le hi
  | missing hi _ _ _ _ _ _ hq _ =>
    have := instanceAt_reads_le hi
    subst hq
    simp only [List.length_append, List.length_cons]
    omega

theorem pathsReadW_reads_le {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c M w ks os rs) : rs.length ≤ (ks.map List.length).sum := by
  induction h with
  | nil => simp
  | read _ hp _ ih =>
    have := pathRead_reads_le hp
    simp only [List.length_append, List.map_cons, List.sum_cons]
    omega
  | wrong _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem amount_paths_le (fs : List (Key × Nat × Nat × Int)) :
    ((fs.map (·.1)).map List.length).sum + fs.length ≤
      16 + (fs.map fun f => 8 * (f.1.length + 3)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

mutual

/-- Reading a supplied value reads at most its cost of places. -/
theorem readsSup_reads_le {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o) :
    rs.length ≤ rv.cost := by
  cases h with
  | wrong => simp
  | bool => simp
  | num => simp
  | text => simp
  | @amount _ _ fs os _ _ _ _ hj _ _ =>
    have h1 := pathsReadW_reads_le hj
    have h2 := sizePlaces_length_le (fs.map fun f => (f.2.1, f.2.2.1)) os
    have h3 := amount_paths_le fs
    simp only [List.length_map] at h2
    simp only [List.length_append, ReqVal.cost]
    omega
  | ratio => simp
  | range _ ha hb _ =>
    have h1 := readsSup_reads_le ha
    have h2 := readsSup_reads_le hb
    simp only [List.length_append, ReqVal.cost]
    omega
  | list _ hi _ =>
    have h1 := readsItems_reads_le hi
    simp only [ReqVal.cost]
    omega
  | rowsInst => simp
  | rowsRow => simp

theorem readsItems_reads_le {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) : rs.length ≤ ReqVal.costs xs := by
  cases h with
  | nil => simp [ReqVal.costs]
  | cons hx hr =>
    have h1 := readsSup_reads_le hx
    have h2 := readsItems_reads_le hr
    simp only [List.length_append, ReqVal.costs]
    omega

end

theorem flatMap_pairs_length (bs : List (Expr × Expr)) :
    (bs.flatMap fun b => [b.1, b.2]).length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b ∈ l2, R a b := by
  induction h with
  | nil => simp at ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

theorem elementPlaces_length (op : Expr) (Φ : Frame) (ts : List Thunk) (e : Expr) :
    (elementPlaces op Φ ts e).length = ts.length := by
  simp [elementPlaces]

/-- The places that the rule of a place reads, with repeats, are at most `readsCap`: for a memo
whose lists have at most `longest` elements, a program whose expressions have at most `2^28` parts
and whose keys fewer than `nameLimit` members, and a request whose values cost at most `2^29`. -/
theorem step_reads_le_of_list {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hlist : (π.expr.bodyOp? ≠ none ∨ ∃ e, π.expr = .unique e ∨ π.expr = .index e) →
      ∀ x v ts, M x = some (.val v) → v.asList? = some ts → ts.length ≤ longest)
    (hparts : c.prog.HasExpr π.expr → π.expr.parts.length ≤ 2 ^ 28)
    (hHas : c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hkey : ∀ D ∈ c.prog.definitions, D.key.length < nameLimit)
    (hreq : ∀ k rv, c.req k = some rv → rv.cost ≤ 2 ^ 29)
    (h : Step c M π rs o) : rs.length ≤ readsCap := by
  have hP : ∀ e : Expr, π.expr = e → (∀ m u, e ≠ .sizeOf m u) → e.parts.length ≤ 2 ^ 28 := by
    intro e he hne
    rcases hHas with hh | ⟨m, u, hh⟩
    · rw [← he]; exact hparts hh
    · exact absurd (hh.symm.trans he).symm (hne m u)
  have hcap : 2 ^ 29 + 2 ^ 28 + 2 ^ 28 + longest + 2 ≤ readsCap := by
    unfold readsCap longest nameLimit; omega
  cases h with
  | binder _ hf => have := forces_reads_le hf; omega
  | givenBound _ hf => have := forces_reads_le hf; omega
  | givenSupplied _ _ _ hr hs =>
    have h1 := readsSup_reads_le hs
    have h2 := hreq _ _ hr
    omega
  | @unit Φ fs os osS o _ _ _ =>
    have h1 := hP _ rfl (by intro m u h; cases h)
    have h2 := sizePlaces_length_le (fs.map fun f => (f.2.1, f.2.2.1)) os
    simp only [Expr.parts, List.length_map] at h1 h2
    simp only [List.length_append, List.length_map]
    omega
  | prim _ _ =>
    have h1 := hP _ rfl (by intro m u h; cases h)
    simp only [Expr.parts] at h1
    simp only [List.length_map]
    omega
  | violate _ _ =>
    have h1 := hP _ rfl (by intro m u h; cases h)
    simp only [Expr.parts] at h1
    simp only [List.length_map]
    omega
  | lookup _ _ =>
    have h1 := hP _ rfl (by intro m u h; cases h)
    simp only [Expr.parts, List.length_cons] at h1
    simp only [List.length_cons, List.length_map]
    omega
  | and hg _ =>
    have h1 := hP _ rfl (by intro m u h; cases h)
    have h2 := getJunction_reads_le hg
    simp only [Expr.parts] at h1
    simp only [List.length_map] at h2
    omega
  | or hg _ =>
    have h1 := hP _ rfl (by intro m u h; cases h)
    have h2 := getJunction_reads_le hg
    simp only [Expr.parts] at h1
    simp only [List.length_map] at h2
    omega
  | @choose Φ d bs ty rs o hc =>
    have h1 := hP _ rfl (by intro m u h; cases h)
    have h2 := chooses_reads_le hc
    have h3 := flatMap_pairs_length bs
    simp only [Expr.parts, List.length_cons, h3] at h1
    simp only [List.length_reverse] at h2
    omega
  | filter hl hv _ _ =>
    have := hlist (.inl (by simp [Expr.bodyOp?])) _ _ _ hl hv
    simp only [List.length_cons, elementPlaces_length]; omega
  | sort hl hv _ _ =>
    have := hlist (.inl (by simp [Expr.bodyOp?])) _ _ _ hl hv
    simp only [List.length_cons, elementPlaces_length]; omega
  | sum hl hv _ _ =>
    have := hlist (.inl (by simp [Expr.bodyOp?])) _ _ _ hl hv
    simp only [List.length_cons, elementPlaces_length]; omega
  | product hl hv _ _ =>
    have := hlist (.inl (by simp [Expr.bodyOp?])) _ _ _ hl hv
    simp only [List.length_cons, elementPlaces_length]; omega
  | find hl hv hf =>
    have := hlist (.inl (by simp [Expr.bodyOp?])) _ _ _ hl hv
    have := finds_reads_le hf
    simp only [List.length_cons]; omega
  | any hl hv hg _ =>
    have := hlist (.inl (by simp [Expr.bodyOp?])) _ _ _ hl hv
    have := getJunction_reads_le hg
    simp only [elementPlaces_length] at this
    simp only [List.length_cons]; omega
  | all hl hv hg _ =>
    have := hlist (.inl (by simp [Expr.bodyOp?])) _ _ _ hl hv
    have := getJunction_reads_le hg
    simp only [elementPlaces_length] at this
    simp only [List.length_cons]; omega
  | first _ _ hf => have := forces_reads_le hf; simp only [List.length_cons]; omega
  | last _ _ _ hf => have := forces_reads_le hf; simp only [List.length_cons]; omega
  | unique hl hv hk =>
    have h1 := hlist (.inr ⟨_,Or.inl rfl⟩) _ _ _ hl hv
    have h2 := keys_reads_le hkey hk
    have h3 := Nat.mul_le_mul_right nameLimit h1
    simp only [List.length_cons]
    unfold readsCap
    omega
  | index hl hv hk =>
    have h1 := hlist (.inr ⟨_,Or.inr rfl⟩) _ _ _ hl hv
    have h2 := keys_reads_le hkey hk
    have h3 := Nat.mul_le_mul_right nameLimit h1
    simp only [List.length_cons]
    unfold readsCap
    omega
  | _ => simp only [List.length_cons, List.length_nil]; omega

theorem step_reads_le {c : Ctx} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hlist : ∀ x v ts, M x = some (.val v) → v.asList? = some ts → ts.length ≤ longest)
    (hparts : c.prog.HasExpr π.expr → π.expr.parts.length ≤ 2 ^ 28)
    (hHas : c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hkey : ∀ D ∈ c.prog.definitions, D.key.length < nameLimit)
    (hreq : ∀ k rv, c.req k = some rv → rv.cost ≤ 2 ^ 29)
    (h : Step c M π rs o) : rs.length ≤ readsCap :=
  step_reads_le_of_list (fun _ => hlist) hparts hHas hkey hreq h

/-- Every entry of an answer of a plan reads at most `readsCap` places, with repeats. -/
theorem readsLen_of_plan {c : Ctx} {L : Limits} (hR : c.Representable) (hS : Setup c c.ann L)
    {E : List Entry} (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) :
    ∀ e ∈ E, e.reads.length ≤ readsCap := by
  intro e he
  have hC := hR.1.2.2.1
  have hparts : ∀ x, c.prog.HasExpr x → x.parts.length ≤ 2 ^ 28 := hC.2.2.2.2.2.2.2.1
  have hkey : ∀ D ∈ c.prog.definitions, D.key.length < nameLimit :=
    fun D hD => (hC.2.2.2.1 D hD).2.1
  have hreq : ∀ k rv, c.req k = some rv → rv.cost ≤ 2 ^ 29 := hR.2.2.2.2.2.2.2.2
  have hLL := listLen_le_longest hS hE hall
  have hlist : ∀ x v ts, Memo.ofEntries E x = some (.val v) → v.asList? = some ts →
      ts.length ≤ longest := by
    intro x v ts hx hv
    obtain ⟨e', he', -, ho⟩ := ofEntries_exists hx
    have := hLL e' he'
    rw [ho] at this
    cases v with
    | list ts' => simp [Value.asList?] at hv; subst hv; simpa [Outcome.listLen] using this
    | keyed rows => simp [Value.asList?] at hv; subst hv; simpa [Outcome.listLen] using this
    | _ => simp [Value.asList?] at hv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact step_reads_le hlist (hparts _) (placesInProgram_answer hS hE hall e he) hkey hreq
    (step_of_answer hE hi)

/-- A vector of at most `readsCap` places fits in bytes. -/
theorem readsCap_fits {n : Nat} (h : n ≤ readsCap) : VecFits n placeBytes := by
  unfold VecFits placeBytes isizeMax
  unfold readsCap longest nameLimit at h
  omega

/-- Every state of the loop of `run_total` over the queue keeps reads whose every vector fits in
bytes, for an answer of reference whose entries read at most `readsCap` places
(`readsLen_of_plan`). -/
theorem placedInv_kept_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits}
    {E : List Entry} {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize}
    (hdet : Determinism c) (hE : IsAnswer c E) (hR : ∀ e ∈ E, e.reads.length ≤ readsCap)
    (h : PlacedInv ctx c L E heap0 psR st) :
    ChunksFit st.2.2.1.val placeBytes := by
  obtain ⟨-, es, qL, pL, eL, -, -, -, -, -, henv, hkept, hsub, -⟩ := h
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  intro w hw
  obtain ⟨e, he, hrep⟩ := forall₂_mem_left hkept hw
  obtain ⟨e', he', hp⟩ := hsub e he
  have hr := (hdet es E hA hE e he e' he' hp.symm).2
  rw [hrep.length_eq, hr]
  exact readsCap_fits (hR e' he')

end Lemma.Bytes
