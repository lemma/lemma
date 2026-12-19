module
public import Specification.Link.Steps

/-! `InstanceAt` read from the left. The Lean `InstanceAt` adds the last step of a
key; the Rust reads the steps of a key from the first (`instance_at`). `ReadFrom` is `InstanceAt`
from the instance at a prefix of a key, and `instanceAt_append` says that the two are one. -/

@[expose] public section

namespace Lemma.Ir

/-- The instance that the steps of a key lead to from an instance, and the places read on the way: an
application, or a row of a list that a member holds. -/
inductive ReadFrom (c : Ctx) (M : Memo) : Instance → Key → Instance → List Place → Prop where
  | nil {I : Instance} : ReadFrom c M I [] I []
  | app {I J K : Instance} {n : Nat} {l : Option Nat} {e : Expr} {rest : Key} {rs : List Place}
      (he : c.evidence.application I.definition n = some (l, e))
      (h : M ⟨I.frameOf l, e⟩ = some (.val (.inst J))) (hp : J.path = I.path ++ [.application n])
      (hr : ReadFrom c M J rest K rs) :
      ReadFrom c M I (.application n :: rest) K (⟨I.frameOf l, e⟩ :: rs)
  | row {I R K : Instance} {l k : Nat} {D : Definition} {m : MemberDecl} {ts : List Thunk}
      {t : Thunk} {rt : List Place} {rest : Key} {rs : List Place}
      (hD : c.prog.definitions[I.definition]? = some D) (hmm : D.member l = some m)
      (hm : M ⟨I.frame l, m.expr⟩ = some (.val (.list ts))) (ht : ts[k]? = some t)
      (h : Forces M t rt (.val (.inst R)))
      (hp : R.path = I.path ++ [.label l, .position (k + 1)])
      (hr : ReadFrom c M R rest K rs) :
      ReadFrom c M I (.label l :: .position (k + 1) :: rest) K
        (⟨I.frame l, m.expr⟩ :: (rt ++ rs))

/-- The instance at a path has that path. -/
theorem InstanceAt.path {c : Ctx} {M : Memo} {q : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt c M q I rs) : I.path = q := by
  cases h with
  | root hq => subst hq; rfl
  | app _ _ _ hp _ => exact hp
  | row _ _ _ _ _ _ hp _ => exact hp

/-- A path of an instance does not end with a label. -/
theorem InstanceAt.not_label {c : Ctx} {M : Memo} {p : Key} {l : Nat} {I : Instance}
    {rs : List Place} (h : InstanceAt c M (p ++ [.label l]) I rs) : False := by
  generalize hq : p ++ [Segment.label l] = q at h
  cases h with
  | root hq' => subst hq'; simp at hq
  | app _ _ _ _ hq' =>
    have := congrArg List.getLast? (hq.trans hq'); simp at this
  | row _ _ _ _ _ _ _ hq' =>
    have := congrArg List.getLast? (hq.trans hq'); simp at this

/-- Reading one step more at the end. -/
theorem ReadFrom.snoc_app {c : Ctx} {M : Memo} {I K J : Instance} {r : Key} {rs : List Place}
    {n : Nat} {l : Option Nat} {e : Expr} (hr : ReadFrom c M I r K rs)
    (he : c.evidence.application K.definition n = some (l, e))
    (h : M ⟨K.frameOf l, e⟩ = some (.val (.inst J))) (hp : J.path = K.path ++ [.application n]) :
    ReadFrom c M I (r ++ [.application n]) J (rs ++ [⟨K.frameOf l, e⟩]) := by
  induction hr with
  | nil => exact .app he h hp .nil
  | app he' h' hp' hr ih => exact .app he' h' hp' (ih he h hp)
  | row hD hmm hm ht h' hp' hr ih =>
    simpa using ReadFrom.row hD hmm hm ht h' hp' (ih he h hp)

theorem ReadFrom.snoc_row {c : Ctx} {M : Memo} {I K R : Instance} {r : Key} {rs : List Place}
    {l k : Nat} {D : Definition} {m : MemberDecl} {ts : List Thunk} {t : Thunk} {rt : List Place}
    (hr : ReadFrom c M I r K rs)
    (hD : c.prog.definitions[K.definition]? = some D) (hmm : D.member l = some m)
    (hm : M ⟨K.frame l, m.expr⟩ = some (.val (.list ts))) (ht : ts[k]? = some t)
    (h : Forces M t rt (.val (.inst R))) (hp : R.path = K.path ++ [.label l, .position (k + 1)]) :
    ReadFrom c M I (r ++ [.label l, .position (k + 1)]) R (rs ++ [⟨K.frame l, m.expr⟩] ++ rt) := by
  induction hr with
  | nil => simpa using ReadFrom.row hD hmm hm ht h hp .nil
  | app he' h' hp' hr ih => simpa using ReadFrom.app he' h' hp' (ih hD hm hp)
  | row hD' hmm' hm' ht' h' hp' hr ih =>
    simpa using ReadFrom.row hD' hmm' hm' ht' h' hp' (ih hD hm hp)

/-- `InstanceAt` of a path that continues the path of an instance at a path. -/
theorem InstanceAt.append {c : Ctx} {M : Memo} {p r : Key} {I K : Instance} {rs1 rs2 : List Place}
    (hi : InstanceAt c M p I rs1) (hr : ReadFrom c M I r K rs2) :
    InstanceAt c M (p ++ r) K (rs1 ++ rs2) := by
  induction hr generalizing p rs1 with
  | nil => simpa using hi
  | @app I J K' n l e rest rs he h hp hr ih =>
    have hpath := hi.path
    have h1 := InstanceAt.app (q := p ++ [.application n]) hi he h (by rw [hp, hpath]) rfl
    have := ih h1
    simpa using this
  | @row I R K' l k D m ts t rt rest rs hD hmm hm ht h hp hr ih =>
    have hpath := hi.path
    have h1 := InstanceAt.row (q := p ++ [.label l, .position (k + 1)]) hi hD hmm hm ht h
      (by rw [hp, hpath]) rfl
    have := ih h1
    simpa using this

/-- An instance at a path is read from the root instance. -/
theorem InstanceAt.readFrom {c : Ctx} {M : Memo} {q : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt c M q I rs) : ReadFrom c M (.mk c.prog.root [] []) q I rs := by
  induction h with
  | root hq => subst hq; exact .nil
  | @app q p i j n l e rs hi he h hp hq ih =>
    subst hq
    have := ih.snoc_app (J := j) he h (by rw [hp, hi.path])
    simpa using this
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht h hp hq ih =>
    subst hq
    have := ih.snoc_row (R := r) hD hmm hm ht h (by rw [hp, hi.path])
    simpa using this

/-- Reading the steps of a key from the root instance is the instance at the key. -/
theorem InstanceAt.of_readFrom {c : Ctx} {M : Memo} {q : Key} {I : Instance} {rs : List Place}
    (h : ReadFrom c M (.mk c.prog.root [] []) q I rs) : InstanceAt c M q I rs := by
  have := InstanceAt.append (InstanceAt.root (c := c) (M := M) rfl) h
  simpa using this

/-- The places that a forced thunk reads are in the memo. -/
theorem Forces.in_memo {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) : ∀ r ∈ rs, M r ≠ none := by
  cases h with
  | ready => simp
  | pending h => simp [h]

theorem Forces.fun {M : Memo} {t : Thunk} {rs rs' : List Place} {o o' : Outcome}
    (h : Forces M t rs o) (h' : Forces M t rs' o') : rs = rs' ∧ o = o' := by
  cases h with
  | ready => cases h' with | ready => exact ⟨rfl, rfl⟩
  | pending h => cases h' with | pending h' => exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

theorem Forces.mono {M M' : Memo} (hM : ∀ x v, M x = some v → M' x = some v) {t : Thunk}
    {rs : List Place} {o : Outcome} (h : Forces M t rs o) : Forces M' t rs o := by
  cases h with
  | ready => exact .ready
  | pending h => exact .pending (hM _ _ h)

theorem Forces.length_le {M : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) : rs.length ≤ 1 := by
  cases h <;> simp

/-- The places read to find an instance are in the memo. -/
theorem ReadFrom.in_memo {c : Ctx} {M : Memo} {I K : Instance} {r : Key} {rs : List Place}
    (h : ReadFrom c M I r K rs) : ∀ x ∈ rs, M x ≠ none := by
  induction h with
  | nil => simp
  | app he h hp hr ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [h]
    · exact ih x hx
  | row hD hmm hm ht h hp hr ih =>
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · simp [hm]
    · exact h.in_memo x hx
    · exact ih x hx

/-- The instance that the steps of a key lead to, and the places read, are determined. -/
theorem ReadFrom.fun {c : Ctx} {M : Memo} {I K K' : Instance} {r : Key} {rs rs' : List Place}
    (h : ReadFrom c M I r K rs) (h' : ReadFrom c M I r K' rs') : K = K' ∧ rs = rs' := by
  induction h generalizing K' rs' with
  | nil => cases h' with | nil => exact ⟨rfl, rfl⟩
  | app he h hp hr ih =>
    cases h' with
    | app he' h' hp' hr' =>
      rw [he] at he'
      obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using he'
      have := Option.some.inj (h.symm.trans h')
      obtain rfl : _ := by simpa using this
      obtain ⟨rfl, rfl⟩ := ih hr'
      exact ⟨rfl, rfl⟩
  | row hD hmm hm ht h hp hr ih =>
    cases h' with
    | row hD' hmm' hm' ht' h'' hp' hr' =>
      rw [hD] at hD'
      obtain rfl := Option.some.inj hD'
      rw [hmm] at hmm'
      obtain rfl := Option.some.inj hmm'
      have := Option.some.inj (hm.symm.trans hm')
      obtain rfl : _ := by simpa using this
      rw [ht] at ht'
      obtain rfl := Option.some.inj ht'
      obtain ⟨rfl, hv⟩ := Forces.fun h h''
      obtain rfl : _ := by simpa using hv
      obtain ⟨rfl, rfl⟩ := ih hr'
      exact ⟨rfl, rfl⟩

/-- `InstanceAt` is determined by the key. -/
theorem InstanceAt.fun {c : Ctx} {M : Memo} {q : Key} {I I' : Instance} {rs rs' : List Place}
    (h : InstanceAt c M q I rs) (h' : InstanceAt c M q I' rs') : I = I' ∧ rs = rs' :=
  ReadFrom.fun h.readFrom h'.readFrom

/-- The places read to find an instance are in the memo. -/
theorem InstanceAt.in_memo {c : Ctx} {M : Memo} {q : Key} {I : Instance} {rs : List Place}
    (h : InstanceAt c M q I rs) : ∀ x ∈ rs, M x ≠ none :=
  h.readFrom.in_memo

/-- An instance found in a memo is found in a memo that extends it. -/
theorem ReadFrom.mono {c : Ctx} {M M' : Memo} (hM : ∀ x v, M x = some v → M' x = some v)
    {I K : Instance} {r : Key} {rs : List Place} (h : ReadFrom c M I r K rs) :
    ReadFrom c M' I r K rs := by
  induction h with
  | nil => exact .nil
  | app he h hp hr ih => exact .app he (hM _ _ h) hp ih
  | row hD hmm hm ht h hp hr ih =>
    exact .row hD hmm (hM _ _ hm) ht (h.mono hM) hp ih

/-- An item of a supplied list is read, and its reads are among those of the list. -/
theorem ReadsItems.reads_mem {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {e : Elem} {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) {x : ReqVal} (hx : x ∈ xs) :
    ∃ rs' o', ReadsSup c M Φ i l Tm (.elem e) x rs' o' ∧ ∀ y ∈ rs', y ∈ rs := by
  induction xs generalizing rs os with
  | nil => simp at hx
  | cons x0 xs ih =>
    cases h with
    | cons hx' hr =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, _, hx', fun y hy => List.mem_append_left _ hy⟩
      · obtain ⟨rs', o', h1, h2⟩ := ih hr hx
        exact ⟨rs', o', h1, fun y hy => List.mem_append_right _ (h2 y hy)⟩

/-- A path that the request makes or may yet make, among those of an amount, is read. -/
theorem PathsReadW.read_of {c : Ctx} {M : Memo} {w : Outcome} {qs : List Key} {os : List Outcome}
    {rj : List Place} (h : PathsReadW c M w qs os rj) {q : Key} (hq : q ∈ qs)
    (hok : c.PathMade q ∨ c.PathPending q) :
    ∃ o r, PathRead c M q o r ∧ ∀ x ∈ r, x ∈ rj := by
  revert hq hok
  induction h with
  | nil => intro hq; simp at hq
  | read _ hp _ ih =>
    intro hq hok
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, _, hp, fun x hx => List.mem_append_left _ hx⟩
    · obtain ⟨o, r, h1, h2⟩ := ih hq hok
      exact ⟨o, r, h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩
  | wrong hw _ ih =>
    intro hq hok
    rcases List.mem_cons.mp hq with rfl | hq
    · exact absurd hok hw
    · exact ih hq hok

end Lemma.Ir
