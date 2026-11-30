module
public import Proofs.PrimitiveSound
public import Proofs.EvidenceOfPlan

/-! The definitions of the proof of type soundness (`CORE.md` 12, theorem 1).

The proof has a local part and a global part. The local part says that the outcome of a place is typed
when the places that its rule reads are (`SoundIn`), for every form of expression. The global part
runs that through the places of an answer, in order. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- `Γ ⊢ e : T` without the rule of subsumption at the root, the principal typing (6.3): its premises are typings with subsumption. -/
inductive TypedP (P : Program) : Scope → Expr → Ty → Prop where
  | boolean {Γ : Scope} {b : Bool} : TypedP P Γ (.boolean b) (.elem .boolean)
  | number {Γ : Scope} {q : ℚ} (h : Fits q) : TypedP P Γ (.number q) (.elem .number)
  | text {Γ : Scope} {s : List Nat} (h : s.length < 2 ^ bits)
      (hs : ∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)) :
      TypedP P Γ (.text s) (.elem .text)
  | given {Γ : Scope} {l : Nat} {fb : Option Expr} {T : Ty}
      (hT : P.memberTy Γ.definition l = some T)
      (hf : ∀ f, fb = some f → Typed P Γ f T) :
      TypedP P Γ (.given l fb) T
  | name {Γ : Scope} {l : Nat} {T : Ty} (h : P.memberTy Γ.definition l = some T) :
      TypedP P Γ (.name l) T
  | binder {Γ : Scope} {k : Nat} {T : Ty} (h : Γ.binders[k]? = some T) : TypedP P Γ (.binder k) T
  | self {Γ : Scope} (hw : Ty.WF P Γ.definition (.elem (.inst {Γ.definition}))) :
      TypedP P Γ .self (.elem (.inst {Γ.definition}))
  | project {Γ : Scope} {e : Expr} {l : Nat} {s : Finset Nat} {T : Ty}
      (he : Typed P Γ e (.elem (.inst s)))
      (hm : ∀ d ∈ s, ∃ T', P.memberTy d l = some T' ∧ Ty.Sub T'.callee T)
      (hw : Ty.WF P Γ.definition T) :
      TypedP P Γ (.project e l s T) T
  | apply {Γ : Scope} {f n : Nat} {args : List (Nat × Expr)}
      (ha : ∀ a ∈ args, (∃ T, P.memberTy f a.1 = some T) ∧
        (((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven)))
      (hb : ∀ a ∈ args, ∀ T, P.memberTy f a.1 = some T → Typed P Γ a.2 T)
      (hw : Ty.WF P Γ.definition (.elem (.inst {f}))) :
      TypedP P Γ (.apply f n args) (.elem (.inst {f}))
  | unit {Γ : Scope} {fs : List (Expr × Nat × Nat × Int)} {ss : List (Finset Nat)}
      (hne : fs ≠ [])
      (hf : ∀ f ∈ fs, f.2.1 < P.measures.length ∧ f.2.2.2 ≠ 0)
      (hss : ss.length = fs.length)
      (hi : ∀ p ∈ fs.zip ss, Typed P Γ p.1.1 (.elem (.inst p.2)))
      (ht : ∀ p ∈ fs.zip ss, ∀ d ∈ p.2, ((P.definitions[d]?).bind (·.size p.1.2.1 p.1.2.2.1)).isSome)
      (hone : ∀ f ∈ fs, ∀ g ∈ fs, f.2.1 = g.2.1 → f.1 = g.1)
      (hd : P.combDim (fs.map fun f => (f.2.1, f.2.2.2)) ≠ 0)
      (hw : Ty.WF P Γ.definition
        (.elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2))))))) :
      TypedP P Γ (.unit fs)
        (.elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2))))))
  | prim {Γ : Scope} {op : Op} {es : List Expr} {ts : List Elem} {E : Elem}
      (hl : es.length = ts.length)
      (hts : ∀ p ∈ es.zip ts, Typed P Γ p.1 (.elem p.2))
      (ho : opType op (ts.zip (es.map Expr.lit?)) = some E)
      (hw : Ty.WF P Γ.definition (.elem E)) :
      TypedP P Γ (.prim op es) (.elem E)
  | range {Γ : Scope} {lo hi : Expr} {r : RangeOf}
      (hlo : Typed P Γ lo (.elem r.elem)) (hhi : Typed P Γ hi (.elem r.elem)) :
      TypedP P Γ (.range lo hi) (.elem (.range r))
  | lower {Γ : Scope} {e : Expr} {r : RangeOf} (h : Typed P Γ e (.elem (.range r))) :
      TypedP P Γ (.lower e) (.elem r.elem)
  | upper {Γ : Scope} {e : Expr} {r : RangeOf} (h : Typed P Γ e (.elem (.range r))) :
      TypedP P Γ (.upper e) (.elem r.elem)
  | member {Γ : Scope} {x e : Expr} {r : RangeOf} (hx : Typed P Γ x (.elem r.elem))
      (he : Typed P Γ e (.elem (.range r))) : TypedP P Γ (.member x e) (.elem .boolean)
  | and {Γ : Scope} {es : List Expr} (h : ∀ e ∈ es, Typed P Γ e (.elem .boolean)) :
      TypedP P Γ (.and es) (.elem .boolean)
  | or {Γ : Scope} {es : List Expr} (h : ∀ e ∈ es, Typed P Γ e (.elem .boolean)) :
      TypedP P Γ (.or es) (.elem .boolean)
  | choose {Γ : Scope} {d : Expr} {bs : List (Expr × Expr)} {T : Ty}
      (hd : Typed P Γ d T)
      (hc : ∀ b ∈ bs, Typed P Γ b.1 (.elem .boolean))
      (hb : ∀ b ∈ bs, Typed P Γ b.2 T)
      (hw : Ty.WF P Γ.definition T) :
      TypedP P Γ (.choose d bs T) T
  | violate {Γ : Scope} {g : Nat} {es : List Expr} {Es : List Elem} {T : Ty}
      (hl : Es.length = es.length) (h : ∀ p ∈ es.zip Es, Typed P Γ p.1 (.elem p.2))
      (ha : ∀ E ∈ Es, E.IsArgument) (hw : Ty.WF P Γ.definition T) :
      TypedP P Γ (.violate g es T) T
  | list {Γ : Scope} {es : List Expr} {E : Elem}
      (h : ∀ e ∈ es, Typed P Γ e (.elem E))
      (hw : Ty.WF P Γ.definition (.list E)) :
      TypedP P Γ (.list es E) (.list E)
  | append {Γ : Scope} {a b : Expr} {E : Elem}
      (ha : Typed P Γ a (.list E)) (hb : Typed P Γ b (.list E)) (hw : Ty.WF P Γ.definition (.list E)) :
      TypedP P Γ (.append a b) (.list E)
  | map {Γ : Scope} {l b : Expr} {E E' : Elem}
      (hl : Typed P Γ l (.list E)) (hb : Typed P (Γ.push (.elem E)) b (.elem E')) :
      TypedP P Γ (.map l b) (.list E')
  | filter {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      TypedP P Γ (.filter l c) (.list E)
  | sort {Γ : Scope} {l k : Expr} {E K : Elem} {dir : Direction}
      (hl : Typed P Γ l (.list E)) (hk : Typed P (Γ.push (.elem E)) k (.elem K))
      (ho : K.Ordered) : TypedP P Γ (.sort l k dir) (.list E)
  | find {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      TypedP P Γ (.find l c) (.elem E)
  | any {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      TypedP P Γ (.any l c) (.elem .boolean)
  | all {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P (Γ.push (.elem E)) c (.elem .boolean)) :
      TypedP P Γ (.all l c) (.elem .boolean)
  | sum {Γ : Scope} {l b : Expr} {E T : Elem}
      (hl : Typed P Γ l (.list E)) (hb : Typed P (Γ.push (.elem E)) b (.elem T))
      (hT : T = .number ∨ ∃ m, T = .measure m) (hw : Ty.WF P Γ.definition (.elem T)) :
      TypedP P Γ (.sum l b T) (.elem T)
  | product {Γ : Scope} {l b : Expr} {E T : Elem}
      (hl : Typed P Γ l (.list E)) (hb : Typed P (Γ.push (.elem E)) b (.elem T))
      (hT : T = .number ∨ T = .measure .ratio) :
      TypedP P Γ (.product l b) (.elem T)
  | top {Γ : Scope} {l c : Expr} {E : Elem}
      (hl : Typed P Γ l (.list E)) (hc : Typed P Γ c (.elem .number)) :
      TypedP P Γ (.top l c) (.list E)
  | first {Γ : Scope} {l : Expr} {E : Elem} (hl : Typed P Γ l (.list E)) :
      TypedP P Γ (.first l) (.elem E)
  | last {Γ : Scope} {l : Expr} {E : Elem} (hl : Typed P Γ l (.list E)) :
      TypedP P Γ (.last l) (.elem E)
  | unique {Γ : Scope} {l : Expr} {E : Elem} {s : Finset Nat} {ps : List KeyPart}
      (hl : Typed P Γ l (.list E)) (hs : E.instDefs = some s) (hk : KeyParts P s ps) :
      TypedP P Γ (.unique l) (.elem .boolean)
  | index {Γ : Scope} {l : Expr} {E : Elem} {s : Finset Nat} {ps : List KeyPart}
      (hl : Typed P Γ l (.list E)) (hs : E.instDefs = some s) (hk : KeyParts P s ps)
      (hw : Ty.WF P Γ.definition (.keyed s ps)) :
      TypedP P Γ (.index l) (.keyed s ps)
  | lookup {Γ : Scope} {t : Expr} {ks : List Expr} {s : Finset Nat} {ps : List KeyPart}
      (ht : Typed P Γ t (.keyed s ps)) (hl : ks.length = ps.length)
      (hk : ∀ p ∈ ks.zip ps, Typed P Γ p.1 (.elem p.2.elem))
      (hw : Ty.WF P Γ.definition (.elem (.inst s))) :
      TypedP P Γ (.lookup t ks) (.elem (.inst s))

theorem Elem.Sub.trans {a b c : Elem} (h : Elem.Sub a b) (h' : Elem.Sub b c) : Elem.Sub a c := by
  cases h with
  | refl => exact h'
  | inst h1 =>
    cases h' with
    | refl => exact Elem.Sub.inst h1
    | inst h2 => exact Elem.Sub.inst (h1.trans h2)
  | row h1 =>
    cases h' with
    | refl => exact Elem.Sub.row h1
    | inst h2 => exact Elem.Sub.row (h2 h1)

theorem Ty.Sub.trans {a b c : Ty} (h : Ty.Sub a b) (h' : Ty.Sub b c) : Ty.Sub a c := by
  cases h with
  | refl => exact h'
  | elem h1 =>
    cases h' with
    | refl => exact Ty.Sub.elem h1
    | elem h2 => exact Ty.Sub.elem (h1.trans h2)
  | list h1 =>
    cases h' with
    | refl => exact Ty.Sub.list h1
    | list h2 => exact Ty.Sub.list (h1.trans h2)
  | keyed h1 =>
    cases h' with
    | refl => exact Ty.Sub.keyed h1
    | keyed h2 => exact Ty.Sub.keyed (h1.trans h2)
    | keyedList h2 =>
      refine Ty.Sub.keyedList (Elem.Sub.trans ?_ h2)
      exact Elem.Sub.inst h1
  | keyedList h1 =>
    cases h' with
    | refl => exact Ty.Sub.keyedList h1
    | list h2 => exact Ty.Sub.keyedList (h1.trans h2)

/-- A value of a list type is a list or a table with keys, with the elements that the type is of. -/
theorem ValTy.asList {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem} {n : Nat}
    (h : ValTy P A Φ v (.list E) n) :
    ∃ ts, v.asList? = some ts ∧ ts.length ≤ n ∧ ∀ t ∈ ts, ThunkTy P A Φ t (.elem E) 0 := by
  cases h with
  | list hl ht => exact ⟨_, rfl, hl, ht⟩
  | keyedList hl hi hs =>
    refine ⟨_, rfl, by simpa using hl, fun t ht => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ThunkTy.ready (ValTy.inst (hi r hr) (hs r hr))

/-- The elements of a value of a list type that is read as a list. -/
theorem ValTy.elements {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem} {n : Nat}
    {ts : List Thunk} (h : ValTy P A Φ v (.list E) n) (hva : v.asList? = some ts) :
    ts.length ≤ n ∧ ∀ t ∈ ts, ThunkTy P A Φ t (.elem E) 0 := by
  obtain ⟨u, hu, hl, h⟩ := h.asList
  rw [hva] at hu
  cases hu
  exact ⟨hl, h⟩

/-- Every typing has a principal typing, of which it is a subsumption. -/
theorem Typed.principal {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∃ T', Ty.Sub T' T ∧ TypedP P Γ e T' := by
  induction h with
  | sub h hs hw ih =>
    obtain ⟨T', h1, h2⟩ := ih
    exact ⟨T', h1.trans hs, h2⟩
  | _ => first | exact ⟨_, Ty.Sub.refl _, by constructor <;> assumption⟩

/-- A size that is a value is a positive number, and the outcome of its row. -/
theorem sizeOut_val {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {v : Value}
    (h : sizeOut c Φ m u oe = some (.val v)) : ∃ q, numOf v = some q ∧ 0 < q ∧ oe = .val v := by
  cases oe with
  | violation S hS => simp [sizeOut] at h
  | val v0 =>
    simp only [sizeOut] at h
    split at h
    · rename_i q hq
      split at h
      · simp [Ctx.raise] at h
      · rename_i hle
        simp only [Option.some.injEq, Outcome.val.injEq] at h
        subst h
        exact ⟨q, hq, by simpa using hle, rfl⟩
    · simp at h

/-- The places of sizes are in the size frames of the instances among the outcomes. -/
theorem sizePlaces_mem {names : List (Nat × Nat)} {os : List Outcome} {p : Place}
    (h : p ∈ sizePlaces names os) :
    ∃ (m u : Nat) (j : Instance), (Outcome.val (.inst j)) ∈ os ∧ p = ⟨j.sizeFrame, .sizeOf m u⟩ := by
  unfold sizePlaces at h
  obtain ⟨⟨nm, o⟩, hmem, hf⟩ := List.mem_filterMap.mp h
  obtain ⟨-, ho⟩ := List.of_mem_zip hmem
  simp only at hf
  split at hf
  · rename_i j
    simp only [Option.some.injEq] at hf
    subst hf
    exact ⟨nm.1, nm.2, j, ho, rfl⟩
  · simp at hf

/-- The places of the sizes that an amount's factors name, in the instances at the paths it names. -/
theorem mem_sizePlaces_fs {α : Type} {fs : List α} {g : α → Nat × Nat} {os : List Outcome}
    {p : Place} (h : p ∈ sizePlaces (fs.map g) os) :
    ∃ (f : α) (j : Instance), (f, Outcome.val (.inst j)) ∈ fs.zip os ∧
      p = ⟨j.sizeFrame, .sizeOf (g f).1 (g f).2⟩ := by
  unfold sizePlaces at h
  obtain ⟨⟨nm, o⟩, hmem, hf⟩ := List.mem_filterMap.mp h
  rw [List.zip_map_left] at hmem
  obtain ⟨⟨f, o'⟩, hmem', heq⟩ := List.mem_map.mp hmem
  simp only [Prod.map, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp only [id_eq] at hf
  cases o' with
  | violation S hS => simp at hf
  | val v =>
    cases v with
    | inst j =>
      simp only [Option.some.injEq] at hf
      exact ⟨f, j, hmem', hf.symm⟩
    | _ => simp at hf

/-- The expression of the place of a size (7.11), which no program holds. -/
def Expr.IsSizeOf : Expr → Prop
  | .sizeOf .. => True
  | _ => False

/-- No typing is of the place of a size. -/
theorem Typed.not_sizeOf {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ¬ e.IsSizeOf := by
  induction h with
  | sub _ _ _ ih => exact ih
  | _ => simp [Expr.IsSizeOf]

end Lemma.Ir
