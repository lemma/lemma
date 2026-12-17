module

public import Proofs.TypeSound.Defs
public import Proofs.Steps.RigidStep
public import Specification.Ir.QueryWorld

/-! A condition typed boolean in one scope of a place has boolean type in
every scope of that place. Dimensionless radicals can have two numeric
types, so this argument only distinguishes booleans, instances and other
scalar values. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace ScopeSkel

/-- The distinctions used to type conditions under different binder scopes. -/
def Elem.skel : Elem → Elem
  | .inst _ | .row _ => .inst ∅
  | .boolean => .boolean
  | _ => .number

def Ty.skel : Ty → Ty
  | .elem e => .elem (Elem.skel e)
  | .list e => .list (Elem.skel e)
  | .keyed _ _ => .list (.inst ∅)

/-- Two scopes of one definition whose binders have the same types up to `Ty.skel`. -/
def SkC (Γ Γ' : Scope) : Prop :=
  Γ.definition = Γ'.definition ∧ Γ.binders.map Ty.skel = Γ'.binders.map Ty.skel

theorem elemSub_skel {a b : Elem} (h : Elem.Sub a b) : Elem.skel a = Elem.skel b := by
  cases h <;> rfl

theorem tySub_skel {a b : Ty} (h : Ty.Sub a b) : Ty.skel a = Ty.skel b := by
  cases h with
  | refl => rfl
  | elem h => simp [Ty.skel, elemSub_skel h]
  | list h => simp [Ty.skel, elemSub_skel h]
  | keyed _ => rfl
  | keyedList h => cases h <;> rfl

theorem SkC.push {Γ Γ' : Scope} {t t' : Ty} (h : SkC Γ Γ') (ht : Ty.skel t = Ty.skel t') :
    SkC (Γ.push t) (Γ'.push t') :=
  ⟨h.1, by simp [Scope.push, ht, h.2]⟩

theorem SkC.binder {Γ Γ' : Scope} (h : SkC Γ Γ') {k : Nat} {T T' : Ty}
    (hT : Γ.binders[k]? = some T) (hT' : Γ'.binders[k]? = some T') : Ty.skel T = Ty.skel T' := by
  have := congrArg (·[k]?) h.2
  simp only [List.getElem?_map, hT, hT', Option.map_some, Option.some.injEq] at this
  exact this

private theorem range_skel (r : RangeOf) : Elem.skel r.elem = .number := by
  cases r <;> rfl

private def resultShape : Op → Elem
  | .lt | .le | .gt | .ge | .is | .not => .boolean
  | _ => .number

private theorem op_skel {op : Op} {args : List (Elem × Option ℚ)} {E : Elem}
    (h : opType op args = some E) : Elem.skel E = resultShape op := by
  unfold opType at h
  split at h
  all_goals first
    | contradiction
    | (cases h; rfl)
    | (split_ifs at h; cases h; rfl)
    | (first | unfold addType at h | unfold mulType at h | unfold divType at h
             | unfold powType at h | unfold roundType at h
       repeat' split at h
       all_goals cases h
       all_goals first | rfl | (unfold Elem.ofDim; split <;> rfl))

/-! ## Typings in two scopes -/

/-- **Two scopes of one definition with the same binder types up to `Ty.skel` type an expression
alike up to `Ty.skel`.** -/
theorem typed_skel {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h1 : Typed P Γ e T) :
    ∀ {Γ' : Scope} {T' : Ty}, Typed P Γ' e T' → SkC Γ Γ' → Ty.skel T = Ty.skel T' := by
  induction h1 with
  | sub _ hs _ ih =>
    intro Γ' T' h2 hc
    rw [← tySub_skel hs]
    exact ih h2 hc
  | boolean =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | number _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | text _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | given hT _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | given hT' _ =>
      rw [hc.1] at hT
      rw [hT] at hT'
      cases hT'
      rfl
  | «name» hT _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | «name» hT' =>
      rw [hc.1] at hT
      rw [hT] at hT'
      cases hT'
      rfl
  | binder hT =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | binder hT' => exact hc.binder hT hT'
  | self _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | project _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | apply _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | unit _ _ _ _ _ _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | range _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | lower _ _ | upper _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp ; simp only [Ty.skel, range_skel]
  | member _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | and _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | or _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | choose _ _ _ _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | violate _ _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | list _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | append _ _ _ iha _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | append ha' _ _ => exact iha ha' hc
  | map _ _ ihl ihb =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | map hl' hb' =>
      have h := ihl hl' hc
      simp only [Ty.skel, Ty.list.injEq] at h
      have h2 := ihb hb' (hc.push (by simp [Ty.skel, h]))
      simp only [Ty.skel, Ty.elem.injEq, Ty.list.injEq] at h2 ⊢
      exact h2
  | filter _ _ ihl _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | filter hl' _ => exact ihl hl' hc
  | sort _ _ _ ihl _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | sort hl' _ _ => exact ihl hl' hc
  | find _ _ ihl _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | find hl' _ =>
      have h := ihl hl' hc
      simp only [Ty.skel, Ty.list.injEq] at h
      simp [Ty.skel, h]
  | any _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | all _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | sum _ _ _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | product _ _ _ ihl ihb =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | product hl' hb' _ =>
      have h := ihl hl' hc
      simp only [Ty.skel, Ty.list.injEq] at h
      exact ihb hb' (hc.push (by simp [Ty.skel, h]))
  | top _ _ ihl _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | top hl' _ => exact ihl hl' hc
  | first _ ihl =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | first hl' =>
      have h := ihl hl' hc
      simp only [Ty.skel, Ty.list.injEq] at h
      simp [Ty.skel, h]
  | last _ ihl =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | last hl' =>
      have h := ihl hl' hc
      simp only [Ty.skel, Ty.list.injEq] at h
      simp [Ty.skel, h]
  | unique _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | index _ _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | lookup _ _ _ _ _ _ =>
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp; rfl
  | prim hl hts ho hw ih =>
    rename_i Γ0 op es ts E
    intro Γ' T' h2 hc; obtain ⟨T0, hs, hp⟩ := h2.principal; rw [← tySub_skel hs]
    cases hp with
    | prim hl' hts' ho' hw' =>
      simp only [Ty.skel, op_skel ho, op_skel ho']

/-- A type whose skeleton is boolean is boolean. -/
theorem skel_boolean {T : Ty} (h : Ty.skel T = .elem .boolean) : T = .elem .boolean := by
  cases T with
  | elem e => cases e <;> simp_all [Ty.skel, Elem.skel]
  | list e => simp [Ty.skel] at h
  | keyed _ _ => simp [Ty.skel] at h


/-! ## The scopes of a good frame -/

/-- The binders of a scope in which an expression occurs are of element types. -/
def ElemScope (Γ : Scope) : Prop := ∀ T ∈ Γ.binders, ∃ E, T = .elem E

theorem occ_elemScope {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) : ElemScope Γ := by
  induction h with
  | member => intro T hT; simp at hT
  | size => intro T hT; simp at hT
  | sizeOf => intro T hT; simp at hT
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ ih =>
    intro T hT
    simp only [Scope.push, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact ⟨_, rfl⟩
    · exact ih T hT
  | fallback _ _ ih => exact ih

theorem ofElem_skel {v : Value} {E E' : Elem} (h : v.OfElem E) (h' : v.OfElem E') :
    Elem.skel E = Elem.skel E' := by
  cases v <;> cases E <;> cases E' <;> first | rfl | contradiction

theorem ofElem_inst {i : Instance} {E : Elem} (h : (Value.inst i).OfElem E) : False := by
  cases E <;> simp [Value.OfElem] at h

/-- A value of two element types: of the same type up to `Elem.skel`. -/
theorem valTyW_skel {P : Program} {A : Annotations} {Φ Φ' : Frame} {v : Value} {E E' : Elem}
    {n n' : Nat} (h : ValTyW P A Φ v (.elem E) n) (h' : ValTyW P A Φ' v (.elem E') n') :
    Elem.skel E = Elem.skel E' := by
  cases h with
  | scalar hv =>
    cases h' with
    | scalar hv' => exact ofElem_skel hv hv'
    | inst _ _ => exact (ofElem_inst hv).elim
    | row _ _ _ => exact (ofElem_inst hv).elim
  | inst _ _ =>
    cases h' with
    | scalar hv' => exact (ofElem_inst hv').elim
    | inst _ _ => rfl
    | row _ _ _ => rfl
  | row _ _ _ =>
    cases h' with
    | scalar hv' => exact (ofElem_inst hv').elim
    | inst _ _ => rfl
    | row _ _ _ => rfl

theorem sizeOf_binder {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat} {k j : Nat}
    {op e : Expr} {Φ' : Frame} (hk : bs[k]? = some ((Thunk.pending e Φ', j), op)) :
    sizeOf Φ' < sizeOf (Frame.mk i bs ow) := by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hk)
  simp only [Frame.mk.sizeOf_spec, Prod.mk.sizeOf_spec, Thunk.pending.sizeOf_spec] at this ⊢
  omega

theorem zip3_mem {α β γ : Type} {l1 : List α} {l2 : List β} {l3 : List γ} {k : Nat} {a : α} {b : β}
    {c : γ} (h1 : l1[k]? = some a) (h2 : l2[k]? = some b) (h3 : l3[k]? = some c) :
    (a, (b, c)) ∈ l1.zip (l2.zip l3) :=
  List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr ⟨h1, List.getElem?_zip_eq_some.mpr ⟨h2, h3⟩⟩⟩

/-- A pending thunk of two types in one frame, when the scopes of its own frame agree: of the same
type up to `Ty.skel`. -/
theorem thunk_skel {P : Program} {A : Annotations} {Φ Φ' : Frame} {e : Expr} {T T' : Ty} {n n' : Nat}
    (hS : ∀ Γ ns Γ' ns', FrameTyW P A Φ' Γ ns → FrameTyW P A Φ' Γ' ns' → ElemScope Γ →
      ElemScope Γ' → SkC Γ Γ')
    (h : ThunkTyW P A Φ (.pending e Φ') T n) (h' : ThunkTyW P A Φ (.pending e Φ') T' n') :
    Ty.skel T = Ty.skel T' := by
  cases h with
  | pending hf ho ht _ htr =>
    cases h' with
    | pending hf' ho' ht' _ htr' =>
      have hc := hS _ _ _ _ hf hf' (occ_elemScope ho) (occ_elemScope ho')
      rw [← tySub_skel htr.1, ← tySub_skel htr'.1]
      exact typed_skel ht ht' hc

theorem goodP_frame {w : World} {A : Annotations} {π : Place} (h : GoodP w A π) :
    GoodF w A π.frame := by
  cases h with
  | mk _ hf => exact hf

/-- **The scopes that type a good frame agree up to `Ty.skel`.** -/
theorem frame_skel {w : World} {A : Annotations} (n : Nat) : ∀ Φ : Frame, sizeOf Φ < n →
    GoodF w A Φ → ∀ Γ ns Γ' ns', FrameTyW w.ctx.prog A Φ Γ ns → FrameTyW w.ctx.prog A Φ Γ' ns' →
      ElemScope Γ → ElemScope Γ' → SkC Γ Γ' := by
  induction n with
  | zero => intro Φ h; omega
  | succ n ih =>
    intro Φ hn hF Γ ns Γ' ns' h1 h2 he1 he2
    obtain ⟨i, bs, ow⟩ := Φ
    have hsub : ∀ Φ', sizeOf Φ' < sizeOf (Frame.mk i bs ow) → GoodF w A Φ' →
        ∀ Γ ns Γ' ns', FrameTyW w.ctx.prog A Φ' Γ ns → FrameTyW w.ctx.prog A Φ' Γ' ns' →
          ElemScope Γ → ElemScope Γ' → SkC Γ Γ' :=
      fun Φ' hlt => ih Φ' (by omega)
    cases hF with
    | mk hi hb =>
    cases h1 with
    | mk hw1 hi1 hd1 hl1 hn1 hb1 hz1 =>
    cases h2 with
    | mk hw2 hi2 hd2 hl2 hn2 hb2 hz2 =>
    refine ⟨hd1.symm.trans hd2, List.ext_getElem? fun k => ?_⟩
    simp only [List.getElem?_map]
    cases hk : bs[k]? with
    | none =>
      have e1 : Γ.binders[k]? = none := by
        rw [List.getElem?_eq_none_iff] at hk ⊢
        simp only [Frame.bound] at hl1
        omega
      have e2 : Γ'.binders[k]? = none := by
        rw [List.getElem?_eq_none_iff] at hk ⊢
        simp only [Frame.bound] at hl2
        omega
      rw [e1, e2]
    | some b =>
      obtain ⟨⟨t, j⟩, op⟩ := b
      have hlt : k < bs.length := (List.getElem?_eq_some_iff.mp hk).1
      simp only [Frame.bound] at hl1 hl2
      obtain ⟨T, hT⟩ : ∃ T, Γ.binders[k]? = some T :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨T', hT'⟩ : ∃ T, Γ'.binders[k]? = some T :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨m, hm⟩ : ∃ m, ns[k]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨m', hm'⟩ : ∃ m, ns'[k]? = some m := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [hT, hT']
      simp only [Option.map_some, Option.some.injEq]
      obtain ⟨E, rfl⟩ := he1 T (List.mem_of_getElem? hT)
      obtain ⟨E', rfl⟩ := he2 T' (List.mem_of_getElem? hT')
      have hz1' := hz1 _ (zip3_mem (l1 := bs) hk hT hm)
      have hz2' := hz2 _ (zip3_mem (l1 := bs) hk hT' hm')
      have hb1' := hb1 _ (zip3_mem (l1 := bs) hk hT hm)
      have hb2' := hb2 _ (zip3_mem (l1 := bs) hk hT' hm')
      simp only at hz1' hz2' hb1' hb2'
      have hB := hb k t j op hk
      by_cases hj : j = 0
      · subst hj
        cases hB with
        | zero hbo hg =>
          have hs := thunk_skel (fun Γ ns Γ' ns' => hsub _ (sizeOf_binder hk) (goodP_frame hg) Γ ns Γ' ns')
            (hz1' rfl E rfl) (hz2' rfl E' rfl)
          simp only [Ty.skel, Ty.list.injEq] at hs
          simp [Ty.skel, hs]
        | pos _ hj0 _ => exact absurd rfl hj0
      · have t1 := hb1' hj
        have t2 := hb2' hj
        cases hB with
        | zero _ _ => exact absurd rfl hj
        | pos _ _ ht =>
          cases ht with
          | ready _ =>
            cases t1 with
            | ready v1 =>
              cases t2 with
              | ready v2 => simp [Ty.skel, valTyW_skel v1 v2]
          | pending hg _ =>
            exact thunk_skel (fun Γ ns Γ' ns' => hsub _ (sizeOf_binder hk) (goodP_frame hg) Γ ns Γ' ns')
              t1 t2

/-! ## The places of a good frame -/

/-- **A principal typing and a typing of one expression in compatible scopes agree** up to
`Ty.skel`. -/
theorem typedP_skel {P : Program} {Γ Γ0 : Scope} {e : Expr} {T T0 : Ty} (hT : TypedP P Γ e T)
    (t0 : Typed P Γ0 e T0) (hc : SkC Γ Γ0) : Ty.skel T = Ty.skel T0 := by
  cases hT with
  | «name» h =>
    obtain ⟨T1, hs, hp⟩ := Typed.principal t0
    cases hp with
    | «name» h' =>
      rw [hc.1, h'] at h
      cases h
      exact tySub_skel hs
  | given h _ =>
    obtain ⟨T1, hs, hp⟩ := Typed.principal t0
    cases hp with
    | given h' _ =>
      rw [hc.1, h'] at h
      cases h
      exact tySub_skel hs
  | _ =>
    refine typed_skel ?_ t0 hc
    first
    | exact Typed.boolean
    | (apply Typed.number; assumption)
    | (apply Typed.text <;> assumption)
    | (apply Typed.binder; assumption)
    | (apply Typed.self; assumption)
    | (apply Typed.project <;> assumption)
    | (apply Typed.apply <;> assumption)
    | (apply Typed.unit <;> assumption)
    | (apply Typed.prim <;> assumption)
    | (apply Typed.range <;> assumption)
    | (apply Typed.lower; assumption)
    | (apply Typed.upper; assumption)
    | (apply Typed.member <;> assumption)
    | (apply Typed.and; assumption)
    | (apply Typed.or; assumption)
    | (apply Typed.choose <;> assumption)
    | (apply Typed.violate <;> assumption)
    | (apply Typed.list <;> assumption)
    | (apply Typed.append <;> assumption)
    | (apply Typed.map <;> assumption)
    | (apply Typed.filter <;> assumption)
    | (apply Typed.sort <;> assumption)
    | (apply Typed.find <;> assumption)
    | (apply Typed.any <;> assumption)
    | (apply Typed.all <;> assumption)
    | (apply Typed.sum <;> assumption)
    | (apply Typed.product <;> assumption)
    | (apply Typed.top <;> assumption)
    | (apply Typed.first; assumption)
    | (apply Typed.last; assumption)
    | (apply Typed.unique <;> assumption)
    | (apply Typed.index <;> assumption)
    | (apply Typed.lookup <;> assumption)

/-- **The scopes that type a place of a good frame type its expression alike** up to `Ty.skel`. -/
theorem place_skel {w : World} {A : Annotations} {ρ : Place} (hF : GoodF w A ρ.frame)
    {d1 d2 : Nat} {Γ1 Γ2 : Scope} {ns1 ns2 : List Nat} {a1 a2 : Ann}
    (h1 : QueryDepthW.PlaceTyW w.ctx.prog A ρ d1 Γ1 ns1 a1)
    (h2 : QueryDepthW.PlaceTyW w.ctx.prog A ρ d2 Γ2 ns2 a2)
    {T1 T2 : Ty} (t1 : Typed w.ctx.prog Γ1 ρ.expr T1) (t2 : Typed w.ctx.prog Γ2 ρ.expr T2) :
    Ty.skel T1 = Ty.skel T2 :=
  typed_skel t1 t2 (frame_skel (sizeOf ρ.frame + 1) _ (by omega) hF _ _ _ _ h1.2 h2.2
    (occ_elemScope h1.1) (occ_elemScope h2.1))

/-- **A place of a good frame typed boolean in one scope is typed boolean in every scope** that
types it (the form of `hcond` of `memoTyW_witnesses` over the scopes of the place). -/
theorem place_boolean {w : World} {A : Annotations} {ρ : Place} (hF : GoodF w A ρ.frame)
    {d0 : Nat} {Γ0 : Scope} {ns0 : List Nat} {a0 : Ann}
    (h0 : QueryDepthW.PlaceTyW w.ctx.prog A ρ d0 Γ0 ns0 a0)
    (t0 : Typed w.ctx.prog Γ0 ρ.expr (.elem .boolean)) :
    ∀ d Γ ns a, QueryDepthW.PlaceTyW w.ctx.prog A ρ d Γ ns a → ∀ T,
      TypedP w.ctx.prog Γ ρ.expr T → T = .elem .boolean := by
  intro d Γ ns a h T hT
  apply skel_boolean
  rw [typedP_skel hT t0 (frame_skel (sizeOf ρ.frame + 1) _ (by omega) hF _ _ _ _ h.2 h0.2
    (occ_elemScope h.1) (occ_elemScope h0.1))]
  rfl

/-- **A boolean is typed at a place of a good frame typed boolean in one of its scopes.** -/
theorem outAll_bool_place {w : World} {A : Annotations} {ρ : Place} (hF : GoodF w A ρ.frame)
    {d0 : Nat} {Γ0 : Scope} {ns0 : List Nat} {a0 : Ann}
    (h0 : QueryDepthW.PlaceTyW w.ctx.prog A ρ d0 Γ0 ns0 a0)
    (t0 : Typed w.ctx.prog Γ0 ρ.expr (.elem .boolean)) (x : Bool) :
    QueryDepthW.TS.OutAll w A ρ (.bool x) := by
  have hb := place_boolean hF h0 t0
  exact QueryDepthW.TS.outAll_of fun d Γ ns a hP T hT => by
    rw [hb d Γ ns a hP T hT]
    exact ValTyW.scalar (E := .boolean) trivial

end ScopeSkel

end Lemma.Ir
