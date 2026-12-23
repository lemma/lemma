module
public import Proofs.QuerySimBasic
public import Proofs.RecursiveRowDescent

/-! Only accepting requests can introduce rows at a site. Their single representative
has no owner. An inherited argument on such a row is ordinary data, including
a possibly lazy list. Its elements have no instance type even when forced. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepthW QueryDepthW.Rank

variable {w₁ w : World} {O₁ O : Key → Prop}

theorem SimWorlds.source (h : SimWorlds w₁ w O₁ O) : TS.Hyp w₁ w.ctx.ann :=
  ⟨⟨by rw [h.prog]; exact h.planned, h.ann, h.intake₁⟩⟩

theorem SimWorlds.captured (h : SimWorlds w₁ w O₁ O) {Φ : Frame} {D : Definition}
    {m : MemberDecl} {fb : Option Expr} {l d k : Nat} (hr : w.Rows)
    (hag : LocalAgree w₁ w O₁ O ⟨Φ, .given l fb⟩)
    (hd : w₁.ctx.prog.definitions[Φ.instance.definition]? = some D)
    (hm : D.member l = some m) (decl : m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d))
    {x : Nat} {t : Thunk} (ht : (w₁.ctx.prog.rowInstance Φ.instance l d k).argument x = some t) :
    Inherited w d x t := by
  obtain ⟨z, n, mem, _, rfl⟩ := RecursiveRows.row_argument_inv hd hm ht
  obtain ⟨R, hR, valid⟩ := RecursiveRows.assignments_of_capture h.source.setup.structural hd hm decl mem
  obtain ⟨_, a, _, ha, hg, _, _, htr, _⟩ := valid.2 _ mem
  have good := hag.good hr
  rw [h.ann] at good
  obtain ⟨_, _, tied⟩ := good.inv.1
  obtain ⟨_, _, _, _, _, _, hframe, _⟩ := tiedW_inv (by simp) tied
  have hi := TS.GivenP.row_instance_typed h.source (TS.frameW_inv hframe).2.1 hd hm decl k
  have typ := TS.GivenP.arg_thunk ht hi hR ha
  have su : a.ty.Suppliable := by
    cases eq : a.ty with
    | elem => rw [eq] at htr; exact htr
    | list => rw [eq] at htr; exact Or.inl htr
    | keyed => rw [eq] at htr; exact htr.elim
  refine ⟨R, a, n.expr, Φ.instance.frame z, ?_, ha, hg, su, rfl, (w₁.ctx.prog.rowInstance Φ.instance l d k).frame x, a.ty, htr, ?_⟩
  · rw [← h.prog]; exact hR
  · rw [← h.prog]; exact typ

theorem data_rigid {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem}
    (ht : ValTyW P A Φ v (.elem E)) (he : E.NoInstance) : v.Rigid :=
  TS.GivenP.rigid_of_scalar ht (by cases E <;> first | rfl | cases he)

theorem ElemCov.of_data {π : Place} {Φ : Frame} {t : Thunk} {E : Elem} (hr : w.Rows)
    (he : E.NoInstance) (ht : ThunkTyW w.ctx.prog w.ctx.ann Φ t (.elem E)) :
    ElemCov w π t := by
  cases t with
  | ready v => cases ht with | ready hv => exact .scalar (data_rigid hv he)
  | pending => exact .ordinary hr he ht

theorem DataRead.elem {π ρ : Place} {t : Thunk} (h : DataRead w ρ)
    (hW : SimWorlds w₁ w O₁ O) (hr : w.Rows) (ht : ElemFrom w₁ ρ t) :
    ElemCov w π t := by
  obtain ⟨Φ, T, he, typ⟩ := h
  rw [← hW.prog] at typ
  obtain ⟨d, Γ, a, T', hp, ht', tr⟩ := TS.pending_read (w := w₁) typ
  have tel := tr t (TS.elemFrom_ok hW.source ht d Γ a hp T' ht')
  rw [hW.prog] at tel
  cases T with
  | elem => exact tel.elim
  | list E => exact ElemCov.of_data hr (E := E) he tel
  | keyed => exact he.elim

theorem DataRead.covered {π ρ : Place} {o : Outcome} (h : DataRead w ρ)
    (hW : SimWorlds w₁ w O₁ O) (hr : w.Rows) (ho : MayOut w₁ ρ o) (hp : MayBePresent w π) :
    Covered w π o := by
  by_cases hv : ∀ v, o = .val v → v.Rigid
  · exact Covered.free hp hv
  obtain ⟨v, rfl, hn⟩ := not_forall.mp hv |>.imp fun _ h => not_imp.mp h
  obtain ⟨Φ, T, he, typ⟩ := h
  rw [← hW.prog] at typ
  have val := TS.pending_val typ (TS.mayOut_ok hW.source ho) hn
  rw [hW.prog] at val
  cases val with
  | list hh => exact Covered.of_present_list hp rfl fun t ht => ElemCov.of_data hr he (hh t ht)
  | scalar hs => exact (hn (TS.ofElem_rigid _ _ hs)).elim
  | inst | row | keyed | keyedList => exact he.elim

/-- A memo of source reads respects the ordinary element type. -/
def DataMemo (w : World) (M : Memo) (rs : List Place) : Prop :=
  ∀ r ∈ rs, ∀ Φ E, E.NoInstance →
    ThunkTyW w.ctx.prog w.ctx.ann Φ (.pending r.expr r.frame) (.elem E) →
    ∀ v, M r = some (.val v) → v.Rigid

theorem DataMemo.sub {M : Memo} {rs rs' : List Place} (h : DataMemo w M rs)
    (sub : ∀ r ∈ rs', r ∈ rs) : DataMemo w M rs' := fun r hr => h r (sub r hr)

theorem SimWorlds.dataMemo {M : Memo} {rs : List Place} (h : SimWorlds w₁ w O₁ O)
    (hm : ∀ r ∈ rs, ∀ o, M r = some o → MayOut w₁ r o) : DataMemo w M rs := by
  intro r hr Φ E he ht v hv
  rw [← h.prog] at ht
  by_contra hn
  exact hn (data_rigid (TS.pending_val ht (TS.mayOut_ok h.source (hm r hr _ hv)) hn) he)

theorem SimWorlds.force_data {t : Thunk} {o : Outcome} {Φ : Frame} {E : Elem}
    (h : SimWorlds w₁ w O₁ O) (ho : ForceOut w₁ t o) (he : E.NoInstance)
    (ht : ThunkTyW w.ctx.prog w.ctx.ann Φ t (.elem E)) :
    ∀ v, o = .val v → v.Rigid := by
  intro v hv
  rw [← h.prog] at ht
  by_contra hn
  exact hn (data_rigid (TS.forceOut_ok h.source ho v hv hn Φ _ ht) he)

end Lemma.Ir
