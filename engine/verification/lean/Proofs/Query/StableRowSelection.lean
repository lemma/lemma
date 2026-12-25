module
public import Proofs.Query.StableRowSummary

/-! A viability certificate for the entry and its pending immediate
reads permits the ordinary widening closure. The conclusion preserves
the exact set of keys, including all path and row distinctions. -/

@[expose] public section
namespace Lemma.Ir

theorem Pending.first_edge {w : World} {π ρ : Place} (path : Pending w π ρ) :
    π = ρ ∨ ∃ σ, MayRead' w π σ ∧ Pending w σ ρ := by
  induction path with
  | here => exact .inl rfl
  | read _ read can ih =>
    rcases ih with rfl | ⟨σ,edge,path⟩
    · exact .inr ⟨_,read,.here can⟩
    · exact .inr ⟨σ,edge,.read path read can⟩

theorem SelectedDemand.certified {c : Ctx} {A : Annotations} {π : Place} {k : Key}
    (root : CanValue (c.accepting A).ctx A π)
    (arms : ∀ Φ d test body ty, π = ⟨Φ,.choose d [(test,body)] ty⟩ →
      ∀ ρ, MayRead' (c.widening A) π ρ → MayBePresent (c.widening A) ρ →
        CanValue (c.accepting A).ctx A ρ) :
    SelectedDemand c A π k ↔ SourceDemand c A π k := by
  refine ⟨fun h => h.1.1,fun src => ?_⟩
  by_cases single : ∃ Φ d test body ty, π = ⟨Φ,.choose d [(test,body)] ty⟩
  · obtain ⟨Φ,d,test,body,ty,rfl⟩ := single
    obtain ⟨Ψ,l,path,rest⟩ := src
    rcases path.first_edge with eq | ⟨σ,read,tail⟩
    · cases eq
    · exact choice_seeds.mpr ⟨path.head,root,σ,read,
        arms _ _ _ _ _ rfl _ read tail.head,Ψ,l,tail,rest⟩
  · exact (ordinary (fun Φ d test body ty eq => single ⟨Φ,d,test,body,ty,eq⟩)).mpr ⟨src,root⟩

/-- Equal definition, path and member do not suffice for general
memoization. A bound argument must retain at least its viability. -/
theorem argument_matters (c : Ctx) (A : Annotations) (d l g : Nat) (path : Key) (Φ : Frame)
    (ty : Ty) :
    CanValue c A ⟨(Instance.mk d path [(l,.pending (.boolean true) Φ)]).frame l,.given l none⟩ ∧
    ¬ CanValue c A ⟨(Instance.mk d path [(l,.pending (.violate g [] ty) Φ)]).frame l,.given l none⟩ := by
  constructor
  · refine .given ?_
    intro e Ψ bound
    have eq : some (Thunk.pending (.boolean true) Φ) = some (.pending e Ψ) := by
      simpa [Instance.frame,Frame.instance,Instance.argument,Instance.arguments] using bound
    cases eq
    exact .strict trivial (by simp [Expr.strictParts,Expr.bodyOp?])
  · intro can
    cases can with
    | strict form => cases form
    | given h =>
      have bad := h (.violate g [] ty) Φ
        (by simp [Instance.frame,Frame.instance,Instance.argument,Instance.arguments])
      cases bad with
      | strict form => cases form

namespace RowFork
open Lemma.Link.RequiredLoop

theorem selected (n : Nat) (k : Key) :
    SelectedDemand (context n) (annotations n) (place n) k ↔
      SourceDemand (context n) (annotations n) (place n) k := by
  have viableName : ∀ l D m, (program n).definitions[n+1]? = some D → D.member l = some m →
      (∃ fb, m.expr = .given l fb) →
      CanValue (context n) (annotations n) ⟨frame n 2,.name l⟩ := by
    rintro l D m hd hm ⟨fb,given⟩
    apply CanValueFor.name
    intro E a he ha
    obtain rfl := Option.some.inj (hd.symm.trans he)
    obtain rfl := Option.some.inj (hm.symm.trans ha)
    rw [given]
    exact .given (by intros; contradiction)
  have guardCan := viableName 0 _ guard (root_at n) rfl ⟨none,rfl⟩
  have rowsCan := viableName 1 _ (rows n) (root_at n) rfl ⟨_,rfl⟩
  have yes : CanValue (context n) (annotations n) ⟨frame n 2,.boolean true⟩ :=
    .strict trivial (by simp [Expr.strictParts,Expr.bodyOp?])
  have fieldCan : CanValue (context n) (annotations n) ⟨frame n 2,field n⟩ := by
    have inst := first_row_receiver (c := context n) (Φ := frame n 2)
      (l := 1) (m := rows n) (d := n) rfl (root_at n) rfl rfl (.inl rfl)
    exact .project (m := result (body n))
      (.strict trivial (by simpa [Expr.strictParts] using rowsCan)) inst
      (level_at (n := n) le_rfl) rfl ((level_summary (n := n) le_rfl _).mpr rfl)
  refine SelectedDemand.certified (.choose (.body guardCan yes)) ?_
  intro Φ d test arm ty eq ρ read pending
  rcases singleton_choice_read (Φ := frame n 2) (test := .name 0) (body := .boolean true)
      (d := field n) (ty := flag) read with rfl | rfl | rfl
  · exact guardCan
  · exact yes
  · exact fieldCan

end RowFork
end Lemma.Ir
