module
public import Proofs.ListVisibility

/-! A rejected list has a concrete definition and label at an unbound input site. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.RoomSpan

def ListDecision (P : Program) (A : Annotations) : Option (Usize × Usize) → Prop
  | none => ListsNeverMissing P A
  | some (d,l) => MissingAt P d.val (P.InputMember A d.val) l.val

theorem check_sites_spec {ctx : eval.context.Ctx} {P : Program} {A : Annotations}
    (env : ListCheck ctx P A)
    (room : ctx.tables.application_of.entries.val.length + memBefore P P.definitions.length + 1 <
      Usize.max) :
    plan.input_lists.check_sites ctx ⦃ r => ListDecision P A r ⦄ := by
  have root := env.prog.2.2.1.1
  unfold plan.input_lists.check_sites
  refine spec_bind (unbound_list_spec ctx env.prog ctx.program.root (by rw [root]; exact env.typed.1)
    none (fun _ => True) (fun _ => trivial)) ?_
  intro label post
  cases label with
  | some l =>
    simp only [spec_ok,ListDecision]
    obtain ⟨D,hd,m,mem,missing,eq,_⟩ := post
    exact ⟨D,hd,m,mem,missing,eq,.inl root⟩
  | none =>
    obtain ⟨edges,sites,he,hs,len,valid,atSite⟩ := inputAt_spec ctx P A env.tables env.prog
      (appAgree_of ctx env.prog env.wf env.tables) room
    simp only [he,hs,bind_ok]
    refine spec_mono (visible_missing_spec env edges sites len valid) ?_
    intro result check
    cases result with
    | none =>
      apply (listsNeverMissing_iff_sites env.typed atSite).mpr
      constructor
      · simp only [root] at post
        exact post
      · intro i v hv marked d l miss
        exact check d l ⟨i,v,hv,marked,miss⟩
    | some pair =>
      obtain ⟨d,l⟩ := pair
      obtain ⟨i,v,hv,marked,x,hx,eq,D,hd,m,mem,missing,lab,free⟩ := check
      exact ⟨D,hd,m,mem,missing,lab,(atSite _ _).mp (.inr ⟨i,v,hv,marked,x,hx,eq,free⟩)⟩

end Lemma.Link.RoomUnit
