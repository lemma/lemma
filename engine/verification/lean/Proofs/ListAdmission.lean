module
public import Proofs.ListVisibility
public import Proofs.ListFirst

/-! A rejected list has a concrete definition and label at an unbound input site, and it is the
first missing list in the order of the search. -/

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
      Usize.max) (ordered : AppEntriesOrdered ctx.tables P A) :
    plan.input_lists.check_sites ctx ⦃ r => ListDecision P A r ∧
      r.map (fun p => (p.1.val, p.2.val)) = P.firstMissingList A ⦄ := by
  have root := env.prog.2.2.1
  unfold plan.input_lists.check_sites
  refine spec_bind (unbound_list_spec ctx env.prog ctx.program.root (by rw [root]; exact env.typed.1)
    none (fun _ => True) (fun _ => trivial)) ?_
  intro label post
  cases label with
  | some l =>
    simp only [spec_ok,ListDecision]
    have missing := FirstAt.missing post
    obtain ⟨D,hd,m,mem,miss,eq,_⟩ := missing
    refine ⟨⟨D,hd,m,mem,miss,eq,.inl root⟩,?_⟩
    simp only [root] at post
    simp only [Option.map_some,root,firstMissingList_root post]
  | none =>
    have agree : AppAgree ctx P A := appAgree_of ctx env.prog env.wf env.tables
    obtain ⟨edges,sites,he,hs,len,valid,atSite,elen,mark⟩ := inputAt_spec ctx P A env.tables
      env.prog agree room
    obtain ⟨edges',he',order⟩ := spec_imp_exists (site_edges_order ctx P A env.tables env.prog agree
      (by omega) ordered)
    obtain rfl : edges = edges' := by rw [he] at he'; exact Result.ok_injective he'
    have noRoot : ∀ l, ¬MissingAt P P.root (fun _ => True) l := by simpa only [root] using post
    have first := firstMissingList_sites elen valid order mark noRoot
    simp only [he,hs,bind_ok]
    refine spec_mono (visible_missing_spec env edges sites len valid) ?_
    intro result check
    cases result with
    | none =>
      refine ⟨?_,(first.2 check).symm⟩
      apply (listsNeverMissing_iff_sites env.typed atSite).mpr
      constructor
      · exact noRoot
      · intro i v hv marked d l miss
        exact check d l ⟨i,v,hv,marked,miss⟩
    | some pair =>
      obtain ⟨d,l⟩ := pair
      obtain ⟨⟨i,v,hv,marked,x,hx,eq,D,hd,m,mem,missing,lab,free⟩,found⟩ := check
      exact ⟨⟨D,hd,m,mem,missing,lab,(atSite _ _).mp (.inr ⟨i,v,hv,marked,x,hx,eq,free⟩)⟩,
        (first.1 _ _ found).symm⟩

end Lemma.Link.RoomUnit
