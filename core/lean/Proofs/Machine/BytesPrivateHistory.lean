module
public import Proofs.Machine.BytesPrivateCanon
public import Proofs.Machine.BytesGlobalMemo

/-! Composition of the physical table histories at inverse swaps. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.QueryWorld Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

def CanonHistory (W : eval.query.world.World) : Prop :=
  ∃ first, KeyTable.new = ok first ∧ IndexHistory first W.classes ∧
    IndexHistory first W.reached ∧ IndexHistory first W.renamer.memo

theorem CanonStart.history {W} (start : CanonStart W) : CanonHistory W := by
  obtain ⟨first,new,path,classes,reached,memo⟩ := start
  exact ⟨first,new,classes.symm ▸ path,reached.symm ▸ path,memo.symm ▸ path⟩

/-- Even before attaching a creation history, retain the actual insert
sequence from the incoming memo. Empty traversals preserve that allocation. -/
structure MemoStep (a b : KeyTable) : Prop where
  path : Inserts a b
  keep : ∀ first, KeyTable.new = ok first → IndexHistory first a → IndexHistory first b

theorem MemoStep.refl {a} : MemoStep a a := ⟨.refl,fun _ _ h => h⟩

theorem MemoStep.trans {a b c} (x : MemoStep a b) (y : MemoStep b c) : MemoStep a c :=
  ⟨x.path.trans y.path,fun first new h => y.keep first new (x.keep first new h)⟩

theorem renameStep {r h s id last final} (run : RenameSpace r h s id last final) :
    MemoStep r.memo last.memo := by
  refine ⟨?_,fun _ new prior => renameHistory run new prior.1⟩
  obtain ⟨p,n,hist⟩ := run
  suffices ∀ z t, History (fun (table,H,path,next) =>
      eval.query.canon.Renamer.cell_loop.body s table H path next)
      (CellSpace r.memo s id.val) z t → Inserts r.memo t.1 from this _ _ hist
  intro z t path
  induction path with
  | more eq event tail ih => exact ih
  | stop eq event =>
    obtain ⟨_,built,_,_,done⟩ := event
    simp only at done
    rw [done]
    exact built

theorem idMemo {s src z t} (run : IdMoves RenameSpace s src z t) :
    MemoStep z.1.memo t.1.memo := by
  induction run with
  | stop eq done =>
    unfold IdMove at done
    simp only at done
    rw [done]
    exact .refl
  | more eq event tail ih =>
    obtain ⟨_,_,_,_,_,move,_⟩ := event
    exact (renameStep move).trans ih

theorem placeMemo {s src z t} (run : PlaceMoves RenameSpace s src z t) :
    MemoStep z.1.memo t.1.memo := by
  induction run with
  | stop eq done =>
    unfold PlaceMove at done
    simp only at done
    rw [done]
    exact .refl
  | more eq event tail ih =>
    obtain ⟨_,_,_,_,move,_⟩ := event
    exact (renameStep move).trans ih

theorem swapMemo {s W h src dst V hv} (run : IdSwap RenameSpace s W h src dst V hv) :
    MemoStep W.renamer.memo V.renamer.memo := by
  obtain ⟨first,new,path⟩ := run
  exact idMemo path

theorem partMemo {s W h src dst V hv} (run : PartMoves RenameSpace s W h src dst V hv) :
    MemoStep W.renamer.memo V.renamer.memo := by
  obtain ⟨X,hx,Y,hy,_,a,_,b,_,c⟩ := run
  exact ((swapMemo a).trans (swapMemo b)).trans (swapMemo c)

theorem repMemo {s W h src dst V hv} (run : RepMoves RenameSpace s W h src dst V hv) :
    MemoStep W.renamer.memo V.renamer.memo := by
  cases src <;> cases dst <;> simp only [RepMoves] at run
  all_goals first | exact partMemo run | rw [run.2.1]; exact .refl

abbrev endMemo (q : MatEnd) : KeyTable :=
  q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.memo

theorem matMemo {id z t} (run : MatStorage RenameSpace id z t) :
    MemoStep z.1.renamer.memo (endMemo t) := by
  induction run with
  | @stop z t eq event =>
    obtain ⟨W,h,r,e,f,d,k⟩ := z
    obtain ⟨_,_,rfl⟩ := event
    exact .refl
  | @more z u t eq event tail ih =>
    obtain ⟨W,h,r,e,f,d,k⟩ := z
    obtain ⟨Y,hy,r',e',f',d',j⟩ := u
    obtain ⟨_,v,s,V,hv,X,hx,Z,hz,_,_,_,a,_,b,_,c,_,g⟩ := event
    exact ((((repMemo a).trans (swapMemo b)).trans (placeMemo c)).trans (placeMemo g)).trans ih

def ImageHistory (W V : eval.query.world.World) : Prop :=
  V.classes = W.classes ∧ V.reached = W.reached ∧ MemoStep W.renamer.memo V.renamer.memo

theorem ImageHistory.keep {W V} (step : ImageHistory W V) (prior : CanonHistory W) :
    CanonHistory V := by
  obtain ⟨first,new,classes,reach,memo⟩ := prior
  refine ⟨first,new,?_,?_,step.2.2.keep first new memo⟩
  · rwa [step.1]
  rwa [step.2.1]

theorem materialHistory {W h id c q} (run : MaterialSpace RenameSpace W h id c q) :
    ImageHistory W q.1 := by
  obtain ⟨v,src,r,e,f,d,X,r',e',f',d',is,Y,js,Z,_,_,_,_,_,_,_,_,_,_,path,_,_,_,_,memo,classes,reach,_⟩ := run
  refine ⟨classes,reach,?_⟩
  rw [memo]
  exact matMemo path

end Lemma.Machine.GlobalBytes
