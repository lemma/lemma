module
public import Proofs.Determinism

/-! Theorem 5, explanation faithfulness (`CORE.md` 12): the outcome of a place and the places it
reads, in order, are determined by the outcomes of the places it reads. -/

@[expose] public section

namespace Lemma.Ir

/-- Two memos give the same outcome to every place in the list. -/
def Memo.EqOn (M M' : Memo) (rs : List Place) : Prop := ∀ r ∈ rs, M r = M' r

theorem Memo.EqOn.nil {M M' : Memo} : M.EqOn M' [] := by
  intro r hr; simp at hr

theorem Memo.EqOn.head {M M' : Memo} {π : Place} {rs : List Place} (h : M.EqOn M' (π :: rs)) :
    M π = M' π := h π (by simp)

theorem Memo.EqOn.tail {M M' : Memo} {π : Place} {rs : List Place} (h : M.EqOn M' (π :: rs)) :
    M.EqOn M' rs := fun r hr => h r (by simp [hr])

theorem Memo.EqOn.left {M M' : Memo} {a b : List Place} (h : M.EqOn M' (a ++ b)) : M.EqOn M' a :=
  fun r hr => h r (List.mem_append_left _ hr)

theorem Memo.EqOn.right {M M' : Memo} {a b : List Place} (h : M.EqOn M' (a ++ b)) :
    M.EqOn M' b := fun r hr => h r (List.mem_append_right _ hr)

theorem Memo.EqOn.single {M M' : Memo} {π : Place} (h : M.EqOn M' [π]) : M π = M' π :=
  h π (by simp)

theorem Memo.EqOn.get {M M' : Memo} {rs : List Place} (h : M.EqOn M' rs) {r : Place}
    {o : Outcome} (hr : r ∈ rs) (hm : M r = some o) : M' r = some o := by
  rw [← h r hr]; exact hm

theorem Forces.congr {M M' : Memo} {t : Thunk} {rs : List Place} {o : Outcome}
    (h : Forces M t rs o) (hc : M.EqOn M' rs) : Forces M' t rs o := by
  cases h with
  | ready => exact Forces.ready
  | pending hm => exact Forces.pending (hc.get (by simp) hm)

theorem Gets.congr {M M' : Memo} {ps : List Place} {os : List Outcome}
    (h : Gets M ps os) (hc : M.EqOn M' ps) : Gets M' ps os := by
  induction h with
  | nil => exact Gets.nil
  | cons hm _ ih => exact Gets.cons (hc.get (by simp) hm) (ih hc.tail)

theorem GetJunction.congr {M M' : Memo} {b : Bool} {ps rs : List Place} {os : List Outcome}
    (h : GetJunction M b ps rs os) (hc : M.EqOn M' rs) : GetJunction M' b ps rs os := by
  induction h with
  | nil => exact GetJunction.nil
  | hit hm hd => exact GetJunction.hit (hc.get (by simp) hm) hd
  | next hm hd hr ih => exact GetJunction.next (hc.get (by simp) hm) hd (ih hc.tail)

theorem Chooses.congr {M M' : Memo} {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    {rs : List Place} {o : Outcome} (h : Chooses M Φ bs d rs o) (hc : M.EqOn M' rs) :
    Chooses M' Φ bs d rs o := by
  induction h with
  | default hm => exact Chooses.default (hc.get (by simp) hm)
  | isTrue hc' hb => exact Chooses.isTrue (hc.get (by simp) hc') (hc.get (by simp) hb)
  | isFalse hc' hr ih => exact Chooses.isFalse (hc.get (by simp) hc') (ih hc.tail)
  | other hc' hn => exact Chooses.other (hc.get (by simp) hc') hn

theorem Finds.congr {c : Ctx} {op : Expr} {M M' : Memo} {Φ : Frame} {cond : Expr} {k : Nat}
    {ts : List Thunk} {rs : List Place} {o : Outcome} (h : Finds c M op Φ cond k ts rs o)
    (hc : M.EqOn M' rs) : Finds c M' op Φ cond k ts rs o := by
  induction h with
  | nil => exact Finds.nil
  | isTrue hc' hf => exact Finds.isTrue (hc.get (by simp) hc') (hf.congr hc.tail)
  | isFalse hc' hr ih => exact Finds.isFalse (hc.get (by simp) hc') (ih hc.tail)
  | other hc' hn => exact Finds.other (hc.get (by simp) hc') hn

theorem Keys.congr {c : Ctx} {M M' : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys c M ts rs os) (hc : M.EqOn M' rs) : Keys c M' ts rs os := by
  induction h with
  | nil => exact Keys.nil
  | cons hf hp hk hr ih =>
    exact Keys.cons (hf.congr hc.left.left) hp (hk.congr hc.left.right) (ih hc.right)
  | none hf hn hr ih => exact Keys.none (hf.congr hc.left) hn (ih hc.right)

theorem InstanceAt.congr {c : Ctx} {M M' : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) (hc : M.EqOn M' rs) : InstanceAt c M' q i rs := by
  induction h with
  | root hq => exact InstanceAt.root hq
  | app hi he hm hp hq ih =>
    exact InstanceAt.app (ih hc.left) he (hc.right.single ▸ hm) hp hq
  | row hi hD hmm hm ht hf hp hq ih =>
    exact InstanceAt.row (ih hc.left.left) hD hmm ((hc.left.right.single) ▸ hm) ht
      (hf.congr hc.right) hp hq

theorem InstancesAt.congr {c : Ctx} {M M' : Memo} {ks : List Key} {js : List Instance}
    {rs : List Place} (h : InstancesAt c M ks js rs) (hc : M.EqOn M' rs) :
    InstancesAt c M' ks js rs := by
  induction h with
  | nil => exact InstancesAt.nil
  | cons hi hr ih => exact InstancesAt.cons (hi.congr hc.left) (ih hc.right)

theorem PathRead.congr {c : Ctx} {M M' : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) (hc : M.EqOn M' rs) : PathRead c M' q o rs := by
  cases h with
  | inst hi hm => exact PathRead.inst (hi.congr hc) hm
  | missing hi hmp hD hmm hg hb hr hq hM =>
    exact PathRead.missing (hi.congr hc.left) hmp hD hmm hg hb hr hq (hc.right.single ▸ hM)

theorem PathsRead.congr {c : Ctx} {M M' : Memo} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsRead c M ks os rs) (hc : M.EqOn M' rs) :
    PathsRead c M' ks os rs := by
  induction h with
  | nil => exact PathsRead.nil
  | cons hi hr ih => exact PathsRead.cons (hi.congr hc.left) (ih hc.right)

theorem PathsReadW.congr {c : Ctx} {M M' : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rs : List Place} (h : PathsReadW c M w ks os rs) (hc : M.EqOn M' rs) :
    PathsReadW c M' w ks os rs := by
  induction h with
  | nil => exact PathsReadW.nil
  | read hok hp _ ih => exact PathsReadW.read hok (hp.congr hc.left) (ih hc.right)
  | wrong hw _ ih => exact PathsReadW.wrong hw (ih hc)

mutual

theorem ReadsSup.congr {c : Ctx} {M M' : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rs o)
    (hc : M.EqOn M' rs) : ReadsSup c M' Φ i l Tm T rv rs o := by
  cases h with
  | wrong hn => exact ReadsSup.wrong hn
  | bool => exact ReadsSup.bool
  | num hf => exact ReadsSup.num hf
  | text hs => exact ReadsSup.text hs
  | amount hs hj hg ho =>
    exact ReadsSup.amount hs (hj.congr hc.left) (hg.congr hc.right) ho
  | ratio hs ho => exact ReadsSup.ratio hs ho
  | range hs ha hb ho =>
    exact ReadsSup.range hs (ReadsSup.congr ha hc.left) (ReadsSup.congr hb hc.right) ho
  | list hs hi ho => exact ReadsSup.list hs (ReadsItems.congr hi hc) ho
  | rowsInst hS => exact ReadsSup.rowsInst hS
  | rowsRow => exact ReadsSup.rowsRow

theorem ReadsItems.congr {c : Ctx} {M M' : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {xs : List ReqVal} {rs : List Place} {os : List Outcome}
    (h : ReadsItems c M Φ i l Tm e xs rs os) (hc : M.EqOn M' rs) :
    ReadsItems c M' Φ i l Tm e xs rs os := by
  cases h with
  | nil => exact ReadsItems.nil
  | cons hx hr =>
    exact ReadsItems.cons (ReadsSup.congr hx hc.left) (ReadsItems.congr hr hc.right)

end

theorem Step.congr {c : Ctx} {M M' : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) (hc : M.EqOn M' rs) : Step c M' π rs o := by
  cases h with
  | boolean => exact Step.boolean
  | number => exact Step.number
  | text => exact Step.text
  | self => exact Step.self
  | apply => exact Step.apply
  | list => exact Step.list
  | member hD hm hh => exact Step.member hD hm (hc.get (by simp) hh)
  | binder ht hf => exact Step.binder ht (hf.congr hc)
  | project he hD hm hh =>
    exact Step.project (hc.get (by simp) he) hD hm (hc.get (by simp) hh)
  | projectNone he hn => exact Step.projectNone (hc.get (by simp) he) hn
  | givenBound hb hf => exact Step.givenBound hb (hf.congr hc)
  | givenSupplied hb hD hm hr hs => exact Step.givenSupplied hb hD hm hr (ReadsSup.congr hs hc)
  | givenFallback hb hr hh => exact Step.givenFallback hb hr (hc.get (by simp) hh)
  | givenPresent hb hr => exact Step.givenPresent hb hr
  | unit hg hs ho => exact Step.unit (hg.congr hc.left) (hs.congr hc.right) ho
  | sizeOf hΦ hD he hh ho => exact Step.sizeOf hΦ hD he (hc.get (by simp) hh) ho
  | prim hg ho => exact Step.prim (hg.congr hc) ho
  | range hg ho => exact Step.range (hg.congr hc) ho
  | lower hg ho => exact Step.lower (hg.congr hc) ho
  | upper hg ho => exact Step.upper (hg.congr hc) ho
  | within hg ho => exact Step.within (hg.congr hc) ho
  | and hg ho => exact Step.and (hg.congr hc) ho
  | or hg ho => exact Step.or (hg.congr hc) ho
  | choose hc' => exact Step.choose (hc'.congr hc)
  | violate hg ho => exact Step.violate (hg.congr hc) ho
  | append hg ho => exact Step.append (hg.congr hc) ho
  | map hl hv => exact Step.map (hc.get (by simp) hl) hv
  | mapNone hl hn => exact Step.mapNone (hc.get (by simp) hl) hn
  | filter hl hv hg ho => exact Step.filter (hc.get (by simp) hl) hv (hg.congr hc.tail) ho
  | filterNone hl hn => exact Step.filterNone (hc.get (by simp) hl) hn
  | sort hl hv hg ho => exact Step.sort (hc.get (by simp) hl) hv (hg.congr hc.tail) ho
  | sortNone hl hn => exact Step.sortNone (hc.get (by simp) hl) hn
  | find hl hv hf => exact Step.find (hc.get (by simp) hl) hv (hf.congr hc.tail)
  | findNone hl hn => exact Step.findNone (hc.get (by simp) hl) hn
  | any hl hv hg ho => exact Step.any (hc.get (by simp) hl) hv (hg.congr hc.tail) ho
  | anyNone hl hn => exact Step.anyNone (hc.get (by simp) hl) hn
  | all hl hv hg ho => exact Step.all (hc.get (by simp) hl) hv (hg.congr hc.tail) ho
  | allNone hl hn => exact Step.allNone (hc.get (by simp) hl) hn
  | sum hl hv hg ho => exact Step.sum (hc.get (by simp) hl) hv (hg.congr hc.tail) ho
  | sumNone hl hn => exact Step.sumNone (hc.get (by simp) hl) hn
  | product hl hv hg ho => exact Step.product (hc.get (by simp) hl) hv (hg.congr hc.tail) ho
  | productNone hl hn => exact Step.productNone (hc.get (by simp) hl) hn
  | top hg ho => exact Step.top (hg.congr hc) ho
  | first hl hv hf => exact Step.first (hc.get (by simp) hl) hv (hf.congr hc.tail)
  | firstEmpty hl hv => exact Step.firstEmpty (hc.get (by simp) hl) hv
  | firstNone hl hn => exact Step.firstNone (hc.get (by simp) hl) hn
  | last hl hv ht hf => exact Step.last (hc.get (by simp) hl) hv ht (hf.congr hc.tail)
  | lastEmpty hl hv => exact Step.lastEmpty (hc.get (by simp) hl) hv
  | lastNone hl hn => exact Step.lastNone (hc.get (by simp) hl) hn
  | unique hl hv hk ho => exact Step.unique (hc.get (by simp) hl) hv (hk.congr hc.tail) ho
  | uniqueNone hl hn => exact Step.uniqueNone (hc.get (by simp) hl) hn
  | index hl hv hk ho => exact Step.index (hc.get (by simp) hl) hv (hk.congr hc.tail) ho
  | indexNone hl hn => exact Step.indexNone (hc.get (by simp) hl) hn
  | lookup hg ho => exact Step.lookup (hg.congr hc) ho

/-- Theorem 5: the reads of a place and its outcome are determined by the outcomes of the places
it reads. -/
theorem explains (c : Ctx) : Explains c := by
  intro M M' π rs o rs' o' h h' hc
  exact Step.det (fun _ _ _ a b => by rw [a] at b; cases b; rfl) (h.congr hc) h'

end Lemma.Ir
