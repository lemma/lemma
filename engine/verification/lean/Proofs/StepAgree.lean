module
public import Specification.Ir.Query
public import Proofs.Stability

/-! A step is determined by the outcomes it reads and the request keys it consults: the key of a
`given` that no argument binds, and the keys of the lists whose rows a value supplied for it names
(`ReqVal.RowKey`). The rest of a rule reads only the program, its annotations and the precision. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The request `r` agrees with that of `c` at the key of every list that the path `q` passes
through a row of. -/
def RowKeysAgree (c : Ctx) (r : Key → Option ReqVal) (q : Key) : Prop :=
  ∀ q' l j rest, q = q' ++ [.label l, .position j] ++ rest →
    r (q' ++ [.label l]) = c.req (q' ++ [.label l])

theorem RowKeysAgree.prefix {c : Ctx} {r : Key → Option ReqVal} {q q' rest : Key} {l j : Nat}
    (h : RowKeysAgree c r q) (hq : q = q' ++ [.label l, .position j] ++ rest) :
    RowKeysAgree c r q' := by
  intro p l' j' rest' hp
  exact h p l' j' (rest' ++ ([.label l, .position j] ++ rest)) (by rw [hq, hp]; simp)

theorem pathMade_agree {c : Ctx} {r : Key → Option ReqVal} {q : Key} (h : RowKeysAgree c r q) :
    (c.withReq r).PathMade q ↔ c.PathMade q := by
  constructor
  · intro hm q' l j rest hq
    obtain ⟨n, hn, hj⟩ := hm q' l j rest hq
    exact ⟨n, (h q' l j rest hq).symm.trans hn, hj⟩
  · intro hm q' l j rest hq
    obtain ⟨n, hn, hj⟩ := hm q' l j rest hq
    exact ⟨n, (h q' l j rest hq).trans hn, hj⟩

theorem pathPending_agree {c : Ctx} {r : Key → Option ReqVal} {q : Key} (h : RowKeysAgree c r q) :
    (c.withReq r).PathPending q ↔ c.PathPending q := by
  constructor
  · rintro ⟨q', l, j, rest, d, D, m, hq, hm, hr, hs, hD, hmm, hg, hseal⟩
    exact ⟨q', l, j, rest, d, D, m, hq, (pathMade_agree (h.prefix hq)).mp hm,
      (h q' l j rest hq).symm.trans hr, hs, hD, hmm, hg, hseal⟩
  · rintro ⟨q', l, j, rest, d, D, m, hq, hm, hr, hs, hD, hmm, hg, hseal⟩
    exact ⟨q', l, j, rest, d, D, m, hq, (pathMade_agree (h.prefix hq)).mpr hm,
      (h q' l j rest hq).trans hr, hs, hD, hmm, hg, hseal⟩

theorem InstanceAt.ofWith {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {q : Key} {i : Instance}
    {rs : List Place} (h : InstanceAt (c.withReq r) M q i rs) : InstanceAt c M q i rs := by
  induction h with
  | root hq => exact InstanceAt.root hq
  | app _ he hm hp hq ih => exact InstanceAt.app ih he hm hp hq
  | row _ hD hmm hm ht hf hp hq ih => exact InstanceAt.row ih hD hmm hm ht hf hp hq

theorem Keys.ofWith {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {ts : List Thunk}
    {rs : List Place} {os : List Outcome} (h : Keys (c.withReq r) M ts rs os) : Keys c M ts rs os := by
  induction h with
  | nil => exact Keys.nil
  | cons hf hp hk _ ih => exact Keys.cons hf hp hk ih
  | none hf hn _ ih => exact Keys.none hf hn ih

theorem Finds.ofWith {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {op : Expr} {Φ : Frame}
    {cond : Expr} {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome}
    (h : Finds (c.withReq r) M op Φ cond k ts rs o) : Finds c M op Φ cond k ts rs o := by
  induction h with
  | nil => exact Finds.nil
  | isTrue hc hf => exact Finds.isTrue hc hf
  | isFalse hc _ ih => exact Finds.isFalse hc ih
  | other hc hn => exact Finds.other hc hn

theorem PathRead.ofAgree {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {q : Key} {o : Outcome}
    {rs : List Place} (hk : RowKeysAgree c r q) (h : PathRead (c.withReq r) M q o rs) :
    PathRead c M q o rs := by
  cases h with
  | inst hi hm => exact PathRead.inst hi.ofWith ((pathMade_agree hk).mp hm)
  | missing hi hm hD hmm hg hb hr hq h =>
    exact PathRead.missing hi.ofWith ((pathMade_agree (hk.prefix hq)).mp hm) hD hmm hg hb
      ((hk _ _ _ _ hq).symm.trans hr) hq h

theorem PathsReadW.ofAgree {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {w : Outcome}
    {ks : List Key} {os : List Outcome} {rs : List Place} (hk : ∀ q ∈ ks, RowKeysAgree c r q)
    (h : PathsReadW (c.withReq r) M w ks os rs) : PathsReadW c M w ks os rs := by
  induction h with
  | nil => exact PathsReadW.nil
  | @read q _ _ _ _ _ hok hp _ ih =>
    have hq := hk q (List.mem_cons_self ..)
    refine PathsReadW.read ?_ (hp.ofAgree hq) (ih fun q' h' => hk q' (List.mem_cons_of_mem _ h'))
    rcases hok with h1 | h1
    · exact Or.inl ((pathMade_agree hq).mp h1)
    · exact Or.inr ((pathPending_agree hq).mp h1)
  | @wrong q _ _ _ hw _ ih =>
    have hq := hk q (List.mem_cons_self ..)
    refine PathsReadW.wrong ?_ (ih fun q' h' => hk q' (List.mem_cons_of_mem _ h'))
    rintro (h1 | h1)
    · exact hw (Or.inl ((pathMade_agree hq).mpr h1))
    · exact hw (Or.inr ((pathPending_agree hq).mpr h1))

mutual

theorem ReadsSup.ofAgree {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {Φ : Frame}
    {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal} {rs : List Place} {o : Outcome}
    (hk : Shape c i.definition l T rv → ∀ k, ReqVal.RowKey rv k → r k = c.req k)
    (h : ReadsSup (c.withReq r) M Φ i l Tm T rv rs o) : ReadsSup c M Φ i l Tm T rv rs o := by
  cases h with
  | wrong hn => exact ReadsSup.wrong (fun hs => hn hs.toWith)
  | bool => exact ReadsSup.bool
  | num hf => exact ReadsSup.num hf
  | text hs => exact ReadsSup.text hs.ofWith
  | amount hs hj hg ho =>
    refine ReadsSup.amount hs.ofWith (PathsReadW.ofAgree ?_ hj) hg ho
    intro q hq q' l' j rest hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
    exact hk hs.ofWith _ (ReqVal.RowKey.amount hf hd)
  | ratio hs ho => exact ReadsSup.ratio hs.ofWith ho
  | range hs ha hb ho =>
    exact ReadsSup.range hs.ofWith
      (ReadsSup.ofAgree (fun _ k h1 => hk hs.ofWith k (ReqVal.RowKey.rangeLo h1)) ha)
      (ReadsSup.ofAgree (fun _ k h1 => hk hs.ofWith k (ReqVal.RowKey.rangeHi h1)) hb) ho
  | list hs hi ho =>
    exact ReadsSup.list hs.ofWith
      (ReadsItems.ofAgree (fun x hx k h1 => hk hs.ofWith k (ReqVal.RowKey.item hx h1)) hi) ho
  | rowsInst hS => exact ReadsSup.rowsInst hS
  | rowsRow => exact ReadsSup.rowsRow

theorem ReadsItems.ofAgree {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {Φ : Frame}
    {i : Instance} {l : Nat} {Tm : Ty} {e : Elem} {xs : List ReqVal} {rs : List Place}
    {os : List Outcome} (hk : ∀ x ∈ xs, ∀ k, ReqVal.RowKey x k → r k = c.req k)
    (h : ReadsItems (c.withReq r) M Φ i l Tm e xs rs os) : ReadsItems c M Φ i l Tm e xs rs os := by
  cases h with
  | nil => exact ReadsItems.nil
  | cons hx hr =>
    exact ReadsItems.cons (ReadsSup.ofAgree (fun _ => hk _ (List.mem_cons_self ..)) hx)
      (ReadsItems.ofAgree (fun x hx' => hk x (List.mem_cons_of_mem _ hx')) hr)

end

/-- A step in the context of another request is a step in `c`, with the same reads and outcome, when
the keys that the rule consults agree. -/
theorem Step.ofAgree {c : Ctx} {r : Key → Option ReqVal} {M : Memo} {π : Place} {rs : List Place}
    {o : Outcome}
    (hk : ∀ Φ l fb, π = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      r (Φ.instance.path ++ [.label l]) = c.req (Φ.instance.path ++ [.label l]) ∧
      ∀ rv k D m, c.req (Φ.instance.path ++ [.label l]) = some rv →
        c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
        Shape c Φ.instance.definition l m.ty rv → ReqVal.RowKey rv k → r k = c.req k)
    (h : Step (c.withReq r) M π rs o) : Step c M π rs o := by
  cases h with
  | boolean => exact Step.boolean
  | number => exact Step.number
  | text => exact Step.text
  | self => exact Step.self
  | name hD hm h => exact Step.name hD hm h
  | binder ht h => exact Step.binder ht h
  | project he hD hm h => exact Step.project he hD hm h
  | projectNone he hn => exact Step.projectNone he hn
  | apply => exact Step.apply
  | givenBound hb h => exact Step.givenBound hb h
  | givenSupplied hb hD hm hr h =>
    obtain ⟨h1, h2⟩ := hk _ _ _ rfl hb
    have hc := h1.symm.trans hr
    exact Step.givenSupplied hb hD hm hc
      (ReadsSup.ofAgree (fun hs k hrk => h2 _ k _ _ hc hD hm hs hrk) h)
  | givenFallback hb hr h =>
    exact Step.givenFallback hb ((hk _ _ _ rfl hb).1.symm.trans hr) h
  | givenPresent hb hr =>
    exact Step.givenPresent hb ((hk _ _ _ rfl hb).1.symm.trans hr)
  | unit h hs ho => exact Step.unit h hs ho
  | sizeOf hΦ hD he h ho => exact Step.sizeOf hΦ hD he h ho
  | prim h ho => exact Step.prim h ho
  | range h ho => exact Step.range h ho
  | isVeto h => exact Step.isVeto h
  | lower h ho => exact Step.lower h ho
  | upper h ho => exact Step.upper h ho
  | member h ho => exact Step.member h ho
  | and h ho => exact Step.and h ho
  | or h ho => exact Step.or h ho
  | choose h => exact Step.choose h
  | violate h ho => exact Step.violate h ho
  | list => exact Step.list
  | append h ho => exact Step.append h ho
  | map hl hv => exact Step.map hl hv
  | mapNone hl hn => exact Step.mapNone hl hn
  | filter hl hv h ho => exact Step.filter hl hv h ho
  | filterNone hl hn => exact Step.filterNone hl hn
  | sort hl hv h ho => exact Step.sort hl hv h ho
  | sortNone hl hn => exact Step.sortNone hl hn
  | find hl hv h => exact Step.find hl hv h.ofWith
  | findNone hl hn => exact Step.findNone hl hn
  | any hl hv h ho => exact Step.any hl hv h ho
  | anyNone hl hn => exact Step.anyNone hl hn
  | all hl hv h ho => exact Step.all hl hv h ho
  | allNone hl hn => exact Step.allNone hl hn
  | sum hl hv h ho => exact Step.sum hl hv h (by rwa [funext (sumOut_withReq c r _ _)] at ho)
  | sumNone hl hn => exact Step.sumNone hl hn
  | product hl hv h ho => exact Step.product hl hv h (by rwa [funext (productOut_withReq c r _)] at ho)
  | productNone hl hn => exact Step.productNone hl hn
  | top h ho => exact Step.top h ho
  | first hl hv h => exact Step.first hl hv h
  | firstEmpty hl hv => exact Step.firstEmpty hl hv
  | firstNone hl hn => exact Step.firstNone hl hn
  | last hl hv ht h => exact Step.last hl hv ht h
  | lastEmpty hl hv => exact Step.lastEmpty hl hv
  | lastNone hl hn => exact Step.lastNone hl hn
  | unique hl hv h ho => exact Step.unique hl hv h.ofWith ho
  | uniqueNone hl hn => exact Step.uniqueNone hl hn
  | index hl hv h ho => exact Step.index hl hv h.ofWith ho
  | indexNone hl hn => exact Step.indexNone hl hn
  | lookup h ho => exact Step.lookup h ho

/-- A step is determined by the outcomes it reads and the request keys it consults: two contexts of
the same program, precision and annotations, whose requests agree at the key of a `given` that no
argument binds and at the keys of the lists whose rows a value supplied for it names, give a place
the same reads and the same outcome from memos that agree. -/
theorem Step.agree {c τ : Ctx} (hp : τ.prog = c.prog) (hδ : τ.δ = c.δ) (ha : τ.ann = c.ann)
    {M M' : Memo} (hA : M.Agree M') {π : Place} {rs rs' : List Place} {o o' : Outcome}
    (h : Step c M π rs o) (h' : Step τ M' π rs' o')
    (hk : ∀ Φ l fb, π = ⟨Φ, .given l fb⟩ → Φ.instance.argument l = none →
      τ.req (Φ.instance.path ++ [.label l]) = c.req (Φ.instance.path ++ [.label l]) ∧
      ∀ rv k D m, c.req (Φ.instance.path ++ [.label l]) = some rv →
        c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
        Shape c Φ.instance.definition l m.ty rv → ReqVal.RowKey rv k → τ.req k = c.req k) :
    rs = rs' ∧ o = o' := by
  have e := Ctx.eq_withReq hp hδ ha
  rw [e] at h'
  exact Step.det hA h (Step.ofAgree hk h')

end Lemma.Ir
