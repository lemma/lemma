import LemmaCore.Analysis

/-!
# Evaluation (`CORE.md` 7), mirroring `core/src/eval.rs`

`step σ ev` evaluates one term in a frame, using `ev` for every term it demands;
`eval σ n` iterates it `n` times. Out of fuel is the definitive veto `outOfFuel`:
theorem 2 (termination) is that an accepted program needs only finitely much.

The Rust evaluator memoizes per frame and term and evaluates by need. Analyses are
functions of the frame and the term, so memoization changes nothing; and where Rust
does not demand a term (a branch behind a settled condition), the analysis here
computes it and discards it.
-/

namespace LemmaCore

variable {S K : Type}

def lookup {α : Type} (l : List (Nat × α)) (k : Nat) : Option α := (l.find? (·.1 == k)).map (·.2)

/-- `{ a with dflt := a.dflt ++ ds }`. -/
def addDflt (a : Analysis S) (ds : List Key) : Analysis S := { a with dflt := a.dflt ++ ds }

def primOutcome : PrimOut S → Outcome S
  | .ok v => .val v
  | .computation => .veto .computation
  | .bug => .veto .bug

def predBounds : Pred S → List (Term S)
  | .minimum t => [t]
  | .maximum t => [t]
  | .options ts => ts

inductive Check where
  | pass
  | fail
  | bug

def fieldTerm (d : Def S K) (field : String) (di : Nat) : Option (Term S) :=
  match (d.params.zipIdx.find? (·.1.name == field)) with
  | some (_, i) => some (.param di i)
  | none =>
    match (d.results.zipIdx.find? (·.1.name == field)) with
    | some (_, i) => some (.result di i)
    | none => none

section
variable (P : Program S K) (pr : Prim S K) (C : Ctx S)

/-- The frame an instance's parameters and results are evaluated in. Its implicit
bindings are the caller's, with the definition's providers evaluated in the caller's. -/
def instFrame (i : Inst S) (d : Def S K) : Frame S :=
  let providerFrame := Frame.mk i i.outer [] i.path
  .mk i (d.providers.map (fun (g, t) => (g, Lazy.eval providerFrame t)) ++ i.outer) [] i.path

def rootLazy : RootBinding S → Lazy S
  | .now => .ready (.val (.scalar (pr.place C.now C.zone)))
  | .effective => .ready (.val (.scalar (pr.place C.effective C.zone)))
  | .global t => .global t

def rootEnv : List (Nat × Lazy S) := P.implicits.zipIdx.map (fun (b, i) => (i, rootLazy pr C b.1))

def rootInst : Inst S := .mk C.root [] [] (rootEnv P pr C)

/-- The root's provider frame: globals are evaluated here. -/
def rootProvider : Frame S := .mk (rootInst P pr C) (rootEnv P pr C) [] []

def force (ev : Frame S → Term S → Analysis S) : Lazy S → Analysis S
  | .ready o => mk o [] [] []
  | .eval fr t => ev fr t
  | .global t => ev (rootProvider P pr C) t

def elementFrames (fr : Frame S) (name : String) (b : Nat) (es : List (Lazy S)) : List (Frame S) :=
  es.zipIdx.map (fun (e, i) =>
    Frame.mk fr.inst fr.env (fr.binders ++ [(b, e)]) (fr.path ++ [name, toString (i + 1)]))

def holds (v : Value S) : Pred S → List (Value S) → Check
  | .minimum _, [b] =>
    match pr.compare v b with
    | some .lt => .fail
    | some _ => .pass
    | none => .fail
  | .maximum _, [b] =>
    match pr.compare v b with
    | some .gt => .fail
    | some _ => .pass
    | none => .fail
  | .options _, bs =>
    match bs.mapM (pr.equal v) with
    | some eqs => if eqs.any id then .pass else .fail
    | none => .fail
  | _, _ => .bug

def checkPreds (v : Value S) : List (Pred S) → List (Value S) → Check
  | [], [] => .pass
  | [], _ :: _ => .bug
  | p :: ps, vs =>
    let w := (predBounds p).length
    match holds pr v p (vs.take w) with
    | .pass => checkPreds v ps (vs.drop w)
    | .fail => .fail
    | .bug => .bug

def refineOutcome (key : Option Key) (preds : List (Pred S)) : List (Value S) → Outcome S
  | v :: bs =>
    match checkPreds pr v preds bs, key with
    | .pass, _ => .val v
    | .fail, some k => .veto (.invalidData k)
    | .fail, none => .veto .computation
    | .bug, _ => .veto .bug
  | [] => .veto .bug

/-- `refine` of `core/src/eval.rs`: a value checked against its parameter's predicates. -/
def refineA (v : Analysis S) (bounds : List (Analysis S)) (key : Option Key)
    (preds : List (Pred S)) : Analysis S :=
  if preds.isEmpty then addDflt v (allDflt bounds)
  else
    match v.outcome with
    | .val _ => strict (v :: bounds) (refineOutcome pr key preds)
    | .veto _ => addDflt v (allDflt bounds)

/-- A request value for a key whose parameter's type it does not fit. -/
def badRequestA (key : Key) : Analysis S := mk (.veto (.badRequest key)) [] [] []

/-- Whether a request value fits a parameter's type: a boolean for `bool`, a scalar of
the kind for `scalar`, nothing else. -/
def fitsTy : Value S → Ty K → Bool
  | .bool _, .bool => true
  | .scalar s, .scalar k => pr.fits s k
  | _, _ => false

/-- A request value as evaluation reads it: a date or time without a zone is placed in
the request's zone. -/
def placeValue : Value S → Value S
  | .scalar s => .scalar (pr.place s C.zone)
  | v => v

/-- The rows of an instance-list parameter, from the request's row count. A request
value that is not a row count is a bad request (`CORE.md` 7.2: the Rust request layer
rejects it before evaluation). -/
def rowsA (σ : Request S) (ev : Frame S → Term S → Analysis S) (fr : Frame S)
    (pd : ParamDecl S K) (rd : Nat) : Analysis S :=
  let key := fr.inst.path ++ [pd.name]
  match σ key with
  | some (.rows n) =>
    settled (.list ((List.range n).map (fun r =>
      Lazy.ready (.val (.inst (.mk rd (key ++ [toString (r + 1)]) [] fr.env))))))
  | some (.value _) => badRequestA key
  | some (.measure _ _) => badRequestA key
  | some (.mrange _ _ _ _) => badRequestA key
  | none =>
    match pd.default with
    | some t => addDflt (ev fr t) [key]
    | none => mk (.val (.list [])) [] [] [key]

/-! ## Measures (`CORE.md` 3.3, 7.11) -/

/-- Whether a family's units all have literal scales. -/
def Family.static (fam : Family S) : Bool :=
  fam.units.all (fun sc => match sc with
    | .lit _ => true
    | .term _ => false)

/-- The base magnitude a primitive on measures reads. -/
def base : Value S → Value S
  | .meas q _ _ _ => .scalar q
  | v => v

/-- The scale of unit `u` of family `F`, sized by owner `w`: a literal, or the unit's
scale term evaluated in the owner's frame. -/
def scaleA (ev : Frame S → Term S → Analysis S) (F u : Nat) (w : Option (Inst S)) : Analysis S :=
  match P.families[F]? with
  | some fam =>
    match fam.units[u]? with
    | some (.lit s) => settled (.scalar s)
    | some (.term t) =>
      match w with
      | some i =>
        if i.def_ = fam.owner then
          match P.defs[fam.owner]? with
          | some dd => ev (instFrame i dd) t
          | none => bugA
        else bugA
      | none => bugA
    | none => bugA
  | none => bugA

/-- Sizing magnitude `n` with a scale: a positive scale `s` gives base magnitude `n * s`. -/
def sizeOutcome (n : S) (F u : Nat) (w : Option (Inst S)) : List (Value S) → Outcome S
  | [.scalar s] =>
    if pr.pos s then
      match pr.mulS n s with
      | some q => .val (.meas q F u w)
      | none => .veto .computation
    else .veto .computation
  | _ => .veto .bug

/-- The literal `n u` of family `F` sized by owner `w`. -/
def sizedA (ev : Frame S → Term S → Analysis S) (n : S) (F u : Nat) (w : Option (Inst S)) :
    Analysis S :=
  strict [scaleA P ev F u w] (sizeOutcome pr n F u w)

/-- The owner of a literal or of a fresh result, then `k` of it. -/
def ownerA (ev : Frame S → Term S → Analysis S) (fr : Frame S) (own : OwnKind)
    (owner : Option (Term S)) (k : Option (Inst S) → Analysis S) : Analysis S :=
  match own with
  | .static => k none
  | .self => k (some fr.inst)
  | .term =>
    match owner with
    | some t =>
      let oa := ev fr t
      dependent oa (restOf oa (fun v =>
        match v with
        | .inst i => k (some i)
        | _ => bugA))
    | none => bugA
  | .callee => bugA

/-- A conversion to unit `u`: the scale of `u` in the value's owner, positive. -/
def convOutcome (q : S) (F u : Nat) (w : Option (Inst S)) (toNum : Bool) :
    List (Value S) → Outcome S
  | [.scalar s] =>
    if pr.pos s then
      if toNum then
        match pr.divS q s with
        | some x => .val (.scalar x)
        | none => .veto .computation
      else .val (.meas q F u w)
    else .veto .computation
  | _ => .veto .bug

def convA (ev : Frame S → Term S → Analysis S) (v : Value S) (F u : Nat) (toNum : Bool) :
    Analysis S :=
  match v with
  | .meas q F' _ w =>
    if F' = F then strict [scaleA P ev F u w] (convOutcome pr q F u w toNum) else bugA
  | _ => bugA

/-- The family of the first measure among values. -/
def measFam : List (Value S) → Option Nat
  | [] => none
  | .meas _ F _ _ :: _ => some F
  | _ :: vs => measFam vs

/-- A primitive's base magnitude as a measure of family `F` in unit `u` owned by `w`. -/
def wrapM (F u : Nat) (w : Option (Inst S)) : PrimOut S → Outcome S
  | .ok (.scalar q) => .val (.meas q F u w)
  | .ok _ => .veto .bug
  | .computation => .veto .computation
  | .bug => .veto .bug

/-- What a measure operation returns, from its operand values and the owner of a fresh
result. A range of two measures orders them by base magnitude, as `RangeOf` of
`core/src/eval.rs` does; membership is half open, at or above the lower end and below the upper end
(`In`). Incomparable magnitudes are a computation veto. -/
def mopOutcome (o : Op) (res : MRes) (w : Option (Inst S)) (vs : List (Value S)) : Outcome S :=
  let r := pr.apply o (vs.map base)
  match res with
  | .plain => primOutcome r
  | .keep k =>
    match vs[k]? with
    | some (.meas _ F u wk) => wrapM F u wk r
    | _ => .veto .bug
  | .loose u =>
    match measFam vs with
    | some F => wrapM F u none r
    | none => .veto .bug
  | .fresh F u _ => wrapM F u w r
  | .range =>
    match vs with
    | [.meas qa Fa ua wa, .meas qb Fb ub wb] =>
      match pr.compare (.scalar qa) (.scalar qb) with
      | some .gt => .val (.mrange (.meas qb Fb ub wb) (.meas qa Fa ua wa))
      | some _ => .val (.mrange (.meas qa Fa ua wa) (.meas qb Fb ub wb))
      | none => .veto .computation
    | _ => .veto .bug
  | .bound up =>
    match vs with
    | [.mrange lo hi] => .val (if up then hi else lo)
    | _ => .veto .bug
  | .member =>
    match vs with
    | [x, .mrange lo hi] =>
      match pr.compare (base lo) (base x), pr.compare (base x) (base hi) with
      | some o₁, some o₂ => .val (.bool (o₁ != .gt && o₂ == .lt))
      | _, _ => .veto .computation
    | _ => .veto .bug

/-- A range of two measures, strict over both ends (`CORE.md` 7.4). -/
def rangeA (lo hi : Analysis S) : Analysis S := strict [lo, hi] (mopOutcome pr .rangeOf .range none)

def baseOf : Value S → Option S
  | .meas q _ _ _ => some q
  | _ => none

/-- The sum of the base magnitudes. -/
def mtotal (acc : S) : List (Value S) → Option S
  | [] => some acc
  | v :: vs =>
    match baseOf v with
    | some q =>
      match pr.addS acc q with
      | some a => mtotal a vs
      | none => none
    | none => none

/-- The element with the least (`min`) or greatest base magnitude, the first on ties. -/
def mpick (k : FoldKind) (acc : Value S) : List (Value S) → Option (Value S)
  | [] => some acc
  | x :: xs =>
    match pr.compare (base x) (base acc) with
    | some o =>
      if (k = .min ∧ o = .lt) ∨ (k = .max ∧ o = .gt) then mpick k x xs else mpick k acc xs
    | none => none

/-- A fold over measure values: the sum or average of their base magnitudes with the
family and unit of the first, or the element `min` or `max` picks with its family and
unit. `res` gives the owner: the first element's (`keep`, one origin; a pick keeps its
own), or none in literal unit `u` (`loose`, origin `several`). -/
def mfoldOutcome (k : FoldKind) (res : MRes) : List (Value S) → Outcome S
  | [] => .veto .bug
  | v :: vs =>
    match k with
    | .min | .max =>
      match mpick pr k v vs, res with
      | some (.meas q F u w), .keep _ => .val (.meas q F u w)
      | some (.meas q F _ _), .loose u' => .val (.meas q F u' none)
      | some _, _ => .veto .bug
      | none, _ => .veto .computation
    | .sum | .avg =>
      match v with
      | .meas q F u w =>
        let total := mtotal pr q vs
        let q' := match k with
          | .avg => total.bind (fun t => pr.divS t (pr.ofNat (vs.length + 1)))
          | _ => total
        match q', res with
        | some x, .keep _ => .val (.meas x F u w)
        | some x, .loose u' => .val (.meas x F u' none)
        | some _, _ => .veto .bug
        | none, _ => .veto .computation
      | _ => .veto .bug
    | _ => .veto .bug

/-- An argument as its parameter reads it: a literal sized by the instance it binds, or a
range of two such literals, is evaluated with that instance's scales (`CORE.md` 6.3). -/
def argA (ev : Frame S → Term S → Analysis S) (fr : Frame S) : Lazy S → Analysis S
  | .eval _ (.measLit n F u .callee _) => sizedA P pr ev n F u (some fr.inst)
  | .eval _ (.mop .rangeOf [.measLit n₁ F₁ u₁ .callee _, .measLit n₂ F₂ u₂ .callee _] .range none) =>
    rangeA pr (sizedA P pr ev n₁ F₁ u₁ (some fr.inst)) (sizedA P pr ev n₂ F₂ u₂ (some fr.inst))
  | e => force P pr C ev e

/-- The owner of a request value of a measure or range parameter: the instance of its
origin, its own instance, or none for a static family; then `k` of it. -/
def reqOwnerA (ev : Frame S → Term S → Analysis S) (fr : Frame S) (pd : ParamDecl S K)
    (fam : Family S) (k : Option (Inst S) → Analysis S) : Analysis S :=
  match pd.origin with
  | some t =>
    let oa := ev fr t
    dependent oa (restOf oa (fun v =>
      match v with
      | .inst i => k (some i)
      | _ => bugA))
  | none => k (if fam.static then none else some fr.inst)

/-- A request measure `n u` for a parameter: a unit of its family and a number, sized by
the parameter's origin, the parameter's own instance, or no owner for a static family;
anything else is a bad request. -/
def reqMeasA (ev : Frame S → Term S → Analysis S) (fr : Frame S) (pd : ParamDecl S K)
    (n : S) (u : Nat) (key : Key) : Analysis S :=
  match pd.ty with
  | .measure F _ =>
    match P.families[F]? with
    | some fam =>
      if u < fam.units.length ∧ pr.number n = true then
        reqOwnerA ev fr pd fam (fun w => sizedA P pr ev n F u w)
      else badRequestA key
    | none => bugA
  | _ => badRequestA key

/-- A request range `nlo ulo...nhi uhi` for a range parameter: both ends units of its
family and numbers, sized as `reqMeasA` sizes a measure, then ordered as a range term
orders them; anything else is a bad request. -/
def reqMRangeA (ev : Frame S → Term S → Analysis S) (fr : Frame S) (pd : ParamDecl S K)
    (nlo : S) (ulo : Nat) (nhi : S) (uhi : Nat) (key : Key) : Analysis S :=
  match pd.ty with
  | .mrange F _ =>
    match P.families[F]? with
    | some fam =>
      if ulo < fam.units.length ∧ uhi < fam.units.length ∧ pr.number nlo = true ∧
          pr.number nhi = true then
        reqOwnerA ev fr pd fam (fun w => rangeA pr (sizedA P pr ev nlo F ulo w) (sizedA P pr ev nhi F uhi w))
      else badRequestA key
    | none => bugA
  | _ => badRequestA key

/-- A parameter, read in its instance's frame `fr` (`param` of `core/src/eval.rs`).
A request value is checked against the parameter's type when read: one that does not
fit (`fitsTy`, `reqMeasA`, `reqMRangeA`), or a row count, is the definitive veto
`badRequest`. The Rust request
layer rejects such requests before evaluation (`CORE.md` 7.2); the model reads them as
this veto so that type soundness covers every request. -/
def paramA (σ : Request S) (ev : Frame S → Term S → Analysis S) (fr : Frame S)
    (pd : ParamDecl S K) (i : Nat) : Analysis S :=
  let key := fr.inst.path ++ [pd.name]
  let bounds := ((pd.preds.map predBounds).flatten).map (ev fr)
  match pd.kind with
  | .rows rd => rowsA σ ev fr pd rd
  | kind =>
    match lookup fr.inst.args i with
    | some arg => refineA pr (argA P pr C ev fr arg) bounds none pd.preds
    | none =>
      match σ key with
      | some (.value v) =>
        if fitsTy pr v pd.ty then refineA pr (settled (placeValue pr C v)) bounds (some key) pd.preds
        else badRequestA key
      | some (.rows _) => badRequestA key
      | some (.measure n u) => refineA pr (reqMeasA P pr ev fr pd n u key) bounds (some key) pd.preds
      | some (.mrange nlo ulo nhi uhi) =>
        refineA pr (reqMRangeA P pr ev fr pd nlo ulo nhi uhi key) bounds (some key) pd.preds
      | none =>
        match pd.default, kind with
        | some t, _ => addDflt (refineA pr (ev fr t) bounds none pd.preds) [key]
        | none, .list => mk (.val (.list [])) [] [] [key]
        | none, _ => mk (.veto (.missing [key])) [key] [key] []

def bindP : PrimOut S → (Value S → PrimOut S) → PrimOut S
  | .ok v, f => f v
  | .computation, _ => .computation
  | .bug, _ => .bug

def accStep : FoldKind → Value S → Value S → PrimOut S
  | .sum, acc, x => pr.apply .add [acc, x]
  | .avg, acc, x => pr.apply .add [acc, x]
  | .product, acc, x => pr.apply .mul [acc, x]
  | .min, acc, x =>
    match pr.compare x acc with
    | some .lt => .ok x
    | some _ => .ok acc
    | none => .computation
  | .max, acc, x =>
    match pr.compare x acc with
    | some .gt => .ok x
    | some _ => .ok acc
    | none => .computation
  | _, _, _ => .bug

/-- The value of a fold over the element values (`fold` of `core/src/eval.rs`). -/
def accumulate (k : FoldKind) (zero : Option S) : List (Value S) → Outcome S
  | [] =>
    match k, zero with
    | .sum, some z => .val (.scalar z)
    | .sum, none => .veto .bug
    | _, _ => .veto .computation
  | v :: vs =>
    let total := vs.foldl (fun acc x => bindP acc (accStep pr k · x)) (.ok v)
    match k with
    | .avg => primOutcome (bindP total (fun t => pr.apply .div [t, .scalar (pr.ofNat (vs.length + 1))]))
    | _ => primOutcome total

def filterOutcome (es : List (Lazy S)) (keep : List (Value S)) : Outcome S :=
  .val (.list ((es.zip keep).filterMap (fun (e, k) =>
    match k with
    | .bool true => some e
    | _ => none)))

def sortOutcome (descending : Bool) (es : List (Lazy S)) (keys : List (Value S)) : Outcome S :=
  let pairs := es.zip keys
  if pairs.all (fun a => pairs.all (fun b => (pr.compare a.2 b.2).isSome)) then
    .val (.list ((pairs.mergeSort (fun a b =>
      match pr.compare a.2 b.2 with
      | some o => if descending then o != .lt else o != .gt
      | none => true)).map (·.1)))
  else .veto .computation

def topOutcome : List (Value S) → Outcome S
  | [.list es, .scalar c] =>
    match pr.toNat c with
    | some n => .val (.list (es.take n))
    | none => .veto .computation
  | _ => .veto .bug

def appendOutcome : List (Value S) → Outcome S
  | [.list a, .list b] => .val (.list (a ++ b))
  | _ => .veto .bug

/-- The candidate in force at `instant`: the last whose start is at or before it
(`selected` of `core/src/eval.rs`). -/
def selectA (ev : Frame S → Term S → Analysis S) (fr : Frame S) (instant : S) :
    List (Option S × Term S) → Option (Term S) → Analysis S
  | [], some t => ev fr t
  | [], none => noMatch
  | (none, t) :: rest, _ => selectA ev fr instant rest (some t)
  | (some s, t) :: rest, chosen =>
    match pr.compare (.scalar (pr.place s C.zone)) (.scalar instant) with
    | some .gt => selectA ev fr instant rest chosen
    | some _ => selectA ev fr instant rest (some t)
    | none => mk (.veto .computation) [] [] []

/-- A list operator: the list, then what `k` computes from its elements and their frames. -/
def listOp (ev : Frame S → Term S → Analysis S) (fr : Frame S) (l : Term S) (b : Nat)
    (k : List (Lazy S) → List (Frame S) → Analysis S) : Analysis S :=
  let la := ev fr l
  dependent la (restOf la (fun v =>
    match v with
    | .list es =>
      match P.binders[b]? with
      | some name => k es (elementFrames fr name b es)
      | none => bugA
    | _ => bugA))

/-- Looks up parameter or result `i` of definition `d`, read in frame `fr`. -/
def member (fr : Frame S) (d : Nat) (k : Def S K → Frame S → Analysis S) : Analysis S :=
  if d = fr.inst.def_ then
    match P.defs[d]? with
    | some dd => k dd (instFrame fr.inst dd)
    | none => bugA
  else bugA

def step (σ : Request S) (ev : Frame S → Term S → Analysis S) (fr : Frame S) :
    Term S → Analysis S
  | .lit (.bool b) => settled (.bool b)
  | .lit (.scalar s) => settled (.scalar (pr.place s C.zone))
  | .veto m => mk (.veto (.user m)) [] [] []
  | .param d i =>
    member P fr d (fun dd ifr =>
      match dd.params[i]? with
      | some pd => paramA P pr C σ ev ifr pd i
      | none => bugA)
  | .result d i =>
    member P fr d (fun dd ifr =>
      match dd.results[i]? with
      | some r => ev ifr r.body
      | none => bugA)
  | .rows d i =>
    member P fr d (fun dd ifr =>
      match dd.params[i]? with
      | some pd =>
        match pd.kind with
        | .rows rd => rowsA σ ev ifr pd rd
        | _ => bugA
      | none => bugA)
  | .bound b =>
    match lookup fr.binders.reverse b with
    | some e => force P pr C ev e
    | none => bugA
  | .implicit g =>
    match lookup fr.env g with
    | some e => force P pr C ev e
    | none => bugA
  | .project r field =>
    let ra := ev fr r
    dependent ra (restOf ra (fun v =>
      match v with
      | .inst i =>
        match P.defs[i.def_]? with
        | some dd =>
          match fieldTerm dd field i.def_ with
          | some ft => ev (instFrame i dd) ft
          | none => bugA
        | none => bugA
      | _ => bugA))
  | .apply d name args provides =>
    settled (.inst (.mk d (fr.path ++ [name]) (args.map (fun (i, t) => (i, Lazy.eval fr t)))
      (provides.map (fun (g, t) => (g, Lazy.eval fr t)) ++ fr.env)))
  | .select key cands =>
    let ka := ev fr key
    dependent ka (restOf ka (fun v =>
      match v with
      | .scalar instant => selectA pr C ev fr instant cands none
      | _ => bugA))
  | .op o ts => strict (ts.map (ev fr)) (fun vs => primOutcome (pr.apply o vs))
  | .and ts => junction false (ts.map (ev fr))
  | .or ts => junction true (ts.map (ev fr))
  | .choose d bs => bs.foldl (fun acc (c, b) => chooseA (ev fr c) (ev fr b) acc) (ev fr d)
  | .isVeto t => isVetoA (ev fr t)
  | .listLit ts => settled (.list (ts.map (fun t => Lazy.eval fr t)))
  | .emptyList => settled (.list [])
  | .map l b body =>
    listOp P ev fr l b (fun _ frs => settled (.list (frs.map (fun f => Lazy.eval f body))))
  | .fold k l b body zero =>
    listOp P ev fr l b (fun es frs =>
      match k with
      | .count => settled (.scalar (pr.ofNat es.length))
      | .any => junction true (frs.map (ev · body))
      | .all => junction false (frs.map (ev · body))
      | _ => strict (frs.map (ev · body)) (accumulate pr k zero))
  | .filter l b body =>
    listOp P ev fr l b (fun es frs => strict (frs.map (ev · body)) (filterOutcome es))
  | .sort l b body desc =>
    listOp P ev fr l b (fun es frs => strict (frs.map (ev · body)) (sortOutcome pr desc es))
  | .find l b body =>
    listOp P ev fr l b (fun es frs =>
      findA ((es.zip frs).map (fun p => (ev p.2 body, force P pr C ev p.1))))
  | .first l =>
    let la := ev fr l
    dependent la (restOf la (fun v =>
      match v with
      | .list (e :: _) => force P pr C ev e
      | .list [] => mk (.veto .computation) [] [] []
      | _ => bugA))
  | .last l =>
    let la := ev fr l
    dependent la (restOf la (fun v =>
      match v with
      | .list es =>
        match es.getLast? with
        | some e => force P pr C ev e
        | none => mk (.veto .computation) [] [] []
      | _ => bugA))
  | .top l c => strict [ev fr l, ev fr c] (topOutcome pr)
  | .append l r => strict [ev fr l, ev fr r] appendOutcome
  | .measLit n F u own owner => ownerA ev fr own owner (fun w => sizedA P pr ev n F u w)
  | .conv e F u toNum =>
    let ea := ev fr e
    dependent ea (restOf ea (fun v => convA P pr ev v F u toNum))
  | .mop o ts res owner =>
    match res with
    | .fresh _ _ own => ownerA ev fr own owner (fun w => strict (ts.map (ev fr)) (mopOutcome pr o res w))
    | _ => strict (ts.map (ev fr)) (mopOutcome pr o res none)
  | .mfold k l b body res zero =>
    listOp P ev fr l b (fun es frs =>
      match es, k, zero with
      | [], .sum, some z => ev fr z
      | [], .sum, none => bugA
      | [], _, _ => mk (.veto .computation) [] [] []
      | _, _, _ => strict (frs.map (ev · body)) (mfoldOutcome pr k res))

def eval (σ : Request S) : Nat → Frame S → Term S → Analysis S
  | 0 => fun _ _ => mk (.veto .outOfFuel) [] [] []
  | n + 1 => step P pr C σ (eval σ n)

/-- The results of the root definition, each evaluated in the root instance's frame;
`none` when the root names no definition. -/
def evaluate (σ : Request S) (fuel : Nat) : Option (List (String × Analysis S)) :=
  (P.defs[C.root]?).map (fun d =>
    let fr := instFrame (rootInst P pr C) d
    d.results.map (fun r => (r.name, eval P pr C σ fuel fr r.body)))

end

end LemmaCore
