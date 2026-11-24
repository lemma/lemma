import Specification.ChangePoints

/-! Theorem 8 of `CORE.md` 12: between two change points, nothing changes but the instant. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Constancy

open Lemma.Specification evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-! ## What a rule gives depends on what it reads -/

/-- Two analyses are the same at the places that are read. -/
def Agree (α β : Analyses) (reads : List (Place × Bool)) : Prop := ∀ r ∈ reads, α r.1 = β r.1

theorem Agree.head {α β : Analyses} {r : Place × Bool} {reads : List (Place × Bool)}
    (h : Agree α β (r :: reads)) : α r.1 = β r.1 := h r List.mem_cons_self

theorem Agree.tail {α β : Analyses} {r : Place × Bool} {reads : List (Place × Bool)}
    (h : Agree α β (r :: reads)) : Agree α β reads := fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem demandUntil_length (P : Reading → Prop) (l : List Reading) :
    (demandUntil P l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold demandUntil
    split <;> simp [ih]

theorem fst_mem_zip {ι κ : Type} (xs : List ι) (bs : List κ) {x : ι}
    (h : x ∈ xs.take bs.length) : ∃ b, (x, b) ∈ xs.zip bs := by
  induction xs generalizing bs with
  | nil => simp at h
  | cons y xs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, List.take_succ_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨b, by simp⟩
      · obtain ⟨c, hc⟩ := ih bs h
        exact ⟨c, by simp [hc]⟩

theorem readUntil_congr {ι : Type} (P : Reading → Prop) (xs : List ι) (f g : ι → Reading)
    (h : ∀ x ∈ xs.take (readUntil P (xs.map f)).length, f x = g x) :
    readUntil P (xs.map f) = readUntil P (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, readUntil] at h ⊢
    by_cases hp : P (f x)
    · rw [ite_eq_left hp] at h
      have hx : f x = g x := h x (by simp)
      rw [← hx, ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp] at h
      have hx : f x = g x := h x (by simp)
      rw [← hx, ite_eq_right hp, ite_eq_right hp, ih fun y hy => h y (by simp [hy])]

/-- The walk over operands: what it reads says where it stops. -/
theorem walk_congr {ι : Type} (P Q : Reading → Prop) (xs : List ι) (f g : ι → Reading)
    (h : ∀ x b, (x, b) ∈ xs.zip (demandUntil Q (readUntil P (xs.map f))) → f x = g x) :
    readUntil P (xs.map f) = readUntil P (xs.map g) :=
  readUntil_congr P xs f g fun x hx => by
    obtain ⟨b, hb⟩ := fst_mem_zip xs (demandUntil Q (readUntil P (xs.map f)))
      (by rwa [demandUntil_length])
    exact h x b hb

theorem walkReads_congr {α β : Analyses} {P Q : Reading → Prop} {ps : List Place}
    (h : Agree α β (walkReads α P Q ps)) :
    readUntil P (ps.map α) = readUntil P (ps.map β) ∧
      walkReads α P Q ps = walkReads β P Q ps := by
  have hr : readUntil P (ps.map α) = readUntil P (ps.map β) :=
    walk_congr P Q ps α β fun x b hb => h (x, b) hb
  exact ⟨hr, by unfold walkReads; rw [hr]⟩

theorem strict_congr {ops ops' : List Reading} (f : List Val → Out)
    (h : readUntil Reading.Definitive ops = readUntil Reading.Definitive ops') :
    strict ops f = strict ops' f := by
  unfold strict
  rw [h]

theorem primitive_congr {α β : Analyses} {ps : List Place} (h : Agree α β (primitiveReads α ps))
    (f : List Val → Out) :
    strict (ps.map α) f = strict (ps.map β) f ∧ primitiveReads α ps = primitiveReads β ps := by
  obtain ⟨hr, hw⟩ := walkReads_congr h
  exact ⟨strict_congr f hr, hw⟩

theorem junction_congr {α β : Analyses} {b : Bool} {ps : List Place}
    (h : Agree α β (junctionReads α b ps)) :
    junctionOf α b ps = junctionOf β b ps ∧ junctionReads α b ps = junctionReads β b ps := by
  obtain ⟨hr, hw⟩ := walkReads_congr h
  refine ⟨?_, hw⟩
  unfold junctionOf junction
  rw [hr]

theorem choose_congr {α β : Analyses} {bs : List (Place × Place)} {d : Option Place} {w : Bool}
    (h : Agree α β (chooseReads α bs d w)) :
    Specification.choose α bs d = Specification.choose β bs d ∧ chooseReads α bs d w = chooseReads β bs d w := by
  induction bs generalizing w with
  | nil =>
    cases d with
    | none => exact ⟨rfl, rfl⟩
    | some d => exact ⟨h (d, w) (by simp [chooseReads, endingReads]), rfl⟩
  | cons x bs ih =>
    obtain ⟨c, b⟩ := x
    unfold chooseReads at h
    have hc : α c = β c := h.head
    have ht := h.tail
    unfold Specification.choose chooseReads
    rw [← hc]
    by_cases hs : (α c).Settled
    · rw [ite_eq_left hs] at ht
      by_cases hy : (α c).outcome = .value (.boolean true)
      · rw [ite_eq_left hy] at ht
        refine ⟨?_, by simp only [hs, hy, ite_true]⟩
        simp only [branch, hs, hy, ite_true]
        exact ht.head
      · rw [ite_eq_right hy] at ht
        by_cases hn : ∃ v, (α c).outcome = .value v ∧ v ≠ .boolean true
        · rw [ite_eq_left hn] at ht
          obtain ⟨hch, hrd⟩ := ih ht
          refine ⟨?_, by simp only [hs, hy, hn, ite_true, ite_false, hrd]⟩
          obtain ⟨v, hv, -⟩ := hn
          simp only [branch, hs, hv, ite_true, hch]
          split
          · rename_i hb
            exact absurd (hv.trans hb) hy
          · rfl
          · rfl
        · refine ⟨?_, by simp only [hs, hy, hn, ite_true, ite_false]⟩
          cases ho : (α c).outcome with
          | value v => exact absurd ⟨v, ho, fun hv => hy (by rw [ho, hv])⟩ hn
          | veto r => simp only [branch, hs, ho, ite_true]
    · rw [ite_eq_right hs] at ht
      obtain ⟨hch, hrd⟩ := ih ht.tail
      refine ⟨by rw [hch, ht.head], ?_⟩
      simp only [hs, ite_false, hrd]

theorem headed_congr {α β : Analyses} {head : Place} {x y : Reading × List (Place × Bool)}
    (h : Agree α β (headed α head x).2) (hx : Agree α β x.2 → x = y) :
    headed α head x = headed β head y := by
  unfold headed at h ⊢
  rw [← hx h.tail, ← h.head]

theorem scaled_congr {p : Program} {α β : Analyses} {d family : Usize} {units : List Usize}
    {owner : Usize} {f : (Usize → ℚ) → Out}
    (h : Agree α β (scaled p α d family units owner f).2) :
    scaled p α d family units owner f = scaled p β d family units owner f := by
  unfold scaled at h ⊢
  obtain ⟨hs, hr⟩ := primitive_congr h fun vs =>
    f (scaleOf p family (dynamicUnits p family units) vs)
  simp only [hs, hr]

theorem quantity_local {p : Program} {frames : List Frame} {α β : Analyses} {place : Place}
    {q : Quantity} {a : Reading} {reads : List (Place × Bool)}
    (hr : QuantityRule p frames α place q a reads) (h : Agree α β reads) :
    QuantityRule p frames β place q a reads := by
  unfold QuantityRule at hr ⊢
  cases ho : q.owner with
  | none => simpa only [ho] using hr
  | some e =>
    simp only [ho] at hr ⊢
    cases hi : instanceOf (α ⟨place.frame, e⟩) with
    | none =>
      simp only [hi] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [← h.head, hi]
      exact ⟨rfl, rfl⟩
    | some w =>
      simp only [hi] at hr
      obtain ⟨d, hd, he⟩ := hr
      have hr2 : reads = _ := congrArg Prod.snd he
      rw [hr2] at h
      have hh := h.head
      rw [← hh, hi]
      exact ⟨d, hd, he.trans (headed_congr h scaled_congr)⟩

theorem magnitude_local {p : Program} {frames : List Frame} {α β : Analyses} {place : Place}
    {m : Magnitude} {a : Reading} {reads : List (Place × Bool)}
    (hr : MagnitudeRule p frames α place m a reads) (h : Agree α β reads) :
    MagnitudeRule p frames β place m a reads := by
  unfold MagnitudeRule at hr ⊢
  have hh : α ⟨place.frame, m.measure⟩ = β ⟨place.frame, m.measure⟩ := by
    dsimp only at hr
    split at hr
    · obtain ⟨d, -, he⟩ := hr
      have hr2 : reads = _ := congrArg Prod.snd he
      rw [hr2] at h
      exact h.head
    · have hr2 : reads = _ := congrArg Prod.snd hr
      rw [hr2] at h
      exact h.head
    · obtain ⟨-, rfl⟩ := hr
      exact h.head
  dsimp only at hr ⊢
  rw [← hh]
  split at hr
  · obtain ⟨d, hd, he⟩ := hr
    have hr2 : reads = _ := congrArg Prod.snd he
    rw [hr2] at h
    exact ⟨d, hd, he.trans (headed_congr h scaled_congr)⟩
  · have hr2 : reads = _ := congrArg Prod.snd hr
    rw [hr2] at h
    exact hr.trans (headed_congr h fun _ => rfl)
  · exact hr

theorem sized_local {α β : Analyses} {place : Place} {op : Operator} {es : List Usize}
    {sizing : Sizing} {a : Reading} {reads : List (Place × Bool)}
    (hr : SizedRule α place op es sizing a reads) (h : Agree α β reads) :
    SizedRule β place op es sizing a reads := by
  have rest (owner : Option Usize)
      (hg : Agree α β (primitiveReads α (es.map (⟨place.frame, ·⟩)))) :
      (strict ((es.map (⟨place.frame, ·⟩)).map α) (applySized op sizing owner),
        primitiveReads α (es.map (⟨place.frame, ·⟩))) =
      (strict ((es.map (⟨place.frame, ·⟩)).map β) (applySized op sizing owner),
        primitiveReads β (es.map (⟨place.frame, ·⟩))) := by
    obtain ⟨hs, hp⟩ := primitive_congr hg (applySized op sizing owner)
    rw [hs, hp]
  unfold SizedRule at hr ⊢
  dsimp only at hr ⊢
  split at hr
  · rename_i e
    cases hi : instanceOf (α ⟨place.frame, e⟩) with
    | none =>
      simp only [hi] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [← h.head, hi, and_self]
    | some w =>
      simp only [hi] at hr
      have hr2 : reads = _ := congrArg Prod.snd hr
      rw [hr2] at h
      simp only [← h.head, hi]
      exact hr.trans (headed_congr h (rest (some w)))
  · have hr2 : reads = _ := congrArg Prod.snd hr
    rw [hr2] at h
    exact hr.trans (rest none h)

theorem givenMeasure_local {p : Program} {frames : List Frame} {α β : Analyses} {place : Place}
    {offset : I64} {family : Usize} {owner : Option Usize} {g : Given} {a : Reading}
    {reads : List (Place × Bool)}
    (hr : GivenMeasure p frames α place offset family owner g a reads) (h : Agree α β reads) :
    GivenMeasure p frames β place offset family owner g a reads := by
  unfold GivenMeasure at hr ⊢
  cases owner with
  | none => exact hr
  | some e =>
    dsimp only at hr ⊢
    cases hi : instanceOf (α ⟨place.frame, e⟩) with
    | none =>
      simp only [hi] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [← h.head, hi, and_self]
    | some w =>
      simp only [hi] at hr
      obtain ⟨d, hd, he⟩ := hr
      have hr2 : reads = _ := congrArg Prod.snd he
      rw [hr2] at h
      simp only [← h.head, hi]
      exact ⟨d, hd, he.trans (headed_congr h scaled_congr)⟩

theorem given_local {p : Program} {request : Request} {frames : List Frame} {α β : Analyses}
    {place : Place} {x : Usize} {a : Reading} {reads : List (Place × Bool)}
    (hr : GivenRule p request frames α place x a reads) (h : Agree α β reads) :
    GivenRule p request frames β place x a reads := by
  obtain ⟨frame, definition, parameter, hf, hd, hx, hr⟩ := hr
  refine ⟨frame, definition, parameter, hf, hd, hx, ?_⟩
  cases hg : provided request frame x with
  | none => simpa only [hg] using hr
  | some g =>
    cases g with
    | Rows rows => simpa only [hg] using hr
    | Item i =>
      simp only [hg] at hr ⊢
      cases hm : measureOf parameter.declared with
      | none => simpa only [hm] using hr
      | some m =>
        simp only [hm] at hr ⊢
        exact givenMeasure_local hr h
    | List is =>
      simp only [hg] at hr ⊢
      cases hm : measureOf parameter.declared with
      | none => simpa only [hm] using hr
      | some m =>
        simp only [hm] at hr ⊢
        exact givenMeasure_local hr h

theorem raw_congr {p : Program} {request : Request} {α β : Analyses} {frame : Frame}
    {parameter : Parameter} {place : Place} {x : Usize}
    (h : Agree α β (raw p request α frame parameter place x).reads) :
    raw p request α frame parameter place x = raw p request β frame parameter place x := by
  unfold raw at h ⊢
  dsimp only at h ⊢
  repeat' split
  all_goals
    simp only [*] at h
    rw [show α _ = β _ from h.head]

theorem parameter_local {p : Program} {request : Request} {frames : List Frame} {α β : Analyses}
    {place : Place} {x : Usize} {a : Reading} {reads : List (Place × Bool)}
    (hr : ParameterRule p request frames α place x a reads) (h : Agree α β reads) :
    ParameterRule p request frames β place x a reads := by
  obtain ⟨frame, definition, parameter, hf, hd, hx, hr⟩ := hr
  refine ⟨frame, definition, parameter, hf, hd, hx, ?_⟩
  dsimp only at hr ⊢
  have hw : raw p request α frame parameter place x = raw p request β frame parameter place x := by
    refine raw_congr fun r hm => ?_
    rcases hr with ⟨-, -, rfl⟩ | ⟨v, k, -, -, -, -, rfl⟩
    · exact h r hm
    · exact h r (List.mem_append_left _ hm)
  rw [← hw]
  rcases hr with hr | ⟨v, k, ho, hp, hi, ha, hs⟩
  · exact .inl hr
  · refine .inr ⟨v, k, ho, hp, hi, ?_⟩
    have hc := walk_congr Reading.Definitive Reading.Hard parameter.predicates.val
      (fun c => check (refusal place (raw p request α frame parameter place x).provided c.message)
        (α ⟨k, c.condition⟩))
      (fun c => check (refusal place (raw p request α frame parameter place x).provided c.message)
        (β ⟨k, c.condition⟩)) fun c b hb => by
        have hm : ((⟨k, c.condition⟩ : Place), b) ∈ reads := by
          rw [hs]
          refine List.mem_append_right _ ?_
          rw [List.zip_map_left]
          exact List.mem_map.mpr ⟨(c, b), hb, rfl⟩
        rw [show α ⟨k, c.condition⟩ = β ⟨k, c.condition⟩ from h _ hm]
    exact ⟨ha.trans (by rw [strict_congr _ hc]), hs.trans (by rw [hc])⟩

theorem project_local {p : Program} {frames : List Frame} {α β : Analyses} {operand : Place}
    {label : Usize} {a : Reading} {reads : List (Place × Bool)}
    (hr : ProjectRule p frames α operand label a reads) (h : Agree α β reads) :
    ProjectRule p frames β operand label a reads := by
  unfold ProjectRule at hr ⊢
  cases hi : instanceOf (α operand) with
  | none =>
    simp only [hi] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [← h.head, hi, and_self]
  | some i =>
    simp only [hi] at hr
    obtain ⟨definition, f, hd, hf, rfl, rfl⟩ := hr
    simp only [← h.head, hi]
    exact ⟨definition, f, hd, hf, by rw [show α ⟨i, f.2.2⟩ = β ⟨i, f.2.2⟩ from h.tail.head], rfl⟩

theorem sum_congr {α β : Analyses} {frame : Usize} {total : Total} {ps : List Place}
    (h : Agree α β (sumRule α frame total ps).2) :
    sumRule α frame total ps = sumRule β frame total ps := by
  have rest (owner : Option Usize) (hg : Agree α β (primitiveReads α ps)) :
      (strict (ps.map α) (sumOut total owner), primitiveReads α ps) =
      (strict (ps.map β) (sumOut total owner), primitiveReads β ps) := by
    obtain ⟨hs, hp⟩ := primitive_congr hg (sumOut total owner)
    rw [hs, hp]
  unfold sumRule at h ⊢
  dsimp only at h ⊢
  cases total with
  | Amount kind => exact rest none h
  | Loose family => exact rest none h
  | Owned family e =>
    dsimp only at h ⊢
    cases hi : instanceOf (α ⟨frame, e⟩) with
    | none =>
      simp only [hi] at h
      simp only [← h.head, hi]
    | some w =>
      simp only [hi] at h
      simp only [← h.head, hi]
      exact headed_congr h (rest (some w))

theorem eachOf_congr {α β : Analyses} {frame : Usize} {op : ListOperator} {es : List Thunk}
    {ks : List Usize} {body : Usize} (h : Agree α β (eachOf α frame op es ks body).2) :
    eachOf α frame op es ks body = eachOf β frame op es ks body := by
  unfold eachOf at h ⊢
  dsimp only at h ⊢
  cases op with
  | Map => rfl
  | Filter =>
    obtain ⟨hs, hp⟩ := primitive_congr h fun vs => .value (.list (keepElements es vs))
    simp only [hs, hp]
  | «Sort» descending =>
    obtain ⟨hs, hp⟩ := primitive_congr h (sortOut descending es)
    simp only [hs, hp]
  | Find y =>
    obtain ⟨hs, hp⟩ := choose_congr h
    simp only [hs, hp]
  | Junction b =>
    obtain ⟨hs, hp⟩ := junction_congr h
    simp only [hs, hp]
  | Sum total => exact sum_congr h
  | Product kind =>
    obtain ⟨hs, hp⟩ := primitive_congr h fun vs =>
      if vs = [] then .veto (.computation .ListEmpty) else foldOut .Multiply (amount kind 1) vs
    simp only [hp]
    rw [hs]
  | Unique =>
    obtain ⟨hs, hp⟩ := primitive_congr h uniqueOut
    simp only [hs, hp]
  | Index =>
    obtain ⟨hs, hp⟩ := primitive_congr h indexOut
    simp only [hs, hp]

theorem each_local {frames : List Frame} {α β : Analyses} {place : Place} {each : Each}
    {a : Reading} {reads : List (Place × Bool)} (hr : EachRule frames α place each a reads)
    (h : Agree α β reads) : EachRule frames β place each a reads := by
  unfold EachRule at hr ⊢
  dsimp only at hr ⊢
  split at hr
  · rename_i es ho
    obtain ⟨ks, hk, rfl, rfl⟩ := hr
    rw [← h.head]
    simp only [ho]
    exact ⟨ks, hk, by rw [eachOf_congr h.tail], by rw [eachOf_congr h.tail]⟩
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := hr
    rw [← h.head]
    split
    · rename_i es ho
      exact absurd ho (hn es)
    · exact ⟨rfl, rfl⟩

theorem force_congr {α β : Analyses} {t : Thunk} (h : Agree α β (force α t).2) :
    force α t = force β t := by
  cases t with
  | ready v => rfl
  | place p =>
    have hp : α p = β p := h.head
    simp only [force, hp]

theorem end_local {α β : Analyses} {list : Place} {last : Bool} {a : Reading}
    {reads : List (Place × Bool)} (hr : EndRule α list last a reads) (h : Agree α β reads) :
    EndRule β list last a reads := by
  unfold EndRule at hr ⊢
  dsimp only at hr ⊢
  split at hr
  · rename_i es ho
    obtain ⟨rfl, rfl⟩ := hr
    rw [← h.head]
    simp only [ho]
    have ht := h.tail
    split at ht
    · rename_i e he
      rw [force_congr ht]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · rename_i hn
    obtain ⟨rfl, rfl⟩ := hr
    rw [← h.head]
    split
    · rename_i es ho
      exact absurd ho (hn es)
    · exact ⟨rfl, rfl⟩

theorem follows_local {α β : Analyses} {place : Place} {a : Reading}
    {reads : List (Place × Bool)} (hr : Follows α place a reads) (h : Agree α β reads) :
    Follows β place a reads := by
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨h.head, rfl⟩

/-- 10.3: what the rule of a place gives depends on the analyses of the places it reads only. -/
theorem rule_local {p : Program} {request : Request} {frames : List Frame} {α β : Analyses}
    {place : Place} {a : Reading} {reads : List (Place × Bool)} {t : Term}
    (hr : Rule p request frames α place a reads t) (h : Agree α β reads) :
    Rule p request frames β place a reads t := by
  cases t with
  | Parameter x => exact parameter_local hr h
  | Read l =>
    obtain ⟨frame, definition, f, hf, hd, hx, hr⟩ := hr
    exact ⟨frame, definition, f, hf, hd, hx, follows_local hr h⟩
  | Given x => exact given_local hr h
  | Binder k =>
    obtain ⟨frame, b, hf, hb, hr⟩ := hr
    have hr2 : reads = _ := congrArg Prod.snd hr
    rw [hr2] at h
    exact ⟨frame, b, hf, hb, hr.trans (force_congr h)⟩
  | Implicit g =>
    obtain ⟨frame, b, hf, hb, hr⟩ := hr
    refine ⟨frame, b, hf, hb, ?_⟩
    cases b with
    | Place place' => exact follows_local hr h
    | Root =>
      obtain ⟨i, hi, hr⟩ := hr
      exact ⟨i, hi, follows_local hr h⟩
  | Project e label ds => exact project_local hr h
  | Primitive op es =>
    obtain ⟨rfl, rfl⟩ := hr
    exact primitive_congr h (applyBases op)
  | Junction b es =>
    obtain ⟨rfl, rfl⟩ := hr
    exact junction_congr h
  | Choose d bs =>
    obtain ⟨rfl, rfl⟩ := hr
    exact choose_congr h
  | Probe e =>
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨congrArg probe h.head, rfl⟩
  | Each each => exact each_local hr h
  | End last list => exact end_local hr h
  | Quantity q => exact quantity_local hr h
  | Magnitude m => exact magnitude_local hr h
  | Sized op es sizing => exact sized_local hr h
  | Boolean b => exact hr
  | Number r => exact hr
  | Ratio r => exact hr
  | Apply application => exact hr
  | Veto k m => exact hr
  | List es => exact hr
  | Own => exact hr
  | Text t => exact hr
  | Date d => exact hr
  | Time t => exact hr
  | Instant => exact hr

/-- A rule sees the instant through the offset only, but for that of the instant. -/
theorem rule_instant {p : Program} {request : Request} {frames : List Frame} {α : Analyses}
    {place : Place} {a : Reading} {reads : List (Place × Bool)} {t : Term} {s : math.calendar.Date}
    (hr : Rule p request frames α place a reads t) (ho : offsetOf s = offsetOf request.instant)
    (ht : t ≠ .Instant) : Rule p (atInstant request s) frames α place a reads t := by
  cases t with
  | Instant => exact absurd rfl ht
  | Given x =>
    unfold Rule GivenRule
    rw [show offsetOf (atInstant request s).instant = offsetOf request.instant from ho]
    exact hr
  | Date d =>
    unfold Rule
    rw [show offsetOf (atInstant request s).instant = offsetOf request.instant from ho]
    exact hr
  | Time d =>
    unfold Rule
    rw [show offsetOf (atInstant request s).instant = offsetOf request.instant from ho]
    exact hr
  | _ => exact hr

/-! ## An operator of the instant and a date -/

theorem readUntil_two {P : Reading → Prop} {a b : Reading} {l : List Reading}
    (h : (readUntil P (a :: b :: l)).length = 2) : ¬ P a ∧ (P b ∨ l = []) := by
  unfold readUntil at h
  by_cases ha : P a
  · simp [ha] at h
  · refine ⟨ha, ?_⟩
    rw [ite_eq_right ha] at h
    unfold readUntil at h
    by_cases hb : P b
    · exact .inl hb
    · refine .inr ?_
      rw [ite_eq_right hb] at h
      cases l with
      | nil => rfl
      | cons c l =>
        unfold readUntil at h
        split at h <;> simp at h

theorem readUntil_of {P : Reading → Prop} {a b : Reading} {l : List Reading} (ha : ¬ P a)
    (hb : P b ∨ l = []) : readUntil P (a :: b :: l) = [a, b] := by
  unfold readUntil
  rw [ite_eq_right ha]
  unfold readUntil
  by_cases hp : P b
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, hb.resolve_left hp]
    rfl

theorem readUntil_length_le (P : Reading → Prop) (l : List Reading) :
    (readUntil P l).length ≤ l.length := by
  induction l with
  | nil => simp [readUntil]
  | cons a l ih =>
    unfold readUntil
    split <;> simp [ih]

/-- A primitive that reads two operands, the one or the other of which is the instant, gives what
it gives at another instant when the operator does. -/
theorem primitive_two {α β : Analyses} {ps : List Place} {x y : Place × Bool}
    (hr : primitiveReads α ps = [x, y])
    (hx : (α x.1).Definitive ↔ (β x.1).Definitive) (hy : (α y.1).Definitive ↔ (β y.1).Definitive)
    (hx' : (α x.1).Hard ↔ (β x.1).Hard) {f : List Val → Out}
    (hf : strict [α x.1, α y.1] f = strict [β x.1, β y.1] f) :
    strict (ps.map α) f = strict (ps.map β) f ∧ primitiveReads α ps = primitiveReads β ps := by
  have hl := congrArg List.length hr
  have hle := readUntil_length_le Reading.Definitive (ps.map α)
  simp only [primitiveReads, walkReads, List.length_zip, demandUntil_length, List.length_cons,
    List.length_nil, List.length_map] at hl hle
  match ps, hr, hl, hle with
  | [], _, hl, _ => simp at hl
  | [a], _, hl, _ =>
    simp only [List.length_cons, List.length_nil] at hl
    omega
  | a :: b :: l, hr, hl, hle =>
    obtain ⟨hna, hb⟩ := readUntil_two (P := Reading.Definitive) (a := α a) (b := α b)
      (l := l.map α) (by simpa using (by omega :
        (readUntil Reading.Definitive ((a :: b :: l).map α)).length = 2))
    have ha2 : readUntil Reading.Definitive ((a :: b :: l).map α) = [α a, α b] :=
      readUntil_of hna hb
    unfold primitiveReads walkReads at hr ⊢
    rw [ha2] at hr ⊢
    have hp := congrArg (List.map Prod.fst) hr
    have hxy : a = x.1 ∧ b = y.1 := by
      have hd : ∃ c d, demandUntil Reading.Hard [α a, α b] = [c, d] := by
        have hdl := demandUntil_length Reading.Hard [α a, α b]
        match demandUntil Reading.Hard [α a, α b], hdl with
        | [c, d], _ => exact ⟨c, d, rfl⟩
      obtain ⟨c, d, hd⟩ := hd
      rw [hd] at hp
      simpa using hp
    obtain ⟨rfl, rfl⟩ := hxy
    have hb2 : readUntil Reading.Definitive ((x.1 :: y.1 :: l).map β) = [β x.1, β y.1] := by
      refine readUntil_of (fun h => hna (hx.mpr h)) ?_
      rcases hb with hb | hb
      · exact .inl (hy.mp hb)
      · exact .inr (by simpa using hb)
    refine ⟨?_, ?_⟩
    · have h1 : strict ((x.1 :: y.1 :: l).map α) f = strict [α x.1, α y.1] f :=
        strict_congr f (ha2.trans (readUntil_of (l := []) hna (.inr rfl)).symm)
      have h2 : strict ((x.1 :: y.1 :: l).map β) f = strict [β x.1, β y.1] f :=
        strict_congr f (hb2.trans
          (readUntil_of (l := []) (fun h => hna (hx.mpr h)) (.inr rfl)).symm)
      rw [h1, h2, hf]
    · rw [hb2]
      by_cases hh : (α x.1).Hard
      · simp only [demandUntil, hh, hx'.mp hh, ite_true]
        rfl
      · have hh' : ¬ (β x.1).Hard := fun h => hh (hx'.mpr h)
        simp only [demandUntil, hh, hh', ite_false]
        simp

theorem settledValue_not_hard (v : Val) : ¬ (settledValue v).Hard := fun h => h rfl

theorem settledValue_not_definitive (v : Val) : ¬ (settledValue v).Definitive := fun h => h.2 rfl

/-- A strict operator on two settled values and the operand, in one order. -/
theorem strict_outcome {u v : Val} {o : Reading} {f : List Val → Out}
    (h : ∀ w, o.outcome = .value w → f [u, w] = f [v, w]) :
    strict [settledValue u, o] f = strict [settledValue v, o] f := by
  obtain ⟨out, ks, asked⟩ := o
  have hu := settledValue_not_definitive u
  have hv := settledValue_not_definitive v
  have hru := readUntil_of (l := []) hu (.inr rfl) (b := ⟨out, ks, asked⟩)
  have hrv := readUntil_of (l := []) hv (.inr rfl) (b := ⟨out, ks, asked⟩)
  have ho : strictOut [settledValue u, ⟨out, ks, asked⟩] f =
      strictOut [settledValue v, ⟨out, ks, asked⟩] f := by
    cases out with
    | value w =>
      have hw := h w rfl
      simpa [strictOut, settledValue, Reading.hard, Reading.isMissing, Reading.value?,
        List.findSome?_cons, List.filterMap_cons] using hw
    | veto r =>
      cases r <;> simp [strictOut, settledValue, Reading.hard, Reading.isMissing, Reading.missing,
        List.findSome?_cons]
  unfold strict
  rw [hru, hrv]
  dsimp only
  rw [ho]
  have he : (∃ a ∈ ([settledValue u, ⟨out, ks, asked⟩] : List Reading), a.Definitive) ↔
      ∃ a ∈ ([settledValue v, ⟨out, ks, asked⟩] : List Reading), a.Definitive := by simp [hu, hv]
  by_cases hd' : ∃ a ∈ ([settledValue u, ⟨out, ks, asked⟩] : List Reading), a.Definitive
  · rw [ite_eq_left hd', ite_eq_left (he.mp hd')]
    rfl
  · rw [ite_eq_right hd', ite_eq_right fun h => hd' (he.mpr h)]
    rfl

theorem strict_outcome_right {u v : Val} {o : Reading} {f : List Val → Out}
    (h : ∀ w, o.outcome = .value w → f [w, u] = f [w, v]) :
    strict [o, settledValue u] f = strict [o, settledValue v] f := by
  by_cases hd : o.Definitive
  · exact strict_congr f (by unfold readUntil; rw [ite_eq_left hd, ite_eq_left hd])
  obtain ⟨out, ks, asked⟩ := o
  have hu := settledValue_not_definitive u
  have hv := settledValue_not_definitive v
  have hru := readUntil_of (l := []) hd (.inr rfl) (b := settledValue u)
  have hrv := readUntil_of (l := []) hd (.inr rfl) (b := settledValue v)
  have ho : strictOut [⟨out, ks, asked⟩, settledValue u] f =
      strictOut [⟨out, ks, asked⟩, settledValue v] f := by
    cases out with
    | value w =>
      have hw := h w rfl
      simpa [strictOut, settledValue, Reading.hard, Reading.isMissing, Reading.value?,
        List.findSome?_cons, List.filterMap_cons] using hw
    | veto r =>
      cases r <;> simp [strictOut, settledValue, Reading.hard, Reading.isMissing, Reading.missing,
        List.findSome?_cons]
  unfold strict
  rw [hru, hrv]
  dsimp only
  rw [ho]
  have he : (∃ a ∈ ([⟨out, ks, asked⟩, settledValue u] : List Reading), a.Definitive) ↔
      ∃ a ∈ ([⟨out, ks, asked⟩, settledValue v] : List Reading), a.Definitive := by simp [hu, hv]
  by_cases hd' : ∃ a ∈ ([⟨out, ks, asked⟩, settledValue u] : List Reading), a.Definitive
  · rw [ite_eq_left hd', ite_eq_left (he.mp hd')]
    rfl
  · rw [ite_eq_right hd', ite_eq_right fun h => hd' (he.mpr h)]
    rfl

/-- No boundary is after the one instant and not after the other. -/
def Clear (r s n : Int) : Prop := ¬ (r < n ∧ n ≤ s)

theorem holds_left {op : Operator} {r s d : Int} (h : r ≤ s)
    (hc : ∀ n, Changes op true d n → Clear r s n) (ho : Comparison op) :
    holds op (compare r d) = holds op (compare s d) := by
  unfold Comparison at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold Clear at hc
  rcases ho with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Changes, ite_true, forall_eq, forall_eq_or_imp] at hc <;>
    simp only [holds, compare_lt_iff_lt, compare_gt_iff_gt, compare_eq_iff_eq, ne_eq,
      Option.some.injEq, decide_eq_decide] <;> omega

theorem holds_right {op : Operator} {r s d : Int} (h : r ≤ s)
    (hc : ∀ n, Changes op false d n → Clear r s n) (ho : Comparison op) :
    holds op (compare d r) = holds op (compare d s) := by
  unfold Comparison at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  unfold Clear at hc
  rcases ho with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Changes, Bool.false_eq_true, ite_false, forall_eq, forall_eq_or_imp] at hc <;>
    simp only [holds, compare_lt_iff_lt, compare_gt_iff_gt, compare_eq_iff_eq, ne_eq,
      Option.some.injEq, decide_eq_decide] <;> omega

theorem compare_left {op : Operator} {r s : math.calendar.Date} {w : Val} (ho : Comparison op)
    (h : ∀ d, w = .date d → holds op (compare (Calendar.instant r) (Calendar.instant d)) =
      holds op (compare (Calendar.instant s) (Calendar.instant d))) :
    applyBases op [.date r, w] = applyBases op [.date s, w] := by
  unfold Comparison at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  cases w with
  | date d =>
    have hd := h d rfl
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, applyPlain, applyIndex, base, ordered,
        compareVals, hd]
  | _ =>
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, applyPlain, applyIndex, base]

theorem compare_right {op : Operator} {r s : math.calendar.Date} {w : Val} (ho : Comparison op)
    (h : ∀ d, w = .date d → holds op (compare (Calendar.instant d) (Calendar.instant r)) =
      holds op (compare (Calendar.instant d) (Calendar.instant s))) :
    applyBases op [w, .date r] = applyBases op [w, .date s] := by
  unfold Comparison at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  cases w with
  | date d =>
    have hd := h d rfl
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, applyPlain, applyIndex, base, ordered,
        compareVals, hd]
  | _ =>
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, applyPlain, applyIndex, base]

theorem member_left {r s : math.calendar.Date} {w : Val}
    (hrs : Calendar.instant r ≤ Calendar.instant s)
    (h : ∀ a b, w = .range (.date a) (.date b) →
      Clear (Calendar.instant r) (Calendar.instant s) (Calendar.instant a) ∧
      Clear (Calendar.instant r) (Calendar.instant s) (Calendar.instant b)) :
    applyBases .Member [.date r, w] = applyBases .Member [.date s, w] := by
  cases w with
  | range lo hi =>
    by_cases hd : ∃ a b, lo = .date a ∧ hi = .date b
    · obtain ⟨a, b, rfl, rfl⟩ := hd
      obtain ⟨ha, hb⟩ := h a b rfl
      unfold Clear at ha hb
      have h1 : (compare (Calendar.instant a) (Calendar.instant r) ≠ .gt ↔
          compare (Calendar.instant a) (Calendar.instant s) ≠ .gt) := by
        simp only [ne_eq, compare_gt_iff_gt]
        omega
      have h2 : (compare (Calendar.instant b) (Calendar.instant r) = .gt ↔
          compare (Calendar.instant b) (Calendar.instant s) = .gt) := by
        simp only [compare_gt_iff_gt]
        omega
      simp [applyBases, apply, approximates, applyDates, applyIndex, compareVals, h1, h2]
    · cases lo <;> cases hi <;>
        first
        | exact absurd ⟨_, _, rfl, rfl⟩ hd
        | simp [applyBases, apply, approximates, applyDates, applyIndex, compareVals]
  | date d => rfl
  | _ => simp [applyBases, apply, approximates, applyDates, applyPlain, applyIndex]

/-! ## The answer at another instant -/

/-- An entry with a date as its outcome. -/
def restated (s : math.calendar.Date) (e : Entry) : Entry :=
  { e with analysis := { e.analysis with outcome := .Value (.Item (.Date s)) } }

/-- The entries, those of which that are the instant with another one. -/
def moved (ds : List Dep) (s : math.calendar.Date) (entries : List Entry) : List Entry :=
  entries.mapIdx fun i e => if ds[i]? = some .clock then restated s e else e

theorem moved_at {ds : List Dep} {s : math.calendar.Date} {entries : List Entry} {i : Nat} {e : Entry}
    (h : entries[i]? = some e) :
    (moved ds s entries)[i]? = some (if ds[i]? = some .clock then restated s e else e) := by
  simp [moved, h]

theorem moved_same {ds : List Dep} {s : math.calendar.Date} {entries : List Entry} {i : Nat}
    (h : ds[i]? ≠ some .clock) : (moved ds s entries)[i]? = entries[i]? := by
  simp [moved, h]

theorem restated_place (s : math.calendar.Date) (e : Entry) (c : Prop) [Decidable c] :
    (if c then restated s e else e).place = e.place := by split <;> rfl

theorem restated_reads (s : math.calendar.Date) (e : Entry) (c : Prop) [Decidable c] :
    (if c then restated s e else e).reads = e.reads := by split <;> rfl

theorem moved_length (ds : List Dep) (s : math.calendar.Date) (entries : List Entry) :
    (moved ds s entries).length = entries.length := by simp [moved]

theorem moved_place (ds : List Dep) (s : math.calendar.Date) (entries : List Entry) (i : Nat) :
    ((moved ds s entries)[i]?).map (·.place) = (entries[i]?).map (·.place) := by
  cases h : entries[i]? with
  | none =>
    simp [moved, h]
  | some e => rw [moved_at h, Option.map_some, restated_place]; rfl

theorem moved_places (ds : List Dep) (s : math.calendar.Date) (entries : List Entry) :
    (moved ds s entries).map (·.place) = entries.map (·.place) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, moved_place]

/-- The analysis of the place of an entry is that of the entry. -/
theorem analysisAt_entry {entries : List Entry} (once : (entries.map (·.place)).Nodup) {i : Nat}
    {e : Entry} (h : entries[i]? = some e) : analysisAt entries e.place = reading e.analysis := by
  unfold analysisAt
  cases hf : entries.find? (fun x => x.place = e.place) with
  | none =>
    have := List.find?_eq_none.mp hf e (List.mem_of_getElem? h)
    simp at this
  | some x =>
    have hx : x.place = e.place := by simpa using List.find?_some hf
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hf)
    have hi' : i < (entries.map (·.place)).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp h).1
    have hij : i = j := (List.Nodup.getElem?_inj hi' once).mp (by
      rw [List.getElem?_map, List.getElem?_map, h, hj, Option.map_some, Option.map_some, hx])
    subst hij
    rw [h] at hj
    cases hj
    rfl

/-- A place that a rule reads is of an entry. -/
theorem read_at {entries : List Entry} {rs : List Read} {reads : List (Place × Bool)}
    (h : readPlaces entries rs = reads.map (fun r => (some r.1, r.2))) {k : Nat}
    {x : Place × Bool} (hx : reads[k]? = some x) :
    ∃ r e, rs[k]? = some r ∧ entries[r.entry.val]? = some e ∧ e.place = x.1 := by
  have hk := congrArg (·[k]?) h
  simp only [readPlaces, List.getElem?_map, hx, Option.map_some] at hk
  cases hr : rs[k]? with
  | none => simp [hr] at hk
  | some r =>
    cases he : entries[r.entry.val]? with
    | none => simp [hr, he] at hk
    | some e =>
      simp [hr, he] at hk
      exact ⟨r, e, rfl, he, hk.1⟩

theorem reads_length {entries : List Entry} {rs : List Read} {reads : List (Place × Bool)}
    (h : readPlaces entries rs = reads.map (fun r => (some r.1, r.2))) :
    rs.length = reads.length := by
  have := congrArg List.length h
  simpa [readPlaces] using this

theorem getD_clock {o : Option Dep} (h : o.getD .independent = .clock) : o = some .clock := by
  cases o with
  | none => exact absurd h (by decide)
  | some d => exact congrArg some h

theorem passed_some {rs : List Dep} {d : Dep} (h : passed rs = some d) :
    d ≠ .clock ∧ .clock ∉ rs := by
  unfold passed at h
  split at h
  · cases h
  · rename_i hc
    split at h <;> cases h <;> exact ⟨by decide, hc⟩

/-- The three ways an entry can depend on the instant. -/
theorem dep_cases {p : Program} {ds : List Dep} {e : Entry} {node : Node} {d : Dep}
    (hn : p.terms.val[e.place.term.val]? = some node) (h : entryDep p ds e = some d) :
    (d = .clock ∧ node.term = .Instant) ∨
    (d = .clock ∧ ∃ g, node.term = .Implicit g ∧ .clock ∈ readDeps ds e.reads.val) ∨
    (d ≠ .clock ∧ node.term ≠ .Instant ∧ .clock ∉ readDeps ds e.reads.val) ∨
    (d ≠ .clock ∧ ∃ op es, node.term = .Primitive op es ∧
      IsBoundary op (readDeps ds e.reads.val)) := by
  unfold entryDep at h
  rw [hn] at h
  dsimp only [Option.map_some] at h
  cases ht : node.term with
  | Instant =>
    rw [ht] at h
    exact .inl ⟨(Option.some.inj h).symm, rfl⟩
  | Implicit g =>
    rw [ht] at h
    dsimp only at h
    split at h
    · rename_i hc
      exact .inr (.inl ⟨(Option.some.inj h).symm, g, rfl, hc⟩)
    · exact .inr (.inr (.inl ⟨(passed_some h).1, by simp, (passed_some h).2⟩))
  | Primitive op es =>
    rw [ht] at h
    dsimp only at h
    split at h
    · rename_i hc
      cases h
      exact .inr (.inr (.inr ⟨by decide, op, es, rfl, hc⟩))
    · exact .inr (.inr (.inl ⟨(passed_some h).1, by simp, (passed_some h).2⟩))
  | _ =>
    rw [ht] at h
    exact .inr (.inr (.inl ⟨(passed_some h).1, by simp, (passed_some h).2⟩))

/-- What an answer and its dependences are. -/
structure Swept (p : Program) (request : Request) (answer : Answer) (ds : List Dep) : Prop where
  answers : ∃ outlets, IsAnswer p request { answer with outlets := outlets }
  deps : AreDeps p answer.entries.val ds

namespace Swept

variable {p : Program} {request : Request} {answer : Answer} {ds : List Dep}

theorem once (h : Swept p request answer ds) : (answer.entries.val.map (·.place)).Nodup := by
  obtain ⟨os, ha⟩ := h.answers
  exact ha.once

theorem before (h : Swept p request answer ds) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {r : Read} (hr : r ∈ e.reads.val) :
    r.entry.val < i := by
  obtain ⟨os, ha⟩ := h.answers
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp he
  exact ha.before i hi r (hx ▸ hr)

/-- An entry whose dependence is the clock is the instant, settled. -/
theorem clock (h : Swept p request answer ds) (i : Nat) (e : Entry)
    (he : answer.entries.val[i]? = some e) (hc : ds[i]? = some .clock) :
    reading e.analysis = settledValue (.date request.instant) := by
  induction i using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    obtain ⟨os, ha⟩ := h.answers
    obtain ⟨node, frame, hn, hf, hs, reads, hreads, hrule⟩ :=
      ha.ruled e (List.mem_of_getElem? he)
    rcases dep_cases hn ((h.deps.2 i e he).trans hc) with ⟨-, ht⟩ | ⟨-, g, ht, hm⟩ | ⟨hd, -⟩ |
      ⟨hd, -⟩
    · rw [ht] at hrule
      exact hrule.1
    · rw [ht] at hrule
      have hfollow : ∃ pl, Follows (analysisAt answer.entries.val) pl (reading e.analysis)
          reads := by
        obtain ⟨frame', b, -, -, hb⟩ := hrule
        cases b with
        | Place pl => exact ⟨pl, hb⟩
        | Root =>
          obtain ⟨x, -, hx⟩ := hb
          exact ⟨_, hx⟩
      obtain ⟨pl, ha', hr⟩ := hfollow
      obtain ⟨r, hr', hclock⟩ := List.mem_map.mp hm
      obtain ⟨r0, e0, hr0, he0, hp0⟩ := read_at (k := 0) (x := (pl, true)) hreads (by rw [hr]; rfl)
      have hlen := reads_length hreads
      rw [hr, List.length_singleton] at hlen
      have hrr : r = r0 := by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr'
        have hk0 : k = 0 := by
          have := (List.getElem?_eq_some_iff.mp hk).1
          omega
        subst hk0
        rw [hr0] at hk
        exact (Option.some.inj hk).symm
      subst hrr
      rw [ha', show pl = e0.place from hp0.symm, analysisAt_entry h.once he0]
      exact ih _ (h.before he hr') e0 he0 (getD_clock hclock)
    · exact absurd rfl hd
    · exact absurd rfl hd

theorem moved_analysis (h : Swept p request answer ds) (s : math.calendar.Date) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) :
    analysisAt (moved ds s answer.entries.val) e.place =
      if ds[i]? = some .clock then settledValue (.date s) else reading e.analysis := by
  have hm := moved_at (ds := ds) (s := s) he
  have ho : ((moved ds s answer.entries.val).map (·.place)).Nodup := by
    rw [moved_places]; exact h.once
  have hx := analysisAt_entry ho hm
  rw [restated_place] at hx
  rw [hx]
  split
  · rename_i hc
    have hk := h.clock i e he hc
    simp only [reading, settledValue, Reading.mk.injEq] at hk
    simp only [reading, restated, settledValue, out, val, item, hk.2.1, hk.2.2]
  · rfl

/-- A place that is read, when its entry is not the instant. -/
theorem still (h : Swept p request answer ds) (s : math.calendar.Date) {e : Entry}
    {reads : List (Place × Bool)}
    (hreads : readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)))
    {k : Nat} {x : Place × Bool} (hx : reads[k]? = some x)
    (hd : (readDeps ds e.reads.val)[k]? ≠ some .clock) :
    analysisAt answer.entries.val x.1 = analysisAt (moved ds s answer.entries.val) x.1 := by
  obtain ⟨r, e0, hr, he0, hp⟩ := read_at hreads hx
  rw [← hp, h.moved_analysis s he0, analysisAt_entry h.once he0]
  split
  · rename_i hc
    refine absurd ?_ hd
    simp only [readDeps, List.getElem?_map, hr, Option.map_some, hc, Option.getD_some]
  · rfl

/-- A place that is read, when its entry is the instant. -/
theorem turned (h : Swept p request answer ds) (s : math.calendar.Date) {e : Entry}
    {reads : List (Place × Bool)}
    (hreads : readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)))
    {k : Nat} {x : Place × Bool} (hx : reads[k]? = some x)
    (hd : (readDeps ds e.reads.val)[k]? = some .clock) :
    analysisAt answer.entries.val x.1 = settledValue (.date request.instant) ∧
      analysisAt (moved ds s answer.entries.val) x.1 = settledValue (.date s) := by
  obtain ⟨r, e0, hr, he0, hp⟩ := read_at hreads hx
  simp only [readDeps, List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hd
  have hc := getD_clock hd
  rw [← hp, h.moved_analysis s he0, analysisAt_entry h.once he0, ite_eq_left hc]
  exact ⟨h.clock _ e0 he0 hc, rfl⟩

/-- The outcome of an operand, as a boundary reads it. -/
theorem readOut_at (h : Swept p request answer ds) {e : Entry} {reads : List (Place × Bool)}
    (hreads : readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)))
    {k : Nat} {x : Place × Bool} (hx : reads[k]? = some x) :
    readOut answer.entries.val e.reads.val k =
      some (analysisAt answer.entries.val x.1).outcome := by
  obtain ⟨r, e0, hr, he0, hp⟩ := read_at hreads hx
  rw [← hp, analysisAt_entry h.once he0]
  simp [readOut, hr, he0, reading]

end Swept

/-- No boundary is between an instant and another one before the next boundary. -/
theorem clear {p : Program} {entries : List Entry} {ds : List Dep} {r s : math.calendar.Date}
    {next : Option math.calendar.Date} (hr : Calendar.ValidDate r) (hn : IsNext p entries ds r next)
    (hs : Calendar.ValidDate s) (ho : offsetOf s = offsetOf r)
    (hl : ∀ d, next = some d → Calendar.instant s < Calendar.instant d) {n : Int}
    (hb : Boundary p entries ds n) : Clear (Calendar.instant r) (Calendar.instant s) n := by
  rintro ⟨h1, h2⟩
  cases next with
  | some d =>
    have := hn.2.2.2 n hb h1
    have := hl d rfl
    omega
  | none =>
    refine hn n hb h1 ?_
    have hoo : Calendar.offset s = Calendar.offset r := by
      cases s <;> cases r <;> simp only [offsetOf] at ho <;> subst ho <;> rfl
    have hlow := hr.low
    have hhigh := hs.high
    have hw : 0 ≤ n + Calendar.offset r * 60000000 ∧
        n + Calendar.offset r * 60000000 < Calendar.days * 86400000000 := by
      unfold Calendar.instant at h1 h2
      rw [hoo] at h2
      omega
    obtain ⟨m, hm⟩ : ∃ m : I64, m.val = n + Calendar.offset r * 60000000 := by
      have hd : (Calendar.days : Int) = 3652059 := rfl
      exact ⟨IScalar.ofIntCore (n + Calendar.offset r * 60000000) (by scalar_tac), by simp⟩
    have hwall : Calendar.wall (.Instant m (offsetOf r)) =
        n + Calendar.offset r * 60000000 := hm
    have hoff : Calendar.offset (.Instant m (offsetOf r)) = Calendar.offset r := by
      cases r <;> rfl
    refine ⟨.Instant m (offsetOf r), ⟨?_, ?_, ?_⟩, fun h => h, hoff, ?_⟩
    · rw [hwall]; exact hw.1
    · rw [hwall]; exact hw.2
    · rw [hoff]; exact hr.offset
    · have hi : Calendar.instant (.Instant m (offsetOf r)) = n := by
        unfold Calendar.instant
        rw [hwall, hoff]
        omega
      omega

/-- 10.4: a boundary occurrence gives the same when no boundary is between the instants. -/
theorem boundary_same {p : Program} {request : Request} {answer : Answer} {ds : List Dep}
    {s : math.calendar.Date} (h : Swept p request answer ds) {e : Entry} {node : Node} {op : Operator}
    {es : alloc.vec.Vec Usize} {reads : List (Place × Bool)} {ps : List Place}
    (hm : e ∈ answer.entries.val) (hn : p.terms.val[e.place.term.val]? = some node)
    (ht : node.term = .Primitive op es)
    (hreads : readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)))
    (hps : reads = primitiveReads (analysisAt answer.entries.val) ps)
    (hb : IsBoundary op (readDeps ds e.reads.val))
    (hle : Calendar.instant request.instant ≤ Calendar.instant s)
    (hc : ∀ n, Boundary p answer.entries.val ds n →
      Clear (Calendar.instant request.instant) (Calendar.instant s) n) :
    primitive (analysisAt answer.entries.val) op ps =
        primitive (analysisAt (moved ds s answer.entries.val)) op ps ∧
      primitiveReads (analysisAt answer.entries.val) ps =
        primitiveReads (analysisAt (moved ds s answer.entries.val)) ps := by
  have hlen := reads_length hreads
  have hcount : (readDeps ds e.reads.val).length = reads.length := by
    rw [← hlen]; simp [readDeps]
  have hentry : ∀ n, EntryBoundary p answer.entries.val ds e n →
      Clear (Calendar.instant request.instant) (Calendar.instant s) n :=
    fun n hn => hc n ⟨e, hm, hn⟩
  have two : reads.length = 2 → ∃ x y, reads = [x, y] := fun hl => by
    match reads, hl with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  rcases hb with ⟨hop, hrs | hrs⟩ | ⟨rfl, hrs⟩
  · obtain ⟨x, y, rfl⟩ := two (by rw [← hcount, hrs]; rfl)
    obtain ⟨hx, hx'⟩ := h.turned s hreads (k := 0) rfl (by rw [hrs]; rfl)
    have hy := h.still s hreads (k := 1) (x := y) rfl (by rw [hrs]; decide)
    refine primitive_two hps.symm ?_ (by rw [hy]) ?_ ?_
    · rw [hx, hx']
      exact iff_of_false (settledValue_not_definitive _) (settledValue_not_definitive _)
    · rw [hx, hx']
      exact iff_of_false (settledValue_not_hard _) (settledValue_not_hard _)
    · rw [hx, hx', ← hy]
      refine strict_outcome fun w hw => compare_left hop fun d hd => ?_
      refine holds_left hle (fun n hch => hentry n ?_) hop
      refine ⟨node, op, es, hn, ht, .inl ⟨hop, hrs, d, ?_, hch⟩⟩
      rw [h.readOut_at hreads (k := 1) (x := y) rfl, hw, hd]
  · obtain ⟨x, y, rfl⟩ := two (by rw [← hcount, hrs]; rfl)
    obtain ⟨hy, hy'⟩ := h.turned s hreads (k := 1) (x := y) rfl (by rw [hrs]; rfl)
    have hx := h.still s hreads (k := 0) (x := x) rfl (by rw [hrs]; decide)
    refine primitive_two hps.symm (by rw [hx]) ?_ (by rw [hx]) ?_
    · rw [hy, hy']
      exact iff_of_false (settledValue_not_definitive _) (settledValue_not_definitive _)
    · rw [hy, hy', ← hx]
      refine strict_outcome_right fun w hw => compare_right hop fun d hd => ?_
      refine holds_right hle (fun n hch => hentry n ?_) hop
      refine ⟨node, op, es, hn, ht, .inr (.inl ⟨hop, hrs, d, ?_, hch⟩)⟩
      rw [h.readOut_at hreads (k := 0) (x := x) rfl, hw, hd]
  · obtain ⟨x, y, rfl⟩ := two (by rw [← hcount, hrs]; rfl)
    obtain ⟨hx, hx'⟩ := h.turned s hreads (k := 0) (x := x) rfl (by rw [hrs]; rfl)
    have hy := h.still s hreads (k := 1) (x := y) rfl (by rw [hrs]; decide)
    refine primitive_two hps.symm ?_ (by rw [hy]) ?_ ?_
    · rw [hx, hx']
      exact iff_of_false (settledValue_not_definitive _) (settledValue_not_definitive _)
    · rw [hx, hx']
      exact iff_of_false (settledValue_not_hard _) (settledValue_not_hard _)
    · rw [hx, hx', ← hy]
      refine strict_outcome fun w hw => member_left hle fun a b hab => ?_
      have hbound (n : Int) (hn' : n = Calendar.instant a ∨ n = Calendar.instant b) :
          EntryBoundary p answer.entries.val ds e n := by
        refine ⟨node, .Member, es, hn, ht, .inr (.inr ⟨rfl, hrs, a, b, ?_, hn'⟩)⟩
        rw [h.readOut_at hreads (k := 1) (x := y) rfl, hw, hab]
      exact ⟨hentry _ (hbound _ (.inl rfl)), hentry _ (hbound _ (.inr rfl))⟩

/-- Every entry at the other instant is what the rule of its term gives there. -/
theorem moved_rule {p : Program} {request : Request} {answer : Answer} {ds : List Dep}
    {s : math.calendar.Date} (h : Swept p request answer ds)
    (ho : offsetOf s = offsetOf request.instant)
    (hle : Calendar.instant request.instant ≤ Calendar.instant s)
    (hc : ∀ n, Boundary p answer.entries.val ds n →
      Clear (Calendar.instant request.instant) (Calendar.instant s) n) {i : Nat} {e : Entry}
    (he : answer.entries.val[i]? = some e) {node : Node}
    (hn : p.terms.val[e.place.term.val]? = some node) {reads : List (Place × Bool)}
    (hreads : readPlaces answer.entries.val e.reads.val = reads.map (fun r => (some r.1, r.2)))
    (hrule : Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
      (reading e.analysis) reads node.term) :
    Rule p (atInstant request s) answer.frames.val (analysisAt (moved ds s answer.entries.val))
      e.place (analysisAt (moved ds s answer.entries.val) e.place) reads node.term := by
  rw [h.moved_analysis s he]
  have hlen := reads_length hreads
  have hdep := h.deps.2 i e he
  have hi : i < ds.length := by
    rw [h.deps.1]; exact (List.getElem?_eq_some_iff.mp he).1
  rw [List.getElem?_eq_getElem hi] at hdep ⊢
  rcases dep_cases hn hdep with ⟨hd, ht⟩ | ⟨hd, g, ht, hm⟩ | ⟨hd, ht, hm⟩ |
    ⟨hd, op, es, ht, hb⟩
  · rw [ht] at hrule ⊢
    rw [hd, ite_eq_left rfl]
    exact ⟨rfl, hrule.2⟩
  · rw [ht] at hrule ⊢
    rw [hd, ite_eq_left rfl]
    have follows {pl : Place}
        (hf : Follows (analysisAt answer.entries.val) pl (reading e.analysis) reads) :
        Follows (analysisAt (moved ds s answer.entries.val)) pl (settledValue (.date s))
          reads := by
      obtain ⟨-, rfl⟩ := hf
      refine ⟨?_, rfl⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
      have hk0 : k = 0 := by
        have hkl := (List.getElem?_eq_some_iff.mp hk).1
        simp only [readDeps, List.length_map, hlen, List.length_singleton] at hkl
        omega
      subst hk0
      exact (h.turned s hreads (k := 0) (x := (pl, true)) rfl hk).2.symm
    obtain ⟨frame, b, hf, hb, hr⟩ := hrule
    refine ⟨frame, b, hf, hb, ?_⟩
    cases b with
    | Place pl => exact follows hr
    | Root =>
      obtain ⟨x, hx, hr⟩ := hr
      exact ⟨x, hx, follows hr⟩
  · rw [ite_eq_right fun hx => hd (Option.some.inj hx)]
    refine rule_instant (rule_local hrule fun x hx => ?_) ho ht
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    exact h.still s hreads hk fun hc' => hm (List.mem_of_getElem? hc')
  · rw [ite_eq_right fun hx => hd (Option.some.inj hx)]
    rw [ht] at hrule ⊢
    obtain ⟨hv, hps⟩ := hrule
    obtain ⟨h1, h2⟩ := boundary_same h (List.mem_of_getElem? he) hn ht hreads hps hb hle hc
    exact ⟨hv.trans h1, hps.trans h2⟩

/-- 12, theorem 8: between two change points, nothing changes but the instant itself. -/
theorem nothing_changes : NothingChanges := by
  intro p request answer ds next s hvalid hsweep hdeps hno hnext hs ho hle hlt
  have h : Swept p request answer ds := ⟨hsweep.1, hdeps⟩
  have hc (n : Int) (hn : Boundary p answer.entries.val ds n) := clear hvalid hnext hs ho hlt hn
  obtain ⟨entries, hentries⟩ : ∃ entries : alloc.vec.Vec Entry,
      entries.val = moved ds s answer.entries.val :=
    ⟨alloc.vec.Vec.from (moved ds s answer.entries.val) (by
      rw [moved_length]; exact answer.entries.property), by simp⟩
  have hreadPlaces (rs : List Read) : readPlaces (moved ds s answer.entries.val) rs =
      readPlaces answer.entries.val rs := by
    unfold readPlaces
    exact List.map_congr_left fun r _ => by rw [moved_place]
  have hswept (n : Usize) (hn : n ∈ answer.outlets.val) :
      (moved ds s answer.entries.val)[n.val]? = answer.entries.val[n.val]? :=
    moved_same (hno n hn)
  have hat (pl : Place) : SweptAt { answer with entries := entries } pl ↔
      SweptAt answer pl := by
    unfold SweptAt
    simp only [hentries, moved_place]
  refine ⟨{ answer with entries := entries }, ⟨?_, ?_⟩, rfl, rfl,
    hentries ▸ moved_length _ _ _, ?_⟩
  · obtain ⟨os, ha⟩ := hsweep.1
    refine ⟨os, ⟨ha.root, ?_, ?_, ?_, ?_⟩⟩
    · show (entries.val.map (·.place)).Nodup
      rw [hentries, moved_places]
      exact ha.once
    · intro i hi r hr
      replace hi : i < entries.val.length := hi
      replace hr : r ∈ entries.val[i].reads.val := hr
      have hi' : i < answer.entries.val.length := by
        rw [← moved_length ds s, ← hentries]; exact hi
      have hx := moved_at (ds := ds) (s := s) (List.getElem?_eq_getElem hi')
      rw [← hentries, List.getElem?_eq_getElem hi] at hx
      rw [Option.some.inj hx, restated_reads] at hr
      exact ha.before i hi' r hr
    · intro e' he'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
      replace hi : entries.val[i]? = some e' := hi
      rw [hentries] at hi
      have hil : i < answer.entries.val.length := by
        rw [← moved_length ds s]; exact (List.getElem?_eq_some_iff.mp hi).1
      have he : answer.entries.val[i]? = some answer.entries.val[i] := List.getElem?_eq_getElem hil
      generalize answer.entries.val[i] = e at he
      have hx := moved_at (ds := ds) (s := s) he
      have hplace : e'.place = e.place := by
        rw [Option.some.inj (hi.symm.trans hx), restated_place]
      have hr : e'.reads = e.reads := by
        rw [Option.some.inj (hi.symm.trans hx), restated_reads]
      obtain ⟨node, frame, hn, hf, hscope, reads, hreads, hrule⟩ :=
        ha.ruled e (List.mem_of_getElem? he)
      have hnodup : ((moved ds s answer.entries.val).map (·.place)).Nodup := by
        rw [moved_places]; exact ha.once
      rw [hplace, hr]
      refine ⟨node, frame, hn, hf, hscope, reads,
        (show readPlaces entries.val _ = _ from hentries ▸ (hreadPlaces _).trans hreads), ?_⟩
      show Rule p (atInstant request s) answer.frames.val (analysisAt entries.val) e.place
        (reading e'.analysis) reads node.term
      rw [hentries]
      have hrr := moved_rule h ho hle hc he hn hreads hrule
      rw [show analysisAt (moved ds s answer.entries.val) e.place = reading e'.analysis by
        rw [← hplace]; exact analysisAt_entry hnodup hi] at hrr
      exact hrr
    · intro d hd
      obtain ⟨hl, hos⟩ := ha.outlets d hd
      refine ⟨hl, fun i o hi => ?_⟩
      obtain ⟨n, hn, hp⟩ := hos i o hi
      exact ⟨n, hn, (show (entries.val[n.val]?).map (·.place) = _ from
        hentries ▸ (moved_place _ _ _ _).trans hp)⟩
  · have hi := hsweep.2
    refine ⟨hi.nodup, fun d hd o hod => (hat _).mpr (hi.roots d hd o hod), ?_, ?_, ?_⟩
    · intro n hn e v pl he hv hh
      replace he : entries.val[n.val]? = some e := he
      rw [hentries] at he
      exact (hat pl).mpr (hi.holds n hn e v pl ((hswept n hn).symm.trans he) hv hh)
    · intro k n hk
      obtain ⟨e, he, hb⟩ := hi.made k n hk
      refine ⟨e, (show entries.val[n.val]? = some e from
        hentries ▸ (hswept n (List.mem_of_getElem? hk)).trans he), ?_⟩
      rcases hb with hb | ⟨j, m, e0, v, hj, hm, he0, hv, hh⟩
      · exact .inl hb
      · exact .inr ⟨j, m, e0, v, hj, hm, (show entries.val[m.val]? = some e0 from
          hentries ▸ (hswept m (List.mem_of_getElem? hm)).trans he0), hv, hh⟩
    · intro j hj
      have hl : entries.val.length = answer.entries.val.length := by
        rw [hentries]; simp [moved]
      change j < entries.val.length at hj
      rcases hi.needed j (hl ▸ hj) with hn | ⟨m, e, hjm, he, hx⟩
      · exact .inl hn
      · refine .inr ⟨m, _, hjm, (show entries.val[m]? = some _ from
          hentries ▸ moved_at (ds := ds) (s := s) he), ?_⟩
        rw [restated_reads]
        exact hx
  · intro i e e' he he'
    have hx := moved_at (ds := ds) (s := s) he
    replace he' : entries.val[i]? = some e' := he'
    rw [hentries] at he'
    obtain rfl := Option.some.inj (he'.symm.trans hx)
    refine ⟨restated_place _ _ _, restated_reads _ _ _, fun hd => ?_⟩
    rw [ite_eq_right hd]

end Lemma.Proofs.Constancy
