import LemmaVerified.Basic
import LemmaVerified.RulesSweep

/-! Theorem 8 of `CORE.md` 12: between two change points, nothing changes but the instant. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Constancy

open Lemma.Rules answers programs planning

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
    Rules.choose α bs d = Rules.choose β bs d ∧ chooseReads α bs d w = chooseReads β bs d w := by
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
    unfold Rules.choose chooseReads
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
    {place : Place} {a : Reading} {reads : List (Place × Bool)} {t : Term} {s : calendar.Date}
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
      · simp only [demandUntil, hh, fun h => hh (hx'.mpr h), ite_false]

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
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, hu, hv]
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
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, hu, hv]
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

theorem compare_left {op : Operator} {r s : calendar.Date} {w : Val} (ho : Comparison op)
    (h : ∀ d, w = .date d → holds op (compare (Calendar.instant r) (Calendar.instant d)) =
      holds op (compare (Calendar.instant s) (Calendar.instant d))) :
    applyBases op [.date r, w] = applyBases op [.date s, w] := by
  unfold Comparison at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  cases w with
  | date d =>
    have hd := h d rfl
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, base, ordered, compareVals, hd]
  | _ =>
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, applyPlain, base]

theorem compare_right {op : Operator} {r s : calendar.Date} {w : Val} (ho : Comparison op)
    (h : ∀ d, w = .date d → holds op (compare (Calendar.instant d) (Calendar.instant r)) =
      holds op (compare (Calendar.instant d) (Calendar.instant s))) :
    applyBases op [w, .date r] = applyBases op [w, .date s] := by
  unfold Comparison at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  cases w with
  | date d =>
    have hd := h d rfl
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, base, ordered, compareVals, hd]
  | _ =>
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      simp [applyBases, apply, approximates, applyDates, applyPlain, base]

theorem member_left {r s : calendar.Date} {w : Val}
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
      simp [applyBases, apply, approximates, applyDates, base, compareVals, h1, h2]
    · cases lo <;> cases hi <;>
        first
        | exact absurd ⟨_, _, rfl, rfl⟩ hd
        | simp [applyBases, apply, approximates, applyDates, base, compareVals]
  | _ => simp [applyBases, apply, approximates, applyDates, applyPlain, base]

end Lemma.Proofs.Constancy
