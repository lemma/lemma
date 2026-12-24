module
public import Proofs.Admission.Decide
public import Proofs.Admission.Numbers
public import Proofs.Admission.Index

/-! The checks of numbers and of nodes decide the clauses of `Stored.Node.Fields`, but for the gcd
of a large number, which needs the host. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution ControlFlow

theorem limbsValue_nat (xs : List U32) : Stored.limbsValue (xs.map (·.val)) = nat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Stored.limbsValue at ih ⊢
    simp only [List.map_cons,List.foldr_cons,ih,nat]
    rfl

theorem trimmed_noZero (xs : List U32) : Stored.Trimmed (xs.map (·.val)) ↔ NoZero xs := by
  unfold Stored.Trimmed NoZero
  by_cases empty : xs = []
  · simp [empty]
  · simp [empty,List.getLast_map]

/-- The last limb of a number tells how many bits the number has. -/
theorem top_limb_iff {xs : List U32} {i : Nat} (last : xs.length = i + 1) (k : Nat) :
    nat xs < 2 ^ (32 * i + k) ↔ limbAt xs i < 2 ^ k := by
  have val := nat_take_succ xs i
  rw [← last,List.take_length] at val
  have rem := nat_lt (xs.take i)
  rw [List.length_take,min_eq_left (by omega)] at rem
  have power : (2 : Nat) ^ (32 * i + k) = base ^ i * 2 ^ k := by
    rw [pow_add,pow_mul,show 2 ^ 32 = base from rfl]
  rw [val,power]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left _ _) h) (Nat.zero_le _)
  · intro small
    calc
      _ < base ^ i + base ^ i * limbAt xs i := by omega
      _ = base ^ i * (limbAt xs i + 1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ small

private theorem fits_bits {limit : Nat} (pos : 0 < limit) (n : Nat) :
    Nat.size n < 32 * limit ↔ n < 2 ^ (32 * (limit - 1) + 31) := by
  rw [← Nat.size_le]; omega

private theorem fits_short {limit : Nat} {xs : List U32} (short : xs.length < limit) :
    Nat.size (nat xs) < 32 * limit := by
  rw [fits_bits (by omega)]
  refine lt_of_lt_of_le (nat_lt _) ?_
  rw [show base = 2 ^ 32 from rfl,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem fits_exact {limit i : Nat} {xs : List U32} (last : xs.length = i + 1)
    (count : xs.length = limit) :
    Nat.size (nat xs) < 32 * limit ↔ limbAt xs i < 2 ^ 31 := by
  rw [fits_bits (by omega),show limit - 1 = i by omega,top_limb_iff last]

private theorem fits_long {limit i : Nat} {xs : List U32} (trim : NoZero xs)
    (last : xs.length = i + 1) (count : limit < xs.length) (pos : 0 < limit) :
    ¬ Nat.size (nat xs) < 32 * limit := by
  rw [fits_bits pos]
  intro small
  have lt : i < xs.length := by omega
  have top : nat xs < 2 ^ (32 * i + 0) :=
    lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
  rw [top_limb_iff last,limbAt_of_lt lt] at top
  have ne : xs ≠ [] := by intro h; simp [h] at last
  apply trim ne
  rw [List.getLast_eq_getElem]
  have same : xs.length - 1 = i := by omega
  simp only [same]
  omega

theorem fits_decides {xs : Slice U32} (trim : NoZero xs.val) :
    Decides (plan.admission.fits xs) (Nat.size (nat xs.val) < 32 * nameLimit) := by
  have positive : 0 < nameLimit := by decide
  have bound : xs.val.length ≤ Usize.max := by scalar_tac
  have len : xs.len.val = xs.val.length := by simp
  simp only [plan.admission.fits,input_named,bind_ok,len,lift]
  split
  · rename_i named
    exact Decides.yes.iff (iff_of_true trivial (fits_short (of_decide_eq_true named)))
  · rename_i large
    have large : ¬ xs.val.length < nameLimit := by simpa using large
    obtain ⟨i,sub,hi⟩ := usize_sub_ok (x := xs.len) (y := 1#usize) (by
      unfold nameLimit at large; scalar_tac)
    have last : xs.val.length = i.val + 1 := by unfold nameLimit at large; scalar_tac
    have lt : i.val < xs.val.length := by omega
    have get : Slice.index_usize xs i = ok xs.val[i.val] :=
      slice_index_ok (List.getElem?_eq_getElem lt)
    have cast : (UScalar.cast .U64 xs.len).val = xs.val.length := by
      rw [UScalar.cast_val_eq,len]
      apply Nat.mod_eq_of_lt
      rcases Usize.bounds_eq with h | h <;> rw [h] at bound <;>
        simp [U32.max_eq,U64.max_eq] at bound <;> simpa using show xs.val.length < 2^64 by omega
    split
    · rename_i eq
      have count : xs.val.length = nameLimit := by
        rw [← cast,eq]; rfl
      simp only [sub,get,bind_ok]
      refine (Decides.decided _).iff ?_
      rw [fits_exact last count,limbAt_of_lt lt]
      exact Iff.rfl
    · rename_i ne
      have count : nameLimit < xs.val.length := by
        have : xs.val.length ≠ nameLimit := by
          intro eq
          apply ne
          apply UScalar.eq_of_val_eq
          rw [cast,eq]; rfl
        omega
      exact Decides.no.iff (iff_of_false id (fits_long trim last count positive))

theorem trimmed_decides (a : math.naturals.Natural) :
    Decides (math.naturals.is_trimmed a) (Natural.Wf a) := by
  unfold math.naturals.is_trimmed
  obtain ⟨b,empty,hb⟩ := spec_imp_exists (alloc.vec.Vec.is_empty.spec a.limbs)
  rw [empty,bind_ok]
  split
  · refine Decides.yes.iff ?_
    simp only [true_iff]
    intro h
    simp_all
  · have ne : a.limbs.val ≠ [] := by simp_all
    have length := List.length_pos_of_ne_nil ne
    obtain ⟨i,sub,hi⟩ := usize_sub_ok (x := a.limbs.len) (y := 1#usize) (by scalar_tac)
    have pos : i.val = a.limbs.val.length - 1 := by scalar_tac
    have lt : i.val < a.limbs.val.length := by omega
    simp only [sub,bind_ok,vec_index_ok (List.getElem?_eq_getElem lt)]
    refine ⟨_,rfl,?_⟩
    unfold Natural.Wf NoZero
    simp only [List.getLast_eq_getElem,← pos,bne_iff_ne,ne_eq]
    constructor
    · intro h _ zero
      exact h (by scalar_tac)
    · intro h zero
      exact h ne (by simp [zero])

theorem zero_decides {a : math.naturals.Natural} (wf : Natural.Wf a) :
    Decides (math.naturals.is_zero a) (Natural.value a = 0) :=
  spec_imp_exists (is_zero_spec wf)

/-- Every natural number that has no limbs is zero, also one that is not trimmed: `is_zero` reads
the limbs only. -/
theorem zero_reads (a : math.naturals.Natural) :
    Decides (math.naturals.is_zero a) (a.limbs.val = []) := by
  unfold math.naturals.is_zero
  obtain ⟨b,empty,hb⟩ := spec_imp_exists (alloc.vec.Vec.is_empty.spec a.limbs)
  exact ⟨b,empty,by simp [hb]⟩

theorem large_decides {a : math.rationals.Parts} (hn : Natural.Wf a.numerator)
    (hd : Natural.Wf a.denominator) :
    Decides (math.rationals.is_large a)
      (¬ (Natural.value a.numerator < 2 ^ 127 ∧ Natural.value a.denominator < 2 ^ 127)) := by
  obtain ⟨b,run,is⟩ := (Decides.and (spec_imp_exists (below_top_spec hn)) fun _ =>
    spec_imp_exists (below_top_spec hd))
  unfold math.rationals.is_large
  refine ⟨!b,?_,?_⟩
  · obtain ⟨c,first,_⟩ := spec_imp_exists (below_top_spec hn)
    rw [first,bind_ok] at run ⊢
    cases c with
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok] at run ⊢
      cases ok_injective run
      rfl
    | true =>
      simp only [ite_true] at run ⊢
      rw [run,bind_ok]
      cases b <;> rfl
  · rw [← is]
    cases b <;> simp

/-- The clause of a number but for the gcd of the parts of a large one. -/
def numberShape : math.rationals.Rational → Prop
  | .Small x => (storedNumber (.Small x)).Canonical
  | .Large a =>
    Natural.value a.denominator ≠ 0 ∧ Natural.Wf a.numerator ∧ Natural.Wf a.denominator ∧
    ¬ (a.negative = true ∧ Natural.value a.numerator = 0) ∧
    ¬ (Natural.value a.numerator < 2 ^ 127 ∧ Natural.value a.denominator < 2 ^ 127) ∧
    Nat.size (Natural.value a.numerator) < 32 * nameLimit ∧
    Nat.size (Natural.value a.denominator) < 32 * nameLimit

theorem canonical_large (a : math.rationals.Parts) :
    (storedNumber (.Large a)).Canonical ↔ numberShape (.Large a) ∧
      Nat.gcd (Natural.value a.numerator) (Natural.value a.denominator) = 1 := by
  simp only [storedNumber,Stored.Number.Canonical,limbsValue_nat,trimmed_noZero,numberShape,
    Natural.value,Natural.Wf,and_assoc]

theorem small_decides (x : math.rationals.Small) :
    Decides (math.rationals.is_small_exact x) (storedNumber (.Small x)).Canonical := by
  simp only [storedNumber,Stored.Number.Canonical]
  unfold math.rationals.is_small_exact
  split
  · rename_i pos
    have pos : 0 < x.denominator.val := by scalar_tac
    obtain ⟨least,sub,eq⟩ := spec_imp_exists (IScalar.sub_spec
      (x := (-170141183460469231731687303715884105727)#i128) (y := 1#i128) (by scalar_tac)
      (by scalar_tac))
    rw [sub,bind_ok]
    split
    · rename_i above
      have above : -(2 ^ 127 : Int) < x.numerator.val := by scalar_tac
      have num : x.numerator.val.natAbs < smallBound := by rw [smallBound_eq]; scalar_tac
      obtain ⟨i,mag,hi⟩ := spec_imp_exists (magnitude_of_spec x.numerator num)
      obtain ⟨n,first,hn⟩ := spec_imp_exists (wide_from_u128_spec i)
      obtain ⟨d,second,hd⟩ := spec_imp_exists
        (wide_from_u128_spec (IScalar.hcast .U128 x.denominator))
      obtain ⟨g,common,hg⟩ := spec_imp_exists (wide_gcd_spec n d)
      simp only [mag,first,second,common,bind_ok,lift]
      have test : Decides (math.wide.is_one g) (Wide.value g = 1) :=
        spec_imp_exists (wide_is_one_spec g)
      refine test.iff ?_
      have cast := hcast_u128 x.denominator (by omega)
      have val : (IScalar.hcast .U128 x.denominator).val = x.denominator.val.natAbs := by omega
      rw [hg,hn,hi,hd,val]
      exact ⟨fun h => ⟨pos,above,h⟩,fun h => h.2.2⟩
    · refine Decides.no.iff ?_
      simp only [false_iff]
      rintro ⟨_,above,_⟩
      scalar_tac
  · refine Decides.no.iff ?_
    simp only [false_iff]
    rintro ⟨pos,_⟩
    scalar_tac

theorem number_decides (r : math.rationals.Rational) :
    Decides (plan.admission.number r) (numberShape r) := by
  cases r with
  | Small x => exact small_decides x
  | Large a =>
    unfold plan.admission.number numberShape
    obtain ⟨b,zero,isZero⟩ := zero_reads a.denominator
    simp only [zero,bind_ok]
    cases b with
    | true =>
      refine Decides.no.iff ?_
      simp only [false_iff]
      intro h
      apply h.1
      rw [Natural.value,isZero.mp rfl]
      rfl
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have some : a.denominator.limbs.val ≠ [] := fun h => by simpa using isZero.mpr h
      refine ((trimmed_decides a.numerator).and
        (q := Natural.Wf a.denominator ∧ Natural.value a.denominator ≠ 0 ∧
          ¬ (a.negative = true ∧ Natural.value a.numerator = 0) ∧
          ¬ (Natural.value a.numerator < 2 ^ 127 ∧ Natural.value a.denominator < 2 ^ 127) ∧
          Nat.size (Natural.value a.numerator) < 32 * nameLimit ∧
          Nat.size (Natural.value a.denominator) < 32 * nameLimit)
        fun hn => (trimmed_decides a.denominator).and fun hd => ?_).iff (by tauto)
      have nonzero : Natural.value a.denominator ≠ 0 := by
        rw [Natural.value,ne_eq,← hd.eq_nil]; exact some
      have rest : Decides (do
          let b ← math.rationals.is_large a
          if b then (do
            let b ← plan.admission.fits (alloc.vec.Vec.deref a.numerator.limbs)
            if b then plan.admission.fits (alloc.vec.Vec.deref a.denominator.limbs)
            else ok false)
          else ok false) _ :=
        (large_decides hn hd).and fun _ =>
          (fits_decides (xs := alloc.vec.Vec.deref a.numerator.limbs) (by rw [deref_val]; exact hn)).and
          fun _ => fits_decides (xs := alloc.vec.Vec.deref a.denominator.limbs)
            (by rw [deref_val]; exact hd)
      simp only [deref_val] at rest
      split
      · rename_i neg
        obtain ⟨c,sign,isSign⟩ := zero_decides hn
        simp only [sign,bind_ok]
        cases c with
        | true =>
          refine Decides.no.iff ?_
          simp only [false_iff]
          intro h
          exact h.2.1 ⟨neg,isSign.mp rfl⟩
        | false =>
          have positive : Natural.value a.numerator ≠ 0 := fun h => by simpa using isSign.mpr h
          simp only [Bool.false_eq_true,ite_false]
          refine rest.iff ?_
          simp only [Natural.value] at nonzero positive ⊢
          tauto
      · rename_i plain
        refine rest.iff ?_
        simp only [Natural.value] at nonzero ⊢
        tauto

/-- The clause of a node but for the gcd of a large number. -/
def nodeShape (n : ir.program.Node) : Prop :=
  (storedNode n).parts.length < nameLimit ∧
  match n with
  | .Number r => numberShape r
  | _ => (storedNode n).Names

theorem arguments_decide (args : alloc.vec.Vec ir.program.Argument) (b : Bool) :
    Decides (plan.admission.valid_node_loop0 args 0#usize b)
      (b = true ∧ ∀ x ∈ args.val, x.label.val < nameLimit) := by
  unfold plan.admission.valid_node_loop0
  refine elements_decide args Prod.mk (fun (i,b) => plan.admission.valid_node_loop0.body args i b)
    _ (fun _ => rfl) ?_ ?_ b
  · intro i le
    have stop : ¬ i < args.len := by scalar_tac
    simp [plan.admission.valid_node_loop0.body,stop]
  · intro i lt
    have more : i < args.len := by scalar_tac
    refine ⟨_,named_decides args.val[i.val].label,?_⟩
    simp only [plan.admission.valid_node_loop0.body,ite_true,more,bind_ok,
      vec_index_ok (List.getElem?_eq_getElem lt)]
    rfl

theorem unit_factors_decide (fs : alloc.vec.Vec ir.program.Factor) (b : Bool) :
    Decides (plan.admission.valid_node_loop1 fs 0#usize b)
      (b = true ∧ ∀ x ∈ fs.val, x.measure.val < nameLimit ∧ x.unit.val < nameLimit ∧
        Exponent x.exponent.val) := by
  unfold plan.admission.valid_node_loop1
  refine elements_decide fs Prod.mk (fun (i,b) => plan.admission.valid_node_loop1.body fs i b)
    _ (fun _ => rfl) ?_ ?_ b
  · intro i le
    have stop : ¬ i < fs.len := by scalar_tac
    simp [plan.admission.valid_node_loop1.body,stop]
  · intro i lt
    have more : i < fs.len := by scalar_tac
    refine ⟨_,(named_decides fs.val[i.val].measure).and fun _ =>
      (named_decides fs.val[i.val].unit).and fun _ => exponent_decides fs.val[i.val].exponent,?_⟩
    simp only [plan.admission.valid_node_loop1.body,ite_true,more,bind_ok,Std.bind_assoc,
      vec_index_ok (List.getElem?_eq_getElem lt)]
    rfl

theorem branch_parts (bs : List ir.program.Branch) :
    ((bs.map fun b => (b.condition.val,b.value.val)).flatMap fun b => [b.1,b.2]).length =
      2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,
      List.length_nil]
    omega

private theorem most (n : Usize) : n ≤ nodeLimitWord ↔ n.val < nameLimit := by
  have max := nodeLimitWord_val
  have positive : 0 < nameLimit := by decide
  constructor <;> intro h <;> scalar_tac

theorem node_decides (n : ir.program.Node) :
    Decides (plan.admission.valid_node n nodeLimitWord) (nodeShape n) := by
  have max := nodeLimitWord_val
  have few : 2 < nameLimit := by decide
  have one : 1 < nameLimit := by decide
  have positive : 0 < nameLimit := by decide
  unfold plan.admission.valid_node nodeShape
  cases n
  case Number q =>
    exact (number_decides q).iff (by simp [storedNode,Stored.Node.parts,positive])
  case Text s =>
    exact (named_decides _).iff (by simp [storedNode,Stored.Node.parts,Stored.Node.Names,positive])
  case Given l f =>
    refine (named_decides l).iff ?_
    cases f <;> simp [storedNode,Stored.Node.parts,Stored.Node.Names,positive,one]
  case «Name» l =>
    exact (named_decides l).iff
      (by simp [storedNode,Stored.Node.parts,Stored.Node.Names,positive])
  case Binder l =>
    exact (named_decides l).iff
      (by simp [storedNode,Stored.Node.parts,Stored.Node.Names,positive])
  case Project e l ds t =>
    exact ((named_decides l).and fun _ => (ids_decides (alloc.vec.Vec.deref ds)).and
      fun _ => ty_decides t).iff
      (by simp [storedNode,Stored.Node.parts,Stored.Node.Names,one,ids])
  case Apply d f args =>
    obtain ⟨b,run,is⟩ : Decides (if args.len ≤ nodeLimitWord then (do
        let b ← eval.request.named d
        if b then eval.request.named f else ok false) else ok false)
        (args.val.length < nameLimit ∧ d.val < nameLimit ∧ f.val < nameLimit) := by
      split
      · rename_i le
        rw [most] at le
        exact ((named_decides d).and fun _ => named_decides f).iff
          (by simp only [alloc.vec.Vec.len_val] at le; tauto)
      · rename_i gt
        rw [most] at gt
        exact Decides.no.iff (by simp only [alloc.vec.Vec.len_val] at gt; tauto)
    simp only [run,bind_ok]
    refine (arguments_decide args b).iff ?_
    rw [is]
    simp only [storedNode,Stored.Node.parts,Stored.Node.Names,List.length_map,List.mem_map,
      forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,and_assoc]
  case Unit fs =>
    refine (unit_factors_decide fs _).iff ?_
    simp only [decide_eq_true_eq,most,storedNode,Stored.Node.parts,Stored.Node.Names,
      List.length_map,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
      alloc.vec.Vec.len_val]
  case Choose d bs t =>
    obtain ⟨half,hhalf,hv⟩ := UScalar.div_spec nodeLimitWord (y := 2#usize) (by simp)
    obtain ⟨rem,hrem,rv⟩ := usize_rem_ok (x := nodeLimitWord) (y := 2#usize) (by simp)
    obtain ⟨sum,add,sv⟩ := usize_add_ok (x := half) (y := rem) (by scalar_tac)
    simp only [hhalf,hrem,add,bind_ok]
    have count : bs.len < sum ↔ 2 * bs.val.length + 1 < nameLimit := by
      unfold nameLimit at max ⊢
      constructor <;> intro h <;> scalar_tac
    simp only [storedNode,Stored.Node.parts,Stored.Node.Names,List.length_cons,branch_parts]
    split
    · rename_i lt
      exact (ty_decides t).iff (by have := count.mp lt; tauto)
    · rename_i ge
      exact Decides.no.iff (by have := mt count.mpr ge; tauto)
  case Violate g args t =>
    simp only [storedNode,Stored.Node.parts,Stored.Node.Names,ids,List.length_map]
    split
    · rename_i le
      rw [most] at le
      exact ((named_decides g).and fun _ => ty_decides t).iff
        (by simp only [alloc.vec.Vec.len_val] at le; tauto)
    · rename_i gt
      rw [most] at gt
      exact Decides.no.iff (by simp only [alloc.vec.Vec.len_val] at gt; tauto)
  case List items e =>
    simp only [storedNode,Stored.Node.parts,Stored.Node.Names,ids,List.length_map]
    split
    · rename_i le
      rw [most] at le
      exact (element_decides e).iff (by simp only [alloc.vec.Vec.len_val] at le; tauto)
    · rename_i gt
      rw [most] at gt
      exact Decides.no.iff (by simp only [alloc.vec.Vec.len_val] at gt; tauto)
  case Sum x y e =>
    exact (element_decides e).iff
      (by simp [storedNode,Stored.Node.parts,Stored.Node.Names,few])
  case Lookup t ks =>
    refine (Decides.decided _).iff ?_
    simp only [storedNode,Stored.Node.parts,Stored.Node.Names,ids,List.length_cons,
      List.length_map,and_true]
    constructor <;> intro h <;> scalar_tac
  case SizeOf x y =>
    exact Decides.no.iff (by simp [storedNode,Stored.Node.Names])
  case Prim op args | And args | Or args =>
    refine (Decides.decided _).iff ?_
    rw [most]
    simp [storedNode,Stored.Node.parts,Stored.Node.Names,ids]
  all_goals
    exact Decides.yes.iff
      (by simp [storedNode,Stored.Node.parts,Stored.Node.Names,few,one,positive])

/-- The fields of a node are its shape and, for a large number, parts without a common divisor. -/
theorem fields_iff (n : ir.program.Node) :
    (storedNode n).Fields ↔ nodeShape n ∧ ∀ a, n = .Number (.Large a) →
      Nat.gcd (Natural.value a.numerator) (Natural.value a.denominator) = 1 := by
  unfold Stored.Node.Fields nodeShape
  cases n
  case Number r =>
    cases r with
    | Small x => simp [storedNode,Stored.Node.Names,numberShape]
    | Large a =>
      simp only [storedNode,Stored.Node.Names,canonical_large,and_assoc,
        ir.program.Node.Number.injEq,math.rationals.Rational.Large.injEq,forall_eq']
  all_goals simp

end Lemma.Link.Admission
