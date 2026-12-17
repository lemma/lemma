module
public import Proofs.Heap.NumericRecord
public import Proofs.Math.NumericBounds
public import Proofs.Heap.NumericCache

/-! Exact graph results and their rational enclosures refer to the same stored handles. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open Ir.NumericGraph

inductive BinaryBounds (a b : Bounds) : ir.syntax.Op → Bounds → Prop
  | add : BinaryBounds a b .Add ⟨a.lower + b.lower,a.upper + b.upper⟩
  | sub : BinaryBounds a b .Sub ⟨a.lower - b.upper,a.upper - b.lower⟩
  | mul {r : Bounds} (corners : ∀ l ∈ [a.lower,a.upper], ∀ u ∈ [b.lower,b.upper],
      r.enclose ((l * u : ℚ) : ℝ)) : BinaryBounds a b .Mul r
  | div {r : Bounds} (safe : 0 < b.lower ∨ b.upper < 0)
      (corners : ∀ l ∈ [a.lower,a.upper], ∀ u ∈ [b.lower,b.upper],
        r.enclose ((l / u : ℚ) : ℝ)) : BinaryBounds a b .Div r
  | pow {lo hi product lowExp highExp : Bounds} (pos : 0 < a.lower)
      (left : lo.enclose (Real.log a.lower)) (right : hi.enclose (Real.log a.upper))
      (corners : ∀ l ∈ [lo.lower,hi.upper], ∀ u ∈ [b.lower,b.upper],
        product.enclose ((l * u : ℚ) : ℝ))
      (low : lowExp.enclose (Real.exp product.lower))
      (high : highExp.enclose (Real.exp product.upper)) :
      BinaryBounds a b .Pow ⟨lowExp.lower,highExp.upper⟩

theorem BinaryBounds.sound {a b result : Bounds} {x y : ℝ} {op : ir.syntax.Op}
    (check : BinaryBounds a b op result) (ha : a.enclose x) (hb : b.enclose y) :
    ∃ z, binary (opIr op) x y = some z ∧ result.enclose z := by
  cases check with
  | add => exact ⟨_,rfl,Bounds.add_sound ha hb⟩
  | sub => exact ⟨_,rfl,Bounds.sub_sound ha hb⟩
  | mul corners => exact ⟨_,rfl,Bounds.mul_sound ha hb corners⟩
  | div safe corners =>
    obtain ⟨ne,bound⟩ := Bounds.div_sound ha hb safe corners
    exact ⟨_,by simp [opIr,binary,ne],bound⟩
  | pow pos left right corners low high =>
    obtain ⟨px,logx⟩ := Bounds.log_between ha pos left right
    have product := Bounds.mul_sound logx hb corners
    exact ⟨_,by simp [opIr,binary,px,Real.rpow_def_of_pos px],Bounds.exp_between product low high⟩

variable {program : List ir.program.Node} {heap : eval.heap.Heap}
  {s : eval.numeric.Graph} {g : Graph} {vs : List ℝ}
  {i j : Usize} {a b result : Bounds}

/-- Query admission funds the interval cache (two rational endpoints),
its index and every intermediate stack, including work discarded on failure. -/
theorem Stores.traversal_room (h : Stores program heap s g vs)
    {handle : Nat → Option Nat} (backed : Backed s heap handle)
    {P : Ir.Program} {A : Ir.Annotations} {N cells start : Nat} {width : Bytes.AddressWidth}
    (admission : P.queryRoom A N cells start ≤ width.roomLimit)
    (used : heap.cells.val.length ≤ start + Ir.Room.Hq P A N cells)
    {root k done w} (trace : Traversal.Prefix g root k done w) :
    width.fits done.card 128 ∧ width.fits done.card keyEntryBytes ∧
    width.fits (max 16 (4 * done.card)) slotBytes ∧ width.fits w.length 16 ∧
    k + w.length ≤ 1 + 3 * heap.cells.val.length := by
  have cap := (RoomCount.queryRoom_terms_for P A N cells start).1.trans admission
  have count := h.backed_count backed
  obtain ⟨finished,visits⟩ := trace.linear h.meaning
  cases width <;> simp only [Ir.Room.bCell,Bytes.AddressWidth.roomLimit,Bytes.AddressWidth.bits,
    Bytes.AddressWidth.fits,Bytes.AddressWidth.allocationLimit,keyEntryBytes,slotBytes] at * <;>
    omega

/-- The two phases share one machine-word stack. The low bit is the finish
flag. Decoding recovers both the node and the flag without truncation. -/
theorem Stores.stack_word (h : Stores program heap s g vs)
    {handle : Nat → Option Nat} (backed : Backed s heap handle)
    (width : Bytes.AddressWidth) (cells : width.fits heap.cells.val.length cellBytes)
    (machine : width.allocationLimit ≤ Usize.max)
    {root k done w} (trace : Traversal.Prefix g root k done w)
    {i : Nat} {finish : Bool} (live : (i,finish) ∈ w) :
    let word := 2 * i + (if finish then 1 else 0)
    word ≤ Usize.max ∧ word / 2 = i ∧ (word % 2 = 1 ↔ finish = true) := by
  have inside : ∀ (tasks : Traversal.Work) (known : Finset Nat),
      Traversal.Ready g known tasks → (i,finish) ∈ tasks → i < g.length := by
    intro tasks
    induction tasks with
    | nil => simp
    | cons t tasks ih =>
      intro known ready mem
      obtain ⟨j,phase⟩ := t
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        obtain ⟨_,pos,_⟩ := ready.1
        exact (List.getElem?_eq_some_iff.mp pos).choose
      · exact ih _ ready.2 tail
  have lt := inside w done (trace.ready h.meaning) live
  have count := h.backed_count backed
  simp only [Bytes.AddressWidth.fits,cellBytes] at cells
  cases finish <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    refine ⟨by omega, Nat.div_eq_of_lt_le (by omega) (by omega), ?_⟩ <;> simp [Nat.add_mod]

/-- Arithmetic on graph handles preserves the operands and the exact operation.
The returned handle certifies the enclosure available to the next decision. -/
theorem Stores.record_binary (h : Stores program heap s g vs) {op : ir.syntax.Op}
    (left : Enclosed vs i a) (right : Enclosed vs j b)
    (check : BinaryBounds a b op result) (room : g.length + 1 ≤ Usize.max) :
    s.record (.Binary op i j) ⦃ r => ∃ (gs : Graph) (ys : List ℝ),
      Stores program heap r.2 gs ys ∧ Enclosed ys r.1 result ∧
      ∀ x y, vs[i.val]? = some x → vs[j.val]? = some y →
        ys[i.val]? = some x ∧ ys[j.val]? = some y ∧
        ys[r.1.val]? = binary (opIr op) x y ⦄ := by
  obtain ⟨x,hx,ax⟩ := left
  obtain ⟨y,hy,by'⟩ := right
  obtain ⟨z,eq,rz⟩ := check.sound ax by'
  have val : (Node.binary (opIr op) i.val j.val).eval vs = some z := by
    simpa [Node.eval,hx,hy] using eq
  obtain ⟨⟨id,out⟩,call,gs,ys,stored,pos,alt⟩ := spec_imp_exists
    (h.record (.binary op i j) val room)
  rw [call,spec_ok]
  refine ⟨gs,ys,stored,⟨z,pos,rz⟩,?_⟩
  intro u v hu hv
  cases Option.some.inj (hx.symm.trans hu)
  cases Option.some.inj (hy.symm.trans hv)
  refine ⟨?_,?_,pos.trans eq.symm⟩
  · rcases alt with ⟨_,rfl,_⟩ | ⟨_,rfl⟩
    · exact hx
    · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose).trans hx
  · rcases alt with ⟨_,rfl,_⟩ | ⟨_,rfl⟩
    · exact hy
    · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).choose).trans hy

/-- A rational exponent keeps its signed numerator and reduced denominator.
For a negative base the numerator parity determines the sign of the result. -/
theorem Stores.record_power (h : Stores program heap s g vs) {x : ℝ} {q : ℚ}
    (base : vs[i.val]? = some x) (exponent : ValueRep program heap j.val (.num q))
    (fit : Ir.Fits q) (domain : x < 0 → ¬Even q.den)
    (magnitude : a.enclose |x|) (check : BinaryBounds a ⟨q,q⟩ .Pow result)
    (room : g.length + 1 ≤ Usize.max) :
    s.record (.Power i j) ⦃ r => ∃ (gs : Graph) (ys : List ℝ),
      Stores program heap r.2 gs ys ∧ ys[i.val]? = some x ∧
      ys[r.1.val]? = (Node.power i.val q).eval vs ∧
      Enclosed ys r.1 (if x < 0 ∧ ¬Even q.num then ⟨-result.upper,-result.lower⟩ else result) ⦄ := by
  obtain ⟨z,eq,rz⟩ := check.sound magnitude (show (Bounds.mk q q).enclose (q : ℝ) from ⟨le_rfl,le_rfl⟩)
  have pos : 0 < |x| := by
    by_contra hn
    simp [opIr,binary,hn] at eq
  have nz := abs_pos.mp pos
  simp [opIr,binary,pos] at eq
  subst z
  let y := if x < 0 then (-1 : ℝ) ^ q.num * |x| ^ (q : ℝ) else x ^ (q : ℝ)
  have valid : (Node.power i.val q).eval vs = some y := by
    have allowed : ¬(x < 0 ∧ Even q.den) := fun hp => domain hp.1 hp.2
    simp [Node.eval,base,fit,allowed,nz,y]
  obtain ⟨r,call,gs,ys,stored,atY,alt⟩ := spec_imp_exists
    (h.record (.power i j exponent) valid room)
  rw [call,spec_ok]
  refine ⟨gs,ys,stored,?_,atY.trans valid.symm,y,atY,?_⟩
  · rcases alt with ⟨_,rfl,_⟩ | ⟨_,rfl⟩
    · exact base
    · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp base).choose).trans base
  · by_cases neg : x < 0
    · by_cases even : Even q.num
      · simpa [y,neg,even,even.neg_one_zpow] using rz
      · have sign := (Int.not_even_iff_odd.mp even).neg_one_zpow (α := ℝ)
        rw [ite_eq_left (And.intro neg even)]
        simp only [y,neg,sign,↓reduceIte,neg_one_mul,Bounds.enclose,Rat.cast_neg]
        exact ⟨neg_le_neg rz.2,neg_le_neg rz.1⟩
    · simpa [y,neg,abs_of_nonneg (le_of_not_gt neg)] using rz

theorem Enclosed.compare_sound (left : Enclosed vs i a) (right : Enclosed vs j b)
    {o : Ordering} (decided : a.order b = .ok o) :
    ∀ x y, vs[i.val]? = some x → vs[j.val]? = some y → compare x y = o := by
  obtain ⟨x,hx,ax⟩ := left
  obtain ⟨y,hy,by'⟩ := right
  intro u v hu hv
  cases Option.some.inj (hx.symm.trans hu)
  cases Option.some.inj (hy.symm.trans hv)
  exact Bounds.order_sound ax by' decided

/-- A monotone operation needs only bounds at its endpoints. At a pole or
outside the real domain the corresponding certificate cannot be formed. -/
inductive UnaryBounds (a : Bounds) : ir.syntax.Op → Bounds → Prop
  | abs (r : Bounds) (left : r.enclose |(a.lower : ℝ)|) (right : r.enclose |(a.upper : ℝ)|)
      (zero : a.lower ≤ 0 → 0 ≤ a.upper → r.enclose 0) : UnaryBounds a .Abs r
  | log {lo hi : Bounds} (pos : 0 < a.lower) (left : lo.enclose (Real.log a.lower))
      (right : hi.enclose (Real.log a.upper)) : UnaryBounds a .Log ⟨lo.lower,hi.upper⟩
  | exp {lo hi : Bounds} (left : lo.enclose (Real.exp a.lower))
      (right : hi.enclose (Real.exp a.upper)) : UnaryBounds a .Exp ⟨lo.lower,hi.upper⟩
  | sqrt {lo hi : Bounds} (pos : 0 ≤ a.lower) (left : lo.enclose (Real.sqrt a.lower))
      (right : hi.enclose (Real.sqrt a.upper)) : UnaryBounds a .Sqrt ⟨lo.lower,hi.upper⟩
  | atan {lo hi : Bounds} (left : lo.enclose (Real.arctan a.lower))
      (right : hi.enclose (Real.arctan a.upper)) : UnaryBounds a .Atan ⟨lo.lower,hi.upper⟩
  | asin {lo hi : Bounds} (low : -1 ≤ a.lower) (high : a.upper ≤ 1)
      (left : lo.enclose (Real.arcsin a.lower)) (right : hi.enclose (Real.arcsin a.upper)) :
      UnaryBounds a .Asin ⟨lo.lower,hi.upper⟩
  | acos {lo hi : Bounds} (low : -1 ≤ a.lower) (high : a.upper ≤ 1)
      (left : lo.enclose (Real.arccos a.lower)) (right : hi.enclose (Real.arccos a.upper)) :
      UnaryBounds a .Acos ⟨hi.lower,lo.upper⟩
  | wave {op : ir.syntax.Op} {f : ℝ → ℝ} {start : Bounds}
      (kind : (op = .Sin ∧ f = Real.sin) ∨ (op = .Cos ∧ f = Real.cos))
      (first : start.enclose (f a.lower)) :
      UnaryBounds a op ⟨max (-1) (start.lower - (a.upper - a.lower)),
        min 1 (start.upper + (a.upper - a.lower))⟩
  | tan {s c r : Bounds} (sine : UnaryBounds a .Sin s) (cosine : UnaryBounds a .Cos c)
      (safe : 0 < c.lower ∨ c.upper < 0)
      (corners : ∀ l ∈ [s.lower,s.upper], ∀ u ∈ [c.lower,c.upper],
        r.enclose ((l / u : ℚ) : ℝ)) : UnaryBounds a .Tan r

theorem UnaryBounds.sound {x : ℝ} {op : ir.syntax.Op} (check : UnaryBounds a op result)
    (hx : a.enclose x) : ∃ z, unary (opIr op) x = some z ∧ result.enclose z := by
  have inside (low : -1 ≤ a.lower) (high : a.upper ≤ 1) : |x| ≤ 1 :=
    abs_le.mpr ⟨le_trans (by exact_mod_cast low) hx.1,hx.2.trans (by exact_mod_cast high)⟩
  induction check with
  | abs r left right zero =>
    refine ⟨|x|,rfl,?_,?_⟩
    · by_cases lo : a.lower ≤ 0
      · by_cases hi : 0 ≤ a.upper
        · exact (zero lo hi).1.trans (abs_nonneg x)
        · have u : (a.upper : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hi).le
          rw [abs_of_nonpos (hx.2.trans u)]
          exact right.1.trans (by rw [abs_of_nonpos u]; exact neg_le_neg hx.2)
      · have l : (0 : ℝ) ≤ a.lower := by exact_mod_cast (not_le.mp lo).le
        rw [abs_of_nonneg (l.trans hx.1)]
        exact left.1.trans (by rw [abs_of_nonneg l]; exact hx.1)
    · exact abs_le.mpr ⟨(abs_le.mp left.2).1.trans hx.1,hx.2.trans (abs_le.mp right.2).2⟩
  | log pos left right =>
    obtain ⟨px,enc⟩ := Bounds.log_between hx pos left right
    exact ⟨_,by simp [opIr,unary,px],enc⟩
  | exp left right => exact ⟨_,rfl,Bounds.exp_between hx left right⟩
  | sqrt pos left right =>
    have px : 0 ≤ x := le_trans (by exact_mod_cast pos) hx.1
    exact ⟨_,by simp [opIr,unary,not_lt.mpr px],Bounds.increasing hx Real.sqrt_monotone left right⟩
  | atan left right => exact ⟨_,rfl,Bounds.increasing hx Real.arctan_mono left right⟩
  | asin low high left right =>
    exact ⟨_,by simp [opIr,unary,inside low high],Bounds.increasing hx Real.monotone_arcsin left right⟩
  | acos low high left right =>
    exact ⟨_,by simp [opIr,unary,inside low high],Bounds.acos_between hx left right⟩
  | wave kind first =>
    rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,rfl,Bounds.wave hx (.inl rfl) first⟩
    · exact ⟨_,rfl,Bounds.wave hx (.inr rfl) first⟩
  | tan _ _ safe corners ihs ihc =>
    obtain ⟨s,hs,se⟩ := ihs
    obtain ⟨c,hc,ce⟩ := ihc
    simp only [opIr,unary,Option.some.injEq] at hs hc
    subst s
    subst c
    obtain ⟨ne,enc⟩ := Bounds.tangent se ce safe corners
    exact ⟨_,by simp [opIr,unary,ne],enc⟩

theorem Stores.record_unary (h : Stores program heap s g vs) {op : ir.syntax.Op}
    (input : Enclosed vs i a) (check : UnaryBounds a op result)
    (room : g.length + 1 ≤ Usize.max) :
    s.record (.Unary op i) ⦃ r => ∃ (gs : Graph) (ys : List ℝ),
      Stores program heap r.2 gs ys ∧ Enclosed ys r.1 result ∧
      ∀ x, vs[i.val]? = some x → ys[i.val]? = some x ∧
        ys[r.1.val]? = unary (opIr op) x ⦄ := by
  obtain ⟨x,hx,ax⟩ := input
  obtain ⟨z,eq,rz⟩ := check.sound ax
  have val : (Node.unary (opIr op) i.val).eval vs = some z := by
    simpa [Node.eval,hx] using eq
  obtain ⟨⟨id,out⟩,call,gs,ys,stored,pos,alt⟩ := spec_imp_exists
    (h.record (.unary op i) val room)
  rw [call,spec_ok]
  refine ⟨gs,ys,stored,⟨z,pos,rz⟩,?_⟩
  intro u hu
  cases Option.some.inj (hx.symm.trans hu)
  refine ⟨?_,pos.trans eq.symm⟩
  rcases alt with ⟨_,rfl,_⟩ | ⟨_,rfl⟩
  · exact hx
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).choose).trans hx

/-- An inverse hit needs neither an enclosure of the intermediate nor room
for another node. The exact operand can itself be an arbitrary expression. -/
theorem Stores.inverse_enclosed (h : Stores program heap s g vs) (op : ir.syntax.Op)
    (call : s.inverse op i = ok (some j)) (input : Enclosed vs j a)
    {x : ℝ} (pos : vs[i.val]? = some x) :
    s.record (.Unary op i) = ok (j,s) ∧ ∃ y, unary (opIr op) x = some y ∧ a.enclose y := by
  obtain ⟨y,hy,ay⟩ := input
  exact ⟨by simp [eval.numeric.Graph.record,call],y,(h.reuse op pos call).2.trans hy,ay⟩

/-- A result-local ordering may omit unrelated cells and reorder independent
branches. Every operand must have been emitted before its parent. -/
structure Export (src dst : Graph) (ids : List Nat) (f : Nat → Nat) : Prop where
  size : ids.length = dst.length
  unique : ids.Nodup
  position : ∀ j i, ids[j]? = some i → f i = j
  atNode : ∀ j i, ids[j]? = some i → ∃ n, src[i]? = some n ∧
    dst[j]? = some (relocate f n) ∧ ∀ k ∈ n.children, f k < j ∧ ids[f k]? = some k

theorem Export.empty (src : Graph) (f : Nat → Nat) : Export src [] [] f := by
  constructor <;> simp

private theorem relocate_same {f u : Nat → Nat} {n : Node}
    (same : ∀ i ∈ n.children, f i = u i) : relocate f n = relocate u n := by
  cases n <;> simp_all [Node.children,relocate]

/-- At each finishing event all children have a result-local position.
Updating the position map cannot alter an earlier node. -/
theorem Export.finish {src dst : Graph} {ids : List Nat} {f : Nat → Nat}
    (out : Export src dst ids f) (valid : Denotes src vs)
    {root k i w} {n : Node}
    (trace : Traversal.Prefix src root k ids.toFinset ((i,true) :: w))
    (node : src[i]? = some n) :
    Export src (dst ++ [relocate f n]) (ids ++ [i]) (Function.update f i dst.length) := by
  have fresh : i ∉ ids := by
    simpa using trace.active valid i (by simp [Traversal.pending])
  have unchanged (j t : Nat) (old : ids[j]? = some t) :
      Function.update f i dst.length t = f t := by
    have ne : t ≠ i := by
      intro eq
      subst t
      exact fresh (List.mem_iff_getElem?.mpr ⟨j,old⟩)
    exact Function.update_of_ne ne _ _
  have last : ∀ t ∈ n.children, f t < ids.length ∧ ids[f t]? = some t := by
    intro t mem
    have known : t ∈ ids := by simpa using trace.operands valid node t mem
    obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp known
    rw [out.position j t pos]
    exact ⟨(List.getElem?_eq_some_iff.mp pos).choose,pos⟩
  have index (j t : Nat) (pos : (ids ++ [i])[j]? = some t) :
      ids[j]? = some t ∨ (j = ids.length ∧ i = t) := by
    by_cases earlier : j < ids.length
    · exact .inl ((List.getElem?_append_left earlier).symm.trans pos)
    have lt := (List.getElem?_eq_some_iff.mp pos).choose
    simp only [List.length_append,List.length_singleton] at lt
    have eq : j = ids.length := by omega
    subst j
    exact .inr ⟨rfl,by simpa using pos⟩
  constructor
  · simp [out.size]
  · simp [List.nodup_append,out.unique]
    intro u mem eq
    exact fresh (eq ▸ mem)
  · intro j t pos
    rcases index j t pos with old | ⟨rfl,rfl⟩
    · rw [unchanged j t old,out.position j t old]
    · simp [out.size]
  · intro j t pos
    rcases index j t pos with old | ⟨rfl,rfl⟩
    · obtain ⟨m,atT,atJ,deps⟩ := out.atNode j t old
      have bound := (List.getElem?_eq_some_iff.mp atJ).choose
      refine ⟨m,atT,?_,?_⟩
      · rw [List.getElem?_append_left bound,← relocate_same
          (n := m) (f := f) (u := Function.update f i dst.length)
          (fun u hu => (unchanged _ _ (deps u hu).2).symm)]
        exact atJ
      · intro u hu
        obtain ⟨lt,atU⟩ := deps u hu
        rw [unchanged _ _ atU,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atU).choose]
        exact ⟨lt,atU⟩
    · refine ⟨n,node,?_,?_⟩
      · rw [out.size,← relocate_same (n := n) (f := f) (u := Function.update f i dst.length)
          (fun u hu => (unchanged _ _ (last u hu).2).symm)]
        simp
      · intro u hu
        obtain ⟨lt,atU⟩ := last u hu
        rw [unchanged _ _ atU,List.getElem?_append_left lt]
        exact ⟨lt,atU⟩

theorem Export.size_bound {src dst : Graph} {ids : List Nat} {f : Nat → Nat}
    (trace : Export src dst ids f) :
    dst.length ≤ src.length ∧ (dst.map (fun n => n.children.length)).sum ≤ 2 * src.length := by
  have sub : ids ⊆ List.range src.length := by
    intro i hi
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨n,pos,_⟩ := trace.atNode j i hj
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose
  have size := trace.unique.length_le_of_subset sub
  rw [trace.size,List.length_range] at size
  exact ⟨size,(edge_bound dst).trans (Nat.mul_le_mul_left _ size)⟩

/-- Reading an exported root recovers exactly the source value even if other
branches were evaluated earlier, or shared operands have multiple parents. -/
theorem Export.sound {src dst : Graph} {ids : List Nat} {f : Nat → Nat}
    (trace : Export src dst ids f) (valid : Denotes src vs) :
    ∃ ys, Denotes dst ys ∧ ∀ (j i : Nat), ids[j]? = some i → ys[j]? = vs[i]? := by
  have bound (i : Nat) (hi : i ∈ ids) : i < vs.length := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hi
    obtain ⟨n,pos,_⟩ := trace.atNode j i hj
    rw [valid.length]
    exact (List.getElem?_eq_some_iff.mp pos).choose
  let ys := ids.attach.map (fun i => vs[i.val]'(bound i.val i.property))
  have read (j i : Nat) (pos : ids[j]? = some i) : ys[j]? = vs[i]? := by
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp pos
    rw [List.getElem?_eq_getElem (by simp [ys,lt]),
      List.getElem?_eq_getElem (bound _ (List.getElem_mem lt))]
    simp [ys]
  refine ⟨ys,⟨by simp [ys,trace.size],?_⟩,read⟩
  intro j n pos
  have lt := (List.getElem?_eq_some_iff.mp pos).choose
  rw [← trace.size] at lt
  have hj := List.getElem?_eq_getElem lt
  obtain ⟨m,hm,atM,children⟩ := trace.atNode _ _ hj
  cases Option.some.inj (pos.symm.trans atM)
  rw [read _ _ hj]
  apply relocate_children valid hm
  intro k hk
  obtain ⟨before,whereAt⟩ := children k hk
  rw [List.getElem?_take,ite_eq_left before,read _ _ whereAt]

/-- The final write exports the requested magnitude with result-local
references. Earlier unrelated heap entries need no exported position. -/
theorem Export.root {src dst : Graph} {ids : List Nat} {f : Nat → Nat}
    (out : Export src dst ids f) (valid : Denotes src vs)
    {root k i : Nat} {n : Node}
    (trace : Traversal.Prefix src root k ids.toFinset [(i,true)])
    (node : src[i]? = some n) :
    ∃ ys, Denotes (dst ++ [relocate f n]) ys ∧ ys[dst.length]? = vs[root]? ∧
      dst.length + 1 ≤ src.length := by
  have final := out.finish valid trace node
  obtain ⟨ys,den,read⟩ := final.sound valid
  refine ⟨ys,den,read _ _ ?_,by simpa using final.size_bound.1⟩
  rw [← out.size,(trace.last_write valid (.inr rfl)).1]
  simp

def Exported (src : Graph) (vs : List ℝ) (root : Nat) : Prop :=
    ∃ (dst : Graph) (ys : List ℝ) (ids : List Nat) (f : Nat → Nat) (k : Nat),
      Export src dst ids f ∧ Traversal.Prefix src root k ids.toFinset [] ∧
      Denotes dst ys ∧ ys.getLast? = vs[root]? ∧ dst.length ≤ src.length ∧
      k ≤ 1 + 3 * src.length

/-- Start at a single graph handle and traverse only its operands.
Every successful finish determines the next local position. -/
theorem Export.complete {src : Graph} {root : Nat} (valid : Denotes src vs)
    (inside : root < src.length) :
    Exported src vs root := by
  suffices go : ∀ (fuel k : Nat) (ids : List Nat) (w : Traversal.Work)
      (dst : Graph) (f : Nat → Nat), 1 + 3 * src.length ≤ fuel + k →
      Traversal.Prefix src root k ids.toFinset w → w ≠ [] → Export src dst ids f →
      Exported src vs root by
    exact go _ 0 [] [(root,false)] [] id le_rfl (by simpa using Traversal.Prefix.start inside)
      (by simp) (Export.empty src id)
  intro fuel
  induction fuel with
  | zero =>
    intro k ids w dst f limit trace nonempty out
    have := (trace.linear valid).2
    have := List.length_pos_iff.mpr nonempty
    omega
  | succ fuel ih =>
    intro k ids w dst f limit trace nonempty out
    have remaining : 1 + 3 * src.length ≤ fuel + (k+1) := by omega
    obtain ⟨⟨i,finish⟩,rest,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    by_cases known : i ∈ ids.toFinset
    · refine ih _ _ _ _ _ remaining (.hit trace known) ?_ out
      rintro rfl
      exact (trace.last_write valid (.inl known)).2.2 known
    obtain ⟨n,node,_⟩ := (trace.ready valid).1
    cases finish with
    | false =>
      exact ih _ _ _ _ _ remaining (.visit trace known node) (by simp) out
    | true =>
      have next := out.finish valid trace node
      have advance : Traversal.Prefix src root (k+1) (ids ++ [i]).toFinset rest := by
        simpa [Finset.union_comm] using Traversal.Prefix.finish trace known
      by_cases endOfStack : rest = []
      · subst rest
        obtain ⟨ys,den,last,len⟩ := out.root valid trace node
        refine ⟨_,ys,_,_,_,next,advance,den,?_,by simpa using len,?_⟩
        · rw [List.getLast?_eq_getElem?,den.length]
          simpa using last
        · simpa using (advance.linear valid).2
      · exact ih _ _ _ _ _ remaining advance endOfStack next

theorem Export.exact {src : Graph} {root : Nat} (valid : Denotes src vs)
    (inside : root < src.length) :
    ∃ dst ys ids f, Export src dst ids f ∧ Denotes dst ys ∧ ys.getLast? = vs[root]? ∧
      (∀ i, i ∈ ids ↔ Traversal.Reachable src root i) ∧ dst.length ≤ src.length := by
  obtain ⟨dst,ys,ids,f,_,out,trace,den,last,len,_⟩ := Export.complete valid inside
  exact ⟨dst,ys,ids,f,out,den,last,fun i => by simpa using trace.exact valid i,len⟩

end Lemma.Link.NumericStorage
