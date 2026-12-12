module
public import Proofs.Query.QueryAStepUnit

/-! Bound a typed search by the product of the widths of its operand
positions. A branch not charged to a position must be unary. For a unit
these additional branches are precisely the dependent size reads. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.AbsStep Lemma.Link.QuerySearch Lemma.Link.QueryAStep

variable {c : Ctx} {π q : Place} {R : Place → ARec} {gs ps : List Place}
  {fs : List LFrame} {ws : List Outcome} {m : Mode} {d : Nat}

def ReadsLeft (c : Ctx) (π : Place) (fs : List LFrame) (d : Nat) : Prop :=
  ∀ M rs o, ExtOf (nodeEntries [] fs) M → Step c M π rs o → o.DimBounded →
    rs.countP (fun p => (Memo.ofEntries (nodeEntries [] fs) p).isNone) ≤ d

theorem readsLeft_child (left : ReadsLeft c π fs d)
    (need : stepRes c π (nodeEntries [] fs) = .need q) {i : Nat} (hi : i < ws.length) :
    ReadsLeft c π (fs ++ [⟨q,ws,i⟩]) (d-1) := by
  intro M rs o ext step dim
  have eq := nodeEntries_snoc [] fs (List.getElem?_eq_getElem hi) (q := q)
  rw [eq] at ext ⊢
  have before : ExtOf (nodeEntries [] fs) M := fun p v get => ext p v (ofEntries_append_some get)
  obtain ⟨mem,miss⟩ := need_read_of_extension before step dim need
  have bound := left M rs o before step dim
  have lt : rs.countP (fun p => (Memo.ofEntries (nodeEntries [] fs ++ [⟨q,ws[i],[]⟩]) p).isNone) <
      rs.countP (fun p => (Memo.ofEntries (nodeEntries [] fs) p).isNone) := by
    refine countP_lt (fun p _ h => ?_) ⟨q,mem,by simp [miss],?_⟩
    · simp only [Option.isNone_iff_eq_none] at h ⊢
      by_contra ne
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp ne
      have := ofEntries_le_append (nodeEntries [] fs) [⟨q,ws[i],[]⟩] p v hv
      rw [h] at this
      cases this
    · have get := ofEntries_snoc_new (l := nodeEntries [] fs) (e := ⟨q,ws[i],[]⟩) miss
      simp only at get
      simp [get]
  omega

theorem sumBelow_cap {g : Nat → Nat} {n cap : Nat} (bound : ∀ i < n, g i ≤ cap) :
    sumBelow g n ≤ n * cap :=
  (sumBelow_le_of_le (g' := fun _ => cap) bound).trans (sumBelow_le_mul (fun _ => le_rfl) _)

theorem product_positive (idx : List Nat) (v : Nat → Nat) :
    0 < (idx.map (fun i => 1 + v i)).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  omega

/-- Each child consumes at least one read of every completing extension.
Repeated positions can share a memo entry. Only the index paying for the
branch needs to be removed from the product. -/
theorem counted_subtree (v : Nat → Nat)
    (total : SearchTotal c π (SK c R gs m π) [])
    (width : ∀ pre p ys, Reach (SK c R gs m π) pre → SK c R gs m π pre = .branch p ys →
      ys.length ≤ 1 ∨ ∃ i, ps[i]? = some p ∧ ys.length ≤ 1 + v i)
    (idx : List Nat) (hr : Reach (SK c R gs m π) fs)
    (left : ReadsLeft c π fs d)
    (available : ∀ i p, ps[i]? = some p → Memo.ofEntries (nodeEntries [] fs) p = none → i ∈ idx)
    (h : Nat) :
    let b := (idx.map fun i => 1 + v i).prod
    leafCount (SK c R gs m π) fs h ≤ b ∧ tsize (SK c R gs m π) fs h ≤ (d+1) * b := by
  induction h generalizing idx fs d with
  | zero =>
    exact ⟨product_positive idx v,Nat.mul_pos (Nat.succ_pos d) (product_positive idx v)⟩
  | succ h ih =>
    let K := SK c R gs m π
    let B := fun l : List Nat => (l.map fun i => 1 + v i).prod
    have pos : 0 < B idx := product_positive idx v
    change leafCount K fs (h+1) ≤ B idx ∧ tsize K fs (h+1) ≤ (d+1) * B idx
    cases hk : K fs with
    | leaf =>
      rw [leafCount_leaf (by rw [hk]; trivial),tsize_leaf (by rw [hk]; trivial)]
      exact ⟨pos,Nat.mul_pos (Nat.succ_pos d) pos⟩
    | branch q ws =>
      obtain ⟨need,_,_,nonempty⟩ := kindOf_branch hk
      obtain ⟨M,rs,o,ext,step,dim⟩ := total fs hr
      obtain ⟨mem,miss⟩ := need_read_of_extension ext step dim need
      have pd : 0 < d := (List.countP_pos_iff.mpr ⟨q,mem,by simp [miss]⟩).trans_le
        (left M rs o ext step dim)
      have next : ∃ rest, ws.length * B rest ≤ B idx ∧
          ∀ j p, ps[j]? = some p → Memo.ofEntries (nodeEntries [] fs) p = none →
            p ≠ q → j ∈ rest := by
        rcases width fs q ws hr hk with one | ⟨i,atQ,le⟩
        · exact ⟨idx,by simpa using Nat.mul_le_mul_right (B idx) one,fun j p a b _ => available j p a b⟩
        have perm := ((List.perm_cons_erase (available i q atQ miss)).map (fun i => 1 + v i)).prod_eq
        refine ⟨idx.erase i,?_,?_⟩
        · unfold B
          rw [perm,List.map_cons,List.prod_cons]
          exact Nat.mul_le_mul_right _ le
        intro j p atP missing diff
        exact (List.mem_erase_of_ne (by rintro rfl; exact diff (Option.some.inj (atP.symm.trans atQ)))).mpr
          (available j p atP missing)
      obtain ⟨rest,pay,keep⟩ := next
      have child (i : Nat) (hi : i < ws.length) :
          leafCount K (fs ++ [⟨q,ws,i⟩]) h ≤ B rest ∧
          tsize K (fs ++ [⟨q,ws,i⟩]) h ≤ d * B rest := by
        have aux := ih rest (reach_snoc hr hk hi) (readsLeft_child left need hi)
        rw [Nat.sub_add_cancel pd] at aux
        apply aux
        intro j p atP missing
        rw [nodeEntries_snoc [] fs (List.getElem?_eq_getElem hi)] at missing
        refine keep j p atP ?_ ?_
        · by_contra ne
          obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ne
          have := ofEntries_le_append (nodeEntries [] fs) [⟨q,ws[i],[]⟩] p x hx
          rw [missing] at this
          cases this
        · rintro rfl
          have := ofEntries_snoc_new (l := nodeEntries [] fs) (e := ⟨p,ws[i],[]⟩) miss
          simp only at this
          rw [missing] at this
          cases this
      simp only [leafCount,tsize,hk]
      refine ⟨(sumBelow_cap fun i hi => (child i hi).1).trans pay,?_⟩
      have count := sumBelow_cap (n := ws.length) (fun i hi => (child i hi).2)
      rw [Nat.mul_left_comm] at count
      have bound := count.trans (Nat.mul_le_mul_left d pay)
      rw [Nat.succ_mul]
      omega

end Lemma.Link.QueryTop
