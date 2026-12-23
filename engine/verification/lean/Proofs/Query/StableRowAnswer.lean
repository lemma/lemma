module
public import Proofs.Query.StableRowPlaces
public import Proofs.QueryPinned
public import Proofs.TypeSound.Main4

@[expose] public section
namespace Lemma.Ir.RowFork

open Classical Lemma.Link

def absent (n : Nat) : Outcome := (context n).raise (frame n 0) .present
def emptyHead (n : Nat) : Outcome := (context n).raise (frame n 2) .listNotEmpty

/-- The expected contents of the total memo. The order here matches
the enumeration of the nine places, independent of evaluation order. -/
def entries (n : Nat) : List Entry :=
  [⟨⟨frame n 0,guard.expr⟩,absent n,[]⟩,
   ⟨⟨frame n 1,(rows n).expr⟩,.val (.list []),[⟨frame n 1,.list [] (.inst {n})⟩]⟩,
   ⟨⟨frame n 1,.list [] (.inst {n})⟩,.val (.list []),[]⟩,
   ⟨place n,absent n,[⟨frame n 2,.name 0⟩]⟩,
   ⟨⟨frame n 2,field n⟩,emptyHead n,[⟨frame n 2,.first (.name 1)⟩]⟩,
   ⟨⟨frame n 2,.first (.name 1)⟩,emptyHead n,[⟨frame n 2,.name 1⟩]⟩,
   ⟨⟨frame n 2,.name 1⟩,.val (.list []),[⟨frame n 1,(rows n).expr⟩]⟩,
   ⟨⟨frame n 2,.name 0⟩,absent n,[⟨frame n 0,guard.expr⟩]⟩,
   ⟨⟨frame n 2,.boolean true⟩,.val (.bool true),[]⟩]

variable {n : Nat} {e : Entry} {π : Place} {es : List Entry}

theorem places_eq (n : Nat) : (entries n).map (·.place) = slots n := rfl

theorem distinct (n : Nat) : ((entries n).map (·.place)).Nodup := by
  rw [places_eq]
  simp [slots,place,field,choice,rows,guard,result]

theorem lookup (mem : e ∈ entries n) :
    Memo.ofEntries (entries n) e.place = some e.outcome :=
  Memo.ofEntries_of_mem (distinct n) mem

theorem recorded (mem : e ∈ entries n) :
    Step (context n) (Memo.ofEntries (entries n)) e.place e.reads e.outcome := by
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .givenPresent rfl rfl
  · exact .givenFallback rfl rfl (lookup (n := n)
      (e := ⟨⟨frame n 1,.list [] (.inst {n})⟩,.val (.list []),[]⟩) (by simp [entries]))
  · exact .list
  · exact .choose (.other (lookup (n := n)
      (e := ⟨⟨frame n 2,.name 0⟩,absent n,[⟨frame n 0,guard.expr⟩]⟩) (by simp [entries]))
      (by simp [Outcome.NoValue,absent,Ctx.raise]))
  · exact .projectNone (lookup (n := n)
      (e := ⟨⟨frame n 2,.first (.name 1)⟩,emptyHead n,[⟨frame n 2,.name 1⟩]⟩) (by simp [entries]))
      (by simp [Outcome.NoValue,emptyHead,Ctx.raise])
  · exact .firstEmpty (v := .list []) (lookup (n := n)
      (e := ⟨⟨frame n 2,.name 1⟩,.val (.list []),[⟨frame n 1,(rows n).expr⟩]⟩) (by simp [entries])) rfl
  · exact .name (m := rows n) (root_at n) rfl (lookup (n := n)
      (e := ⟨⟨frame n 1,(rows n).expr⟩,.val (.list []),[⟨frame n 1,.list [] (.inst {n})⟩]⟩)
      (by simp [entries]))
  · exact .name (m := guard) (root_at n) rfl (lookup (n := n)
      (e := ⟨⟨frame n 0,guard.expr⟩,absent n,[]⟩) (by simp [entries]))
  · exact .boolean

theorem answer_at (h : IsAnswer (context n) es) :
    ∀ (i : Nat) e, es[i]? = some e → ∀ f ∈ entries n, e.place = f.place → e = f := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he f hf eq
    have agree : (Memo.ofEntries (es.take i)).Agree (Memo.ofEntries (entries n)) := by
      intro p o o' ho ho'
      obtain ⟨j,a,hj,ha,rfl,rfl⟩ := Memo.ofEntries_take ho
      obtain ⟨b,hb,hp⟩ := List.mem_map.mp (mem_of_ofEntries ho')
      obtain rfl := ih j hj a ha b hb hp.symm
      exact Option.some.inj ((lookup hb).symm.trans ho')
    have step := h.2 i e he
    rw [eq] at step
    obtain ⟨rs,out⟩ := Step.det agree step (recorded hf)
    cases e
    cases f
    cases eq
    cases rs
    cases out
    rfl

theorem slot_record (h : π ∈ slots n) : ∃ f ∈ entries n, f.place = π :=
  List.mem_map.mp ((places_eq n).symm ▸ h)

theorem entry_bounds (h : e ∈ entries n) :
    (e.outcome = absent n ∨ e.outcome = emptyHead n ∨ e.outcome = .val (.list []) ∨
      e.outcome = .val (.bool true)) ∧ e.reads.length ≤ 1 ∧ ∀ r ∈ e.reads, r ∈ slots n := by
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slots]

theorem same_record (h : IsAnswer (context n) es) (he : e ∈ es) (hf : e.place ∈ slots n) :
    e ∈ entries n := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨f,hm,hp⟩ := slot_record hf
  exact (answer_at h i e hi f hm hp.symm).symm ▸ hm

theorem agree (h : IsAnswer (context n) es) :
    (Memo.ofEntries es).Agree (Memo.ofEntries (entries n)) := by
  intro p o o' ho ho'
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (mem_of_ofEntries ho)
  have he' := same_record h he (by rw [← places_eq]; exact mem_of_ofEntries ho')
  exact Option.some.inj (ho.symm.trans ((Memo.ofEntries_of_mem h.1 he).trans ((lookup he').symm.trans ho')))

theorem slot_value {v : Value} (h : IsAnswer (context n) es) (ih : π ∈ slots n)
    (hv : Memo.ofEntries es π = some (.val v)) : v = .list [] ∨ v = .bool true := by
    obtain ⟨f,hf,eq⟩ := slot_record ih
    rw [← eq] at hv
    have same := (agree h).eq hv (lookup hf)
    rcases (entry_bounds hf).1 with e | e | e | e <;> rw [e] at same <;> cases same <;> simp

theorem placed_slot (h : IsAnswer (context n) es)
    (hp : Placed (context n) (Memo.ofEntries es) π) : π ∈ slots n := by
  induction hp using Placed.rec (motive_2 := fun v _ => v = .list [] ∨ v = .bool true) with
  | root hr =>
    obtain ⟨D,m,hd,hm,rfl⟩ := hr
    cases (Option.some.inj (hd.symm.trans (root_at n)))
    simp only [root,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | read _ read ih =>
    cases read with
    | part child =>
      exact slot_parts ih (by simpa only [Expr.framedParts,(slot_plain ih).1] using child)
    | element op =>
      have plain := (slot_plain ih).1
      exact absurd op (by rw [plain]; simp)
    | read step mem =>
      obtain ⟨f,hf,eq⟩ := slot_record ih
      rw [← eq] at step
      rw [(Step.det (agree h) step (recorded hf)).1] at mem
      exact (entry_bounds hf).2.2 _ mem
  | list _ hv item _ ih =>
    rcases slot_value h ih hv with eq | eq <;> cases eq
    cases item
  | inst _ eq _ _ ih | size _ eq _ _ _ ih =>
    rcases ih with e | e <;> rw [e] at eq <;> cases eq
  | place _ hv ih =>
    exact slot_value h ih hv
  | ready _ item _ ih =>
    rcases ih with eq | eq <;> cases eq
    cases item
  | row _ _ ih =>
    rcases ih with eq | eq <;> cases eq

theorem answer_subset (h : TotalLaw (context n) es) : es ⊆ entries n :=
  fun _ he => same_record h.1 he (placed_slot h.1 (h.2.2 _ he))

theorem slot_placed (M : Memo) (mem : π ∈ slots n) : Placed (context n) M π := by
  have g : Placed (context n) M ⟨frame n 0,guard.expr⟩ :=
    .root ⟨root n,guard,root_at n,by simp [root],rfl⟩
  have r : Placed (context n) M ⟨frame n 1,(rows n).expr⟩ :=
    .root ⟨root n,rows n,root_at n,by simp [root],rfl⟩
  have a : Placed (context n) M (place n) :=
    .root ⟨root n,entry n,root_at n,by simp [root],rfl⟩
  have p : Placed (context n) M ⟨frame n 2,field n⟩ :=
    .read a (.part List.mem_cons_self)
  have f : Placed (context n) M ⟨frame n 2,.first (.name 1)⟩ :=
    .read p (.part List.mem_cons_self)
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g
  · exact r
  · exact .read r (.part List.mem_cons_self)
  · exact a
  · exact p
  · exact f
  · exact .read f (.part List.mem_cons_self)
  · exact .read a (.part (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact .read a (.part (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem total_record (h : TotalLaw (context n) es) (mem : π ∈ slots n) :
    ∃ f ∈ es, f ∈ entries n ∧ f.place = π := by
  obtain ⟨f,hf,eq⟩ := h.2.1 π (slot_placed _ mem)
  exact ⟨f,hf,answer_subset h hf,eq⟩

end Lemma.Ir.RowFork
