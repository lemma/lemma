module
public import Proofs.Query.RoomLedgerHelperCells

/-! Split the site inequality into a proved allowance for helper cells
and the room left for the abstract step. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.QueryAStep
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {N : Nat} {π : Place} {o : Occ} {M : Memo}
  {Φ : Frame} {Cr Cost Ck Db : Place → Nat}

/-- The three body cells, one rows key and two end cells fit six.
The two additions of elements use the result length. A find pays
from the length of the first operand in this same frame. -/
noncomputable def helperAllowance (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (o : Occ) (original lifted : Frame) : Nat :=
  let n := lenOf (M ⟨lifted,o.e⟩)
  6 + 2 * n + (if o.e.IsGiven then 15 + 2 * n else 0) +
    findCharge M ⟨lifted,o.e⟩ + memberCells P A N o original + cKey P (o.kidW P A N) o.e

theorem leaves_positive (P : Program) (A : Annotations) (N : Nat) (E : Room.Env)
    (x : Expr) (a : Ann) (ordinary : ¬ Junction x) : 0 < Λ P A N true E x a := by
  cases x <;> simp only [Λ] <;> try omega
  · exact List.prod_pos (fun y hy => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; omega)
  · exact (ordinary ⟨_,.inl rfl⟩).elim
  · exact (ordinary ⟨_,.inr rfl⟩).elim

theorem member_reads (P : Program) (A : Annotations) (N : Nat) (mode : Bool)
    (E : Room.Env) (x : Expr) (a : Ann) :
    cMember (kidCnt P A N mode E x a) x ≤ rd0 P A N mode E x a := by
  unfold cMember
  split
  · rename_i h
    obtain ⟨_,_,_,_,rfl⟩ := h
    simp [rd0,rd]
  · exact Nat.zero_le _

theorem find_reads (P : Program) (M : Memo) (Φ : Frame) (x : Expr) :
    findCharge M ⟨Φ,x⟩ ≤ 3 * (rd1 P x * (operandLength M x Φ + 1)) := by
  unfold findCharge
  split
  · rename_i h
    cases x <;> simp only [findKind,Option.isSome_none,Bool.false_eq_true] at h
    simp only [rd1]
    omega
  · exact Nat.zero_le _

theorem allowance_le (P : Program) (A : Annotations) (N : Nat) (M : Memo) (o : Occ)
    (Ψ Φ : Frame) (ordinary : ¬ Junction o.e) :
    helperAllowance P A N M o Ψ Φ ≤ siteCells P A N M o Ψ Φ := by
  let extra := rd1 P o.e * (operandLength M o.e Φ + 1)
  have leaf := Nat.le_mul_of_pos_left
    (s0 o.W o.e + 4 * (rc P A N true o.C o.e o.a + extra) + 4 * (lenOf (M ⟨Φ,o.e⟩) + 1))
    (leaves_positive P A N o.C o.e o.a ordinary)
  have read := Nat.mul_le_mul_right (rd0 P A N true o.C o.e o.a + extra)
    (show 3 ≤ 3 * (5 + o.W.ops.length) by omega)
  have wide := Nat.le_mul_of_pos_left (o.rdW P A N) (show 0 < 3 * (5 + o.W.ops.length) by omega)
  have find := find_reads P M Φ o.e
  have pos := member_reads P A N true o.C o.e o.a
  have neg := member_reads P A N false o.W o.e o.a
  have parts := appParts_le o.e o.W.ops.length
  have fixed := s0_ge o.W o.e
  unfold helperAllowance siteCells frameCells memberCells abstractCells
  change cMember (o.kidC P A N) o.e ≤ _ at pos
  change cMember (o.kidW P A N) o.e ≤ _ at neg
  simp only [Occ.rdW] at *
  dsimp only [extra] at *
  split_ifs <;> omega

theorem given_cells_le (w : World) (M : Memo) (p : Place) :
    givenCharge w M p ≤ if p.expr.IsGiven then 15 + 2 * lenOf (M p) else 0 := by
  obtain ⟨Ψ,x⟩ := p
  cases x <;> try exact Nat.zero_le _
  simp only [givenCharge,givenCells,Expr.IsGiven,↓reduceIte]
  split_ifs <;> omega

theorem producer_split {lf : Frame → Frame} (lift : lf π.frame = Φ)
    (form : π.expr = o.e) (ordinary : ¬ π.expr.IsSizeOf) (scan : ¬ Junction π.expr)
    (counts : keyCharge w π ≤ cKey w.ctx.prog (o.kidW w.ctx.prog A N) o.e ∧
      nd w π ≤ memberCells w.ctx.prog A N o π.frame) :
    producerDr w (fun p => M ⟨lf p.frame,p.expr⟩) Cr Cost Ck Db π + cKey w.ctx.prog (o.kidW w.ctx.prog A N) o.e ≤
      drAS w Cr Cost (dxOf w Cr Cost Db) Ck π +
        helperAllowance w.ctx.prog A N M o π.frame Φ + keyCharge w π := by
  let Mt : Memo := fun p => M ⟨lf p.frame,p.expr⟩
  have val : Mt π = M ⟨Φ,o.e⟩ := by simp only [Mt,lift,form]
  have find : findCharge Mt π = findCharge M ⟨Φ,o.e⟩ := by
    simp only [findCharge,operandLength,Mt,lift,form]
  have g := given_cells_le w Mt π
  rw [val,form] at g
  have rows : rgCost w π ≤ 1 := by unfold rgCost; split <;> omega
  have last : endCharge π ≤ 2 := by unfold endCharge; split <;> omega
  change producerDr w Mt Cr Cost Ck Db π + _ ≤ _
  simp only [producerDr,entryDr,computeDr,helperCost,scan,atSize,ordinary,↓reduceIte,
    elementCharge,val,find,helperAllowance]
  have step : drAS w (atSize 1 Cr) (atSize 20 Cost) (dxOf w Cr Cost Db) Ck π =
      drAS w Cr Cost (dxOf w Cr Cost Db) Ck π := by
    unfold drAS
    split <;> simp only [atSize,ordinary,↓reduceIte]
  rw [step]
  omega

theorem producer_site {lf : Frame → Frame} (lift : lf π.frame = Φ) {families : Nat}
    (modes : families ≤ Cm) (form : π.expr = o.e) (ordinary : ¬ π.expr.IsSizeOf)
    (scan : ¬ Junction π.expr)
    (counts : keyCharge w π ≤ cKey w.ctx.prog (o.kidW w.ctx.prog A N) o.e ∧
      nd w π ≤ memberCells w.ctx.prog A N o π.frame)
    (step : families * drAS w Cr Cost (dxOf w Cr Cost Db) Ck π ≤
      Cm * siteCells w.ctx.prog A N M o π.frame Φ -
        families * helperAllowance w.ctx.prog A N M o π.frame Φ) :
    families * producerDr w (fun p => M ⟨lf p.frame,p.expr⟩) Cr Cost Ck Db π ≤
      Cm * siteCells w.ctx.prog A N M o π.frame Φ := by
  have split := producer_split (M := M) (Cr := Cr) (Cost := Cost) (Db := Db) (Ck := Ck)
    lift form ordinary scan counts
  have cap := counts.1
  refine LE.le.trans (Nat.mul_le_mul_left _ (show producerDr w (fun p => M ⟨lf p.frame,p.expr⟩)
    Cr Cost Ck Db π ≤ drAS w Cr Cost (dxOf w Cr Cost Db) Ck π +
      helperAllowance w.ctx.prog A N M o π.frame Φ by omega)) ?_
  rw [Nat.mul_add]
  have fit := Nat.mul_le_mul modes (allowance_le w.ctx.prog A N M o π.frame Φ (form ▸ scan))
  omega

end Lemma.Link.QueryTop
