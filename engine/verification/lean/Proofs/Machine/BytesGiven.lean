module
public import Proofs.Machine.BytesSupplied

/-! Discharge the given stage from the actual rule cursor. The supplied
and row accumulators are still available if the subsequent read blocks. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.QueryWorld

namespace Lemma.Machine.GlobalBytes

abbrev PaidGiven := GivenRun UnitStorage Retained PaidCopy SupStorage ElemsStorage

theorem givenStorage (word : Usize.max = 2^64-1) {W h p step r d el q}
    (prior : RuleStorage ⟨W,h,r,d,el⟩) (raw : GivenRaw W h p step r d el q) :
    PaidGiven W h p step r d el q := by
  rcases raw with skip | ⟨l,fb,i,node,frame,bound | ⟨arg,defn,m,b,h1,h2,el1,glob,h3,path,key,h4,
    sup,h5,el2,status,definition,member,probe,opened,ty,free,cap,made,space,base,push,lookup,rows,copy,
    families,sizes,read,trace,result⟩⟩
  · exact .inl skip
  · exact .inr ⟨l,fb,i,node,frame,.inl bound⟩
  have start : ElemsStorage el := prior.2.2.2
  have paid :
      (if b then W.supplied_rules h1 p r el = ok (W,h2,q.2.2.2.1,el1) ∧
        SupStorage W h1 p r el (W,h2,q.2.2.2.1,el1)
       else (h2,q.2.2.2.1,el1) = (h1,r,el)) ∧ ElemsStorage el1 := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at made ⊢
    · exact ⟨made,by rw [(Prod.mk.inj (Prod.mk.inj made).2).2]; exact start⟩
    · obtain ⟨run,work,cells,bytes⟩ := made
      obtain ⟨stored,after⟩ := suppliedStorage word prior.2.1 start (free rfl) work cells bytes
      exact ⟨⟨run,stored⟩,after⟩
  have built := Creator.given_rows ⟨retainedBuilt paid.2.1,retainedBuilt paid.2.2⟩ _ rows
  have stored := elemSpace word sizes built (by rw [families]; exact paid.2.2)
  exact .inr ⟨l,fb,i,node,frame,.inr ⟨arg,defn,m,b,h1,h2,el1,glob,h3,path,key,h4,sup,h5,el2,
    status,definition,member,probe,opened,ty,free,cap,paid.1,space,base,push,lookup,rows,copy,families,
    stored,read,readTraceStorage word prior.2.2.1 trace,result⟩⟩

end Lemma.Machine.GlobalBytes
