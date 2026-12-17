module
public import Proofs.QueryUnavoidable

/-! Mandatory inputs across families of finite answers. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {R S : Place → Instance → Prop} {k : Key}

mutual

/-- Fewer possible receivers preserve every mandatory key. -/
theorem MustFor.restrict {k : Key} (sub : ∀ p j, S p j → R p j)
    {π : Place} (h : MustFor c R π k) : MustFor c S π k :=
  match h with
  | .given hb hp => .given hb hp
  | .bound hb h => .bound hb (MustFor.restrict sub h)
  | .name hd hm h => .name hd hm (MustFor.restrict sub h)
  | .binder ht hj h => .binder ht hj (MustFor.restrict sub h)
  | .strict hp h => .strict hp (MustFor.restrict sub h)
  | .and hn h => .and hn fun p hp => MustFor.restrict sub (h p hp)
  | .or hn h => .or hn fun p hp => MustFor.restrict sub (h p hp)
  | .choose h => .choose (MustChooseFor.restrict sub h)
  | .operand h => .operand (MustFor.restrict sub h)
  | .member h => .member fun j hj D m hd hm =>
    MustFor.restrict sub (h j (sub _ j hj) D m hd hm)
  | .violate => .violate
termination_by structural h

theorem MustChooseFor.restrict {k : Key} (sub : ∀ p j, S p j → R p j)
    {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr}
    (h : MustChooseFor c R Φ bs d k) : MustChooseFor c S Φ bs d k :=
  match h with
  | .default h => .default (MustFor.restrict sub h)
  | .cond h => .cond (MustFor.restrict sub h)
  | .ways hb hr => .ways (MustFor.restrict sub hb) (MustChooseFor.restrict sub hr)
termination_by structural h

end

variable {w : World} {runs : Ctx → List Entry → Prop}

/-- Only projections present in a finite answer can contribute a receiver. -/
def ObservedReceiver (runs : Ctx → List Entry → Prop) (w : World)
    (p : Place) (j : Instance) : Prop :=
  ∃ t es, runs t es ∧ ∃ i a, es[i]? = some a ∧
    ∃ Φ x l ds ty, a.place = ⟨Φ, .project x l ds ty⟩ ∧
      Memo.ofEntries (es.take i) ⟨Φ,x⟩ = some (.val (.inst j)) ∧
      ∃ Ψ, FRel w Φ Ψ ∧ p = ⟨Ψ,x⟩

/-- Reuse an existing representative whenever one covers the observation.
Otherwise include the observed instance itself. -/
def ReceiverSet (runs : Ctx → List Entry → Prop) (w : World)
    (R : Place → Instance → Prop) (p : Place) (j : Instance) : Prop :=
  ∃ i, ObservedReceiver runs w p i ∧
    ((R p j ∧ IRel w i j) ∨ (i = j ∧ ∀ b, R p b → ¬ IRel w i b))

theorem ReceiverSet.covers {t : Ctx} {es : List Entry} (run : runs t es)
    (n : Nat) (a : Entry) (ha : es[n]? = some a) :
    ProjectionCoverage w (ReceiverSet runs w R) (Memo.ofEntries (es.take n)) a.place := by
  intro Φ x l ds ty proj j found Ψ rel
  have obs : ObservedReceiver runs w ⟨Ψ,x⟩ j :=
    ⟨t,es,run,n,a,ha,Φ,x,l,ds,ty,proj,found,Ψ,rel,rfl⟩
  by_cases represented : ∃ b, R ⟨Ψ,x⟩ b ∧ IRel w j b
  · obtain ⟨b,hb,link⟩ := represented
    exact ⟨b,⟨j,obs,.inl ⟨hb,link⟩⟩,link⟩
  · exact ⟨j,⟨j,obs,.inr ⟨rfl,fun b hb link => represented ⟨b,hb,link⟩⟩⟩,.same⟩

theorem ReceiverSet.unavoidable {t : Ctx} {es : List Entry} {a : Entry}
    (run : runs t es) (hp : t.prog = c.prog) (ans : IsAnswer t es)
    (paths : ∀ e ∈ es, Segment.position 0 ∉ e.place.frame.instance.path)
    (ha : a ∈ es) (hm : MustFor c (ReceiverSet runs w R) a.place k)
    (missing : t.req k = none) : a.outcome.NoValue :=
  unavoidable_of_receivers hp ans paths (ReceiverSet.covers run) ha hm missing

theorem ReceiverSet.preserves {π : Place}
    (cover : ∀ t es, runs t es → ∀ i e, es[i]? = some e →
      ProjectionCoverage w R (Memo.ofEntries (es.take i)) e.place)
    (h : MustFor c R π k) : MustFor c (ReceiverSet runs w R) π k := by
  refine h.restrict ?_
  rintro p j ⟨i,obs,hj | ⟨rfl,absent⟩⟩
  · exact hj.1
  obtain ⟨t,es,run,n,a,ha,Φ,x,l,ds,ty,proj,found,Ψ,rel,rfl⟩ := obs
  obtain ⟨b,hb,link⟩ := cover t es run n a ha Φ x l ds ty proj _ found Ψ rel
  exact (absent b hb link).elim

def AdmittedAnswers (c : Ctx) (A : Annotations) (L : Limits) (t : Ctx) (es : List Entry) : Prop :=
  Setup t A L ∧ TotalLaw t (t.prog.bound A L.rows) es ∧
    t.prog = c.prog ∧ t.δ = c.δ ∧ t.ann = c.ann

theorem Must.preserved {π : Place} {A : Annotations} {L : Limits} (h : Must c A L π k) :
    MustFor c (ReceiverSet (AdmittedAnswers c A L) (c.accepting A L) (c.MayInst A L)) π k := by
  refine ReceiverSet.preserves ?_ h
  rintro t es ⟨hs,ht,hp,hd,ha⟩
  exact accepting_projection_coverage hs ht hp hd ha

end Lemma.Ir
