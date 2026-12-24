module
public import Proofs.Query.PatternWork

@[expose] public section

namespace Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place]

/-- Every place is issued at most once. Processing a place consumes
exactly its row of the reverse index. -/
def drain (users : Place → List Place) : Nat → Queue → List Place → List Place
  | 0, _, done => done
  | _ + 1, ⟨_,[]⟩, done => done
  | n + 1, ⟨left,x :: xs⟩, done =>
    drain users n ((users x).foldl Queue.notify ⟨left,xs⟩) (x :: done)

variable {es : List Entry} {users : Place → List Place}
  {needs : Place → Option (List Place)} {slack : Place → Nat} {target : Place → Prop}

structure Closure (es : List Entry) (needs : Place → Option (List Place))
    (slack : Place → Nat) (target : Place → Prop) : Prop where
  sound : ∀ {ρ marks}, HasEntry es ρ → (∀ x ∈ marks, target x) →
    pending marks (needs ρ) - slack ρ = 0 → target ρ
  least : ∀ {ρ marks}, HasEntry es ρ →
    (∀ y, HasEntry es y → pending marks (needs y) - slack y = 0 → y ∈ marks) →
    target ρ → ρ ∈ marks

theorem finished (ok : Closure es needs slack target)
    (index : Indexed needs users (es.map Entry.place))
    (fuel : Nat) (q : Queue) (done : List Place)
    (space : (es.map Entry.place).length ≤ fuel + done.length)
    (valid : Valid needs slack (es.map Entry.place) done q)
    (nd : done.Nodup) (sub : done ⊆ es.map Entry.place)
    (sound : ∀ ρ ∈ done, target ρ) :
    let out := drain users fuel q done
    out.Nodup ∧ out ⊆ es.map Entry.place ∧
      ∀ ρ, HasEntry es ρ → (ρ ∈ out ↔ target ρ) := by
  induction fuel generalizing q done with
  | _ =>
    rcases q with ⟨left,_|⟨x,xs⟩⟩
    · simp only [drain]
      refine ⟨nd,sub,fun ρ entry => ⟨sound ρ,?_⟩⟩
      apply ok.least entry
      intro y inside step
      have count := valid.counts y
      have issued := valid.issued y
      have hy : y ∈ es.map Entry.place := List.mem_map.mpr inside
      simp only [ite_eq_left hy,step] at count
      simp only [count,↓reduceIte,List.count_nil,zero_add] at issued
      exact List.count_pos_iff.mp (by omega)
    · obtain ⟨hx,fresh,fire⟩ := valid.next
      have nd' := List.nodup_cons.mpr ⟨fresh,nd⟩
      have sub' := List.cons_subset.mpr ⟨hx,sub⟩
      have bound := nd'.length_le_of_subset sub'
      rw [List.length_cons] at bound
      first
      | omega
      | rename_i n ih
        simp only [drain]
        apply ih _ _ (by simp only [List.length_cons]; omega) (valid.advance index) nd' sub'
        intro y mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact ok.sound (List.mem_map.mp hx) sound fire
        · exact sound _ old

end Lemma.Ir.PatternWitness.Work
