module
public import Proofs.Machine.ShapeCost
public import Proofs.Bound
public import Proofs.QueryOwner

/-! The places of an answer read the values that the request supplies at
most once for each key, so that the costs of reading them add up to at most the size of the request
(`supSum_le`, `2^40`). A place that reads a supplied value is a `given` in the frame of its member,
with no binder (`given_owner_of_answer`, `OccGivenRoot`), of an instance at the site of its path
(`sited_answer`), and two instances of an answer at one site with one path are one
(`paths_answer`). -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- The key that a place reads a supplied value at: that of a `given`, and the empty key for any
other place (which reads none). -/
def suppliedKey (π : Place) : Key :=
  match π.expr with
  | .given l _ => π.frame.instance.path ++ [.label l]
  | _ => []

/-- A place that costs a supplied value is a `given` whose key the request has, and its cost is that
of the value. -/
theorem suppliedCost_ne_zero {c : Ctx} {π : Place} (h : suppliedCost c π ≠ 0) :
    ∃ Φ l fb rv, π = ⟨Φ, .given l fb⟩ ∧ c.req (Φ.instance.path ++ [.label l]) = some rv ∧
      suppliedCost c π = rv.cost ∧ suppliedKey π = Φ.instance.path ++ [.label l] := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | given l fb =>
    cases hr : c.req (Φ.instance.path ++ [.label l]) with
    | none => simp [suppliedCost, hr] at h
    | some rv => exact ⟨Φ, l, fb, rv, rfl, hr, by simp [suppliedCost, hr], rfl⟩
  | _ => simp [suppliedCost] at h

/-- The frame of a `given` of an answer is the frame of its member in its instance, and the `given`
is the expression of that member. -/
theorem given_frame {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {E : List Entry}
    (hE : IsAnswer c E) (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    {e : Entry} (he : e ∈ E) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hp : e.place = ⟨Φ, .given l fb⟩) :
    Φ = Φ.instance.frame l ∧ ∃ D m, c.prog.definitions[Φ.instance.definition]? = some D ∧
      m ∈ D.members ∧ m.expr = .given l fb ∧ m.label = l := by
  have hown := given_owner_of_answer hS hE hall he hp
  rcases framed_all' hS hE hall e he with ⟨d, Γ, a, ns, hF, ho, -⟩ | ⟨m, u, j, hq, -⟩
  · rw [hp] at hF ho
    obtain ⟨hΓ, hns, -, D, m, hD, hm, hme, hml⟩ := occGivenRoot c c.ann L d Γ ns l fb a hS ho
    subst hΓ
    cases hF with
    | mk hw hi hd hl hn hb =>
      have hbl : Φ.binders.length = 0 := by rw [hl]; rfl
      have hbound : Φ.bound = [] := by
        have : Φ.bound.length = 0 := by simpa [Frame.binders] using hbl
        exact List.length_eq_zero_iff.mp this
      refine ⟨?_, D, m, ?_, hm, hme, hml⟩
      · obtain ⟨i, bs, o⟩ := Φ
        simp only [Frame.bound] at hbound
        simp only [Frame.owner] at hown
        subst hbound hown
        rfl
      · simp only at hd
        rw [hd]
        exact hD
  · rw [hp] at hq
    simp only [Place.mk.injEq] at hq
    exact absurd hq.2 (by simp)

/-- Two places of an answer that read a supplied value at one key are one. -/
theorem suppliedKey_inj {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {E : List Entry}
    (hE : IsAnswer c E) (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    {e1 e2 : Entry} (he1 : e1 ∈ E) (he2 : e2 ∈ E) (h1 : suppliedCost c e1.place ≠ 0)
    (h2 : suppliedCost c e2.place ≠ 0) (hk : suppliedKey e1.place = suppliedKey e2.place) :
    e1.place = e2.place := by
  obtain ⟨Φ1, l1, fb1, rv1, hp1, hr1, -, hk1⟩ := suppliedCost_ne_zero h1
  obtain ⟨Φ2, l2, fb2, rv2, hp2, hr2, -, hk2⟩ := suppliedCost_ne_zero h2
  rw [hk1, hk2] at hk
  obtain ⟨hpath, hl⟩ := List.append_inj' hk (by simp)
  simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
  subst hl
  have hs1 := BoundProof.sited_answer hS hE hall Φ1.instance.definition Φ1.instance
    (BoundProof.mem_answerInstances.mpr ⟨rfl, e1, he1, by rw [hp1]⟩) l1 (by rw [hr1]; simp)
  have hs2 := BoundProof.sited_answer hS hE hall Φ2.instance.definition Φ2.instance
    (BoundProof.mem_answerInstances.mpr ⟨rfl, e2, he2, by rw [hp2]⟩) l1 (by rw [hr2]; simp)
  rw [hpath, hs2] at hs1
  have hd : Φ2.instance.definition = Φ1.instance.definition := Option.some.inj hs1
  have hi : Φ1.instance = Φ2.instance :=
    BoundProof.paths_answer hS hE hall Φ1.instance.definition Φ1.instance
      (BoundProof.mem_answerInstances.mpr ⟨rfl, e1, he1, by rw [hp1]⟩) Φ2.instance
      (BoundProof.mem_answerInstances.mpr ⟨hd, e2, he2, by rw [hp2]⟩)
      (by rw [hpath, ← hd]; exact hs2 ▸ rfl) hpath
  obtain ⟨hf1, D1, m1, hD1, hm1, hme1, hml1⟩ := given_frame hS hE hall he1 hp1
  obtain ⟨hf2, D2, m2, hD2, hm2, hme2, hml2⟩ := given_frame hS hE hall he2 hp2
  rw [hi, hD2] at hD1
  obtain rfl := Option.some.inj hD1
  have hnd := (hS.definitionOk hD2).1.1
  have hmm : m1 = m2 := List.inj_on_of_nodup_map hnd hm1 hm2 (hml1.trans hml2.symm)
  subst hmm
  rw [hp1, hp2, hf1, hf2, hi]
  rw [hme1] at hme2
  rw [hme2]

/-- A list of distinct keys among those of a list adds up to at most what the list adds up to. -/
theorem sum_le_of_nodup_subset {K ks : List Key} (f : Key → Nat) (hK : K.Nodup) (hs : K ⊆ ks) :
    (K.map f).sum ≤ (ks.map f).sum := by
  obtain ⟨K', hp, hsub⟩ := hK.subperm hs
  rw [← (hp.map f).sum_eq]
  exact (hsub.map f).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- A sum of a map is that of its terms that are not zero. -/
theorem sum_map_filter_ne_zero {α : Type} (l : List α) (g : α → Nat) :
    (l.map g).sum = ((l.filter fun x => g x ≠ 0).map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : g x = 0
    · simp [hx, ih]
    · simp [hx, ih]

/-- The distinct supplied keys read by the answer fit the admitted request budget. -/
theorem supSum_le_budget {c : Ctx} {L : Limits} (hS : Setup c c.ann L) {cells : Nat}
    (budget : c.RequestCostWithin cells) {E : List Entry} (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) :
    supSum c E ≤ cells := by
  obtain ⟨ks, hks, hsum⟩ := budget
  let f : Key → Nat := fun k => ((c.req k).map ReqVal.cost).getD 0
  let F := E.filter fun e => suppliedCost c e.place ≠ 0
  have hnodupE : E.Nodup := List.Nodup.of_map _ hE.1
  have hF : (F.map fun e => suppliedCost c e.place) = ((F.map fun e => suppliedKey e.place).map f) := by
    rw [List.map_map]
    refine List.map_congr_left (fun e he => ?_)
    have hne : suppliedCost c e.place ≠ 0 := by simpa [F] using (List.mem_filter.mp he).2
    obtain ⟨Φ, l, fb, rv, -, hr, hc, hk⟩ := suppliedCost_ne_zero hne
    simp only [Function.comp_apply, f, hk, hr, Option.map_some, Option.getD_some, hc]
  have hK : (F.map fun e => suppliedKey e.place).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hnodupE.filter _)
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_filter.mp hy
    have hp := suppliedKey_inj hS hE hall hx'.1 hy'.1 (by simpa using hx'.2) (by simpa using hy'.2) hxy
    exact List.inj_on_of_nodup_map hE.1 hx'.1 hy'.1 hp
  have hsub : (F.map fun e => suppliedKey e.place) ⊆ ks := by
    intro k hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
    have hne : suppliedCost c e.place ≠ 0 := by simpa [F] using (List.mem_filter.mp he).2
    obtain ⟨Φ, l, fb, rv, -, hr, -, hk⟩ := suppliedCost_ne_zero hne
    rw [hk]
    exact hks _ (by rw [hr]; simp)
  unfold supSum
  rw [sum_map_filter_ne_zero E (fun e => suppliedCost c e.place)]
  change (F.map fun e => suppliedCost c e.place).sum ≤ cells
  rw [hF]
  exact le_trans (sum_le_of_nodup_subset f hK hsub) hsum

theorem supSum_le {c : Ctx} {L : Limits} (hS : Setup c c.ann L) (hR : c.Representable)
    {E : List Entry} (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) :
    supSum c E ≤ 2 ^ 40 :=
  supSum_le_budget hS hR.2.2.2.2.2.2.2.1 hE hall

end Lemma.Machine
