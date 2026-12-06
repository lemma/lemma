module
public import Proofs.BoundAssemble1
public import Proofs.BoundInstances

/-! The length bound of the answer (`Program.bound`), the assembly, the second part: the arguments of
the instances that an answer makes are at most the arguments of the applications of the program
(`args` of `Tot`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-- A sum over a set that is grouped by the positions of a list is at most the sum of the list when
each group is at most its element. -/
theorem sum_le_list_sum {α β : Type} : ∀ (L : List β) (f : β → Nat) (X : Finset α) (g : α → Nat)
    (ψ : α → Nat), (∀ x ∈ X, ψ x < L.length) →
    (∀ (k : Nat) (hk : k < L.length), ∑ x ∈ X.filter (fun x => ψ x = k), g x ≤ f L[k]) →
    ∑ x ∈ X, g x ≤ (L.map f).sum
  | [], f, X, g, ψ, h1, _ => by
    have : X = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have := h1 x hx
      simp at this
    simp [this]
  | b :: L, f, X, g, ψ, h1, h2 => by
    have hs : ∑ x ∈ X, g x = ∑ x ∈ X.filter (fun x => ψ x = 0), g x +
        ∑ x ∈ X.filter (fun x => ¬ ψ x = 0), g x := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hs, List.map_cons, List.sum_cons]
    have h0 := h2 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine Nat.add_le_add h0 ?_
    refine sum_le_list_sum L f (X.filter (fun x => ¬ ψ x = 0)) g (fun x => ψ x - 1) ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      have := h1 x hx'.1
      simp only [List.length_cons] at this
      omega
    · intro k hk
      have := h2 (k + 1) (by simpa using hk)
      have e : (X.filter (fun x => ¬ ψ x = 0)).filter (fun x => ψ x - 1 = k) =
          X.filter (fun x => ψ x = k + 1) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by omega⟩, by omega⟩
      rw [e]
      simpa using this

/-- The length of the argument of the name `l` among `args`, in the frame `Φ`. -/
noncomputable def argT (M : Memo) (l : Nat) (args : List (Nat × Expr)) (Φ : Frame) : Nat :=
  match args.find? (fun x => decide (x.1 = l)) with
  | some a0 => lenOf (M ⟨Φ, a0.2⟩)
  | none => 0

/-- The instances of a set, each with the lengths `aLen` of the argument of the application of a node in
a frame of its own, have arguments of at most the lengths of the node. -/
theorem group_leG (M : Memo) (d l : Nat) (F : Nat) (b : Bool) (a : Ann) (S : Finset Frame)
    {n : Nat} {args : List (Nat × Expr)} (hlen : a.parts.length = args.length)
    (G : Finset Instance) (Φf : Instance → Frame) (aLen : Instance → Nat → Nat)
    (hG : ∀ i ∈ G, Φf i ∈ S ∧ aLen i l = argT M l args (Φf i)) (hinj : Set.InjOn Φf ↑G) :
    ∑ i ∈ G, aLen i l ≤ appNode M d l (Expr.apply d n args, F, b, a, S) := by
  let t : Frame → Nat := argT M l args
  have h1 : ∀ i ∈ G, aLen i l = t (Φf i) := fun i hi => (hG i hi).2
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_image (f := t) hinj]
  have h2 : ∑ Φ ∈ G.image Φf, t Φ ≤ ∑ Φ ∈ S, t Φ := by
    refine Finset.sum_le_sum_of_subset ?_
    intro Φ hΦ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hΦ
    exact (hG i hi).1
  refine h2.trans ?_
  unfold appNode
  simp only [ite_true]
  cases hf : args.find? (fun x => decide (x.1 = l)) with
  | none => simp [t, argT, hf]
  | some a0 =>
    simp only [t, argT, hf]
    have ha0 : a0 ∈ args := List.mem_of_find?_eq_some hf
    have hl0 : a0.1 = l := by simpa using List.find?_some hf
    obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.mp ha0
    have hmem : (a0, a.parts[j]'(by omega)) ∈ args.zip a.parts := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [List.length_zip]; omega, by simp [hja]⟩
    have hmem2 : vsum M S a0.2 ∈ ((args.zip a.parts).filter fun q => q.1.1 = l).map
        fun q => vsum M S q.1.2 := by
      refine List.mem_map.mpr ⟨(a0, a.parts[j]'(by omega)), ?_, rfl⟩
      exact List.mem_filter.mpr ⟨hmem, by simpa using hl0⟩
    exact List.le_sum_of_mem hmem2

theorem group_le (M : Memo) (d l : Nat) (F : Nat) (b : Bool) (a : Ann) (S : Finset Frame)
    {n : Nat} {args : List (Nat × Expr)} (hlen : a.parts.length = args.length)
    (G : Finset Instance) (Φf : Instance → Frame)
    (hG : ∀ i ∈ G, Φf i ∈ S ∧ i = applyInst d n args (Φf i)) :
    ∑ i ∈ G, argLen M i l ≤ appNode M d l (Expr.apply d n args, F, b, a, S) := by
  refine group_leG M d l F b a S hlen G Φf (argLen M) (fun i hi => ⟨(hG i hi).1, ?_⟩) ?_
  · rw [congrArg (fun x => argLen M x l) (hG i hi).2]
    simp only [argLen, Instance.argument, applyInst, Instance.arguments, List.find?_map, argT]
    cases hf : args.find? (fun x => decide (x.1 = l)) with
    | none => simp [hf]
    | some a0 => simp [hf, lenThunk]
  · intro i hi j hj hij
    rw [(hG i hi).2, (hG j hj).2, hij]

theorem group_le' (M : Memo) (d l : Nat) (ν : Nd) {n : Nat} {args : List (Nat × Expr)}
    (hν : ν.1 = .apply d n args) (hlen : ν.2.2.2.1.parts.length = args.length)
    (G : Finset Instance) (Φf : Instance → Frame)
    (hG : ∀ i ∈ G, Φf i ∈ ν.2.2.2.2 ∧ i = applyInst d n args (Φf i)) :
    ∑ i ∈ G, argLen M i l ≤ appNode M d l ν := by
  obtain ⟨e, F, b, a, S⟩ := ν
  simp only at hν hlen hG
  subst hν
  exact group_le M d l F b a S hlen G Φf hG

/-- An instance of an application is the instance that an application node makes in a frame of it,
the node being at the given positions of the roots and nodes of the program. -/
def AppData (P : Program) (A : Annotations) (N : Nat) (M : Memo) (I : Nat → Finset Instance)
    (d : Nat) (i : Instance) (p k2 k3 : Nat) (Φ : Frame) : Prop :=
  ∃ (D : Definition) (ro : Option Nat × Expr × Ann) (ν : Nd) (n : Nat) (args : List (Nat × Expr)),
    P.definitions[p]? = some D ∧ (D.rootsOf A p)[k2]? = some ro ∧
    (rootNodes M (I p) (P.framesOf A N p) ro)[k3]? = some ν ∧ ν.1 = .apply d n args ∧
    Φ ∈ ν.2.2.2.2 ∧ i = applyInst d n args Φ

theorem appData_exists {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hR : ∀ e ∈ es, Made c es e.place.frame.instance)
    (hX : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A L.rows (Memo.ofEntries es) (answerInstances es) ∨
      e.place ∈ sizeOfPlaces c.prog (answerInstances es))
    {d l : Nat} {i : Instance} (hi : i ∈ answerInstances es d)
    (hne : argLen (Memo.ofEntries es) i l ≠ 0) :
    ∃ p k2 k3 Φ, AppData c.prog A L.rows (Memo.ofEntries es) (answerInstances es) d i p k2 k3 Φ := by
  obtain ⟨hdef, e, he, rfl⟩ := mem_answerInstances.mp hi
  have hm := hR e he
  generalize e.place.frame.instance = i at hm hdef hne
  cases hm with
  | root => simp [argLen, Instance.argument, Ctx.rootInstance, Instance.arguments] at hne
  | row => simp [argLen, Instance.argument, Instance.arguments] at hne
  | @apply e' Φ f n args he' hp =>
    have hf : f = d := by simpa [applyInst, Instance.definition] using hdef
    subst hf
    rcases hX e' he' with h | h
    · rw [hp] at h
      obtain ⟨p, D, ro, ν, hD, hro, hν, Φ', hΦ', hπ⟩ := mem_rootPlaces.mp h
      simp only [Place.mk.injEq] at hπ
      obtain ⟨rfl, hν1⟩ := hπ
      obtain ⟨k2, hk2⟩ := List.mem_iff_getElem?.mp hro
      obtain ⟨k3, hk3⟩ := List.mem_iff_getElem?.mp hν
      exact ⟨p, k2, k3, Φ, D, ro, ν, n, args, hD, hk2, hk3, hν1.symm, hΦ', rfl⟩
    · rw [hp] at h
      obtain ⟨d1, D1, j1, t1, r1, h1, h2, h3, h4, hπ⟩ := mem_sizeOfPlaces.mp h
      simp at hπ

/-- `AppData` with the instance of the application in a frame given by `g`, and the lengths `aLen` of
its arguments those of the node in that frame. -/
def AppDataG (P : Program) (A : Annotations) (N : Nat) (Mf Mt : Memo) (I : Nat → Finset Instance)
    (aLen : Instance → Nat → Nat) (g : Nat → List (Nat × Expr) → Frame → Instance)
    (d l : Nat) (i : Instance) (p k2 k3 : Nat) (Φ : Frame) : Prop :=
  ∃ (D : Definition) (ro : Option Nat × Expr × Ann) (ν : Nd) (n : Nat) (args : List (Nat × Expr)),
    P.definitions[p]? = some D ∧ (D.rootsOf A p)[k2]? = some ro ∧
    (rootNodes Mf (I p) (P.framesOf A N p) ro)[k3]? = some ν ∧ ν.1 = .apply d n args ∧
    Φ ∈ ν.2.2.2.2 ∧ aLen i l = argT Mt l args Φ ∧ i = g n args Φ

/-- **The arguments of the instances** (`args` of `TotG`): when every instance of `d` whose argument of
the name `l` has elements is the instance `g` makes of an application node in one of its frames, with
the lengths of the node's argument there, the lengths of the arguments are at most `appSumG`. -/
theorem args_leG {P : Program} {A : Annotations} {N : Nat} (hsh : Shaped P A) (Mf Mt : Memo)
    (I : Nat → Finset Instance) (aLen : Instance → Nat → Nat) (d l : Nat)
    (g : Nat → List (Nat × Expr) → Frame → Instance)
    (hkey : ∀ i ∈ I d, aLen i l ≠ 0 → ∃ p k2 k3 Φ, AppDataG P A N Mf Mt I aLen g d l i p k2 k3 Φ) :
    ∑ i ∈ I d, aLen i l ≤ appSumG P A N Mf Mt I d l := by
  set X := (I d).filter (fun i => aLen i l ≠ 0) with hXdef
  have hsum : ∑ i ∈ I d, aLen i l = ∑ i ∈ X, aLen i l :=
    (Finset.sum_filter_ne_zero _).symm
  rw [hsum]
  have key : ∀ i, ∃ (p k2 k3 : Nat) (Φ : Frame), i ∈ X →
      AppDataG P A N Mf Mt I aLen g d l i p k2 k3 Φ := by
    intro i
    by_cases hi : i ∈ X
    · obtain ⟨p, k2, k3, Φ, h⟩ := hkey i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
      exact ⟨p, k2, k3, Φ, fun _ => h⟩
    · exact ⟨0, 0, 0, ⟨⟨0, [], []⟩, [], none⟩, fun h => absurd h hi⟩
  choose pf k2f k3f Φf hgood using key
  unfold appSumG
  refine sum_le_list_sum _ _ X _ pf ?_ ?_
  · intro i hi
    obtain ⟨D, ro, ν, n, args, hD, -⟩ := hgood i hi
    simpa using (List.getElem?_eq_some_iff.mp hD).1
  · intro k hk
    have hk' : k < P.definitions.length := by simpa using hk
    have hLk : (P.definitions.zipIdx)[k] = (P.definitions[k], k) := by simp
    obtain ⟨Dk, hDk⟩ : ∃ Dk, P.definitions[k]? = some Dk := ⟨_, List.getElem?_eq_getElem hk'⟩
    have hDk' : P.definitions[k] = Dk := by
      have := List.getElem?_eq_getElem hk'
      rw [this] at hDk
      exact Option.some.inj hDk
    rw [hLk]
    simp only
    rw [hDk']
    have norm : ∀ i ∈ X, pf i = k → ∃ (ro : Option Nat × Expr × Ann) (ν : Nd) (n : Nat)
        (args : List (Nat × Expr)), (Dk.rootsOf A k)[k2f i]? = some ro ∧
        (rootNodes Mf (I k) (P.framesOf A N k) ro)[k3f i]? = some ν ∧
        ν.1 = .apply d n args ∧ Φf i ∈ ν.2.2.2.2 ∧ aLen i l = argT Mt l args (Φf i) ∧
          i = g n args (Φf i) := by
      intro i hiX hpk
      have hg := hgood i hiX
      rw [hpk] at hg
      obtain ⟨D, ro, ν, n, args, hD, hro, hν, h1, h2, h3, h4⟩ := hg
      rw [hDk] at hD
      cases Option.some.inj hD
      exact ⟨ro, ν, n, args, hro, hν, h1, h2, h3, h4⟩
    refine sum_le_list_sum _ _ (X.filter (fun i => pf i = k)) _ (k2f) ?_ ?_
    · intro i hi
      obtain ⟨hiX, hpk⟩ := Finset.mem_filter.mp hi
      obtain ⟨ro, ν, n, args, hro, -⟩ := norm i hiX hpk
      exact (List.getElem?_eq_some_iff.mp hro).1
    · intro k2 hk2
      refine sum_le_list_sum _ _ ((X.filter (fun i => pf i = k)).filter (fun i => k2f i = k2)) _ k3f ?_ ?_
      · intro i hi
        obtain ⟨hi1, hk2i⟩ := Finset.mem_filter.mp hi
        obtain ⟨hiX, hpk⟩ := Finset.mem_filter.mp hi1
        obtain ⟨ro, ν, n, args, hro, hν, -⟩ := norm i hiX hpk
        rw [hk2i] at hro
        have : (Dk.rootsOf A k)[k2] = ro := by
          have h := (List.getElem?_eq_some_iff.mp hro).2
          exact h
        rw [this]
        exact (List.getElem?_eq_some_iff.mp hν).1
      · intro k3 hk3
        have hro0 : (Dk.rootsOf A k)[k2] ∈ Dk.rootsOf A k := List.getElem_mem hk2
        have hfit : Ann.Fits (Dk.rootsOf A k)[k2].2.2 (Dk.rootsOf A k)[k2].2.1 :=
          hsh k Dk hDk _ (List.mem_map_of_mem hro0)
        have hν0 := List.getElem_mem hk3
        have hfits := (rootNodes_closed Mf (I k) (P.framesOf A N k) _ hfit _ hν0).1
        have hmem : ∀ i ∈ (((X.filter (fun i => pf i = k)).filter (fun i => k2f i = k2)).filter
            (fun i => k3f i = k3)), ∃ (n : Nat) (args : List (Nat × Expr)),
            (rootNodes Mf (I k) (P.framesOf A N k) (Dk.rootsOf A k)[k2])[k3].1 =
              .apply d n args ∧ Φf i ∈ (rootNodes Mf (I k) (P.framesOf A N k)
              (Dk.rootsOf A k)[k2])[k3].2.2.2.2 ∧ aLen i l = argT Mt l args (Φf i) ∧
              i = g n args (Φf i) := by
          intro i hi
          obtain ⟨hi2, hk3i⟩ := Finset.mem_filter.mp hi
          obtain ⟨hi1, hk2i⟩ := Finset.mem_filter.mp hi2
          obtain ⟨hiX, hpk⟩ := Finset.mem_filter.mp hi1
          obtain ⟨ro, ν, n, args, hro, hν, h1, h2, h3, h4⟩ := norm i hiX hpk
          rw [hk2i] at hro
          have hr : (Dk.rootsOf A k)[k2] = ro := (List.getElem?_eq_some_iff.mp hro).2
          rw [hk3i] at hν
          rw [← hr] at hν
          have hν' := (List.getElem?_eq_some_iff.mp hν).2
          rw [hν']
          exact ⟨n, args, h1, h2, h3, h4⟩
        by_cases hne : (((X.filter (fun i => pf i = k)).filter (fun i => k2f i = k2)).filter
            (fun i => k3f i = k3)).Nonempty
        · obtain ⟨i0, hi0⟩ := hne
          obtain ⟨n, args, h1, -⟩ := hmem i0 hi0
          have hlen : (rootNodes Mf (I k) (P.framesOf A N k)
              (Dk.rootsOf A k)[k2])[k3].2.2.2.1.parts.length = args.length := by
            cases hfits with
            | node hl _ => rw [hl, h1]; simp [Expr.parts]
          have hsame : ∀ i ∈ (((X.filter (fun i => pf i = k)).filter (fun i => k2f i = k2)).filter
              (fun i => k3f i = k3)), Φf i ∈ (rootNodes Mf (I k) (P.framesOf A N k)
                (Dk.rootsOf A k)[k2])[k3].2.2.2.2 ∧ aLen i l = argT Mt l args (Φf i) ∧
                i = g n args (Φf i) := by
            intro i hi
            obtain ⟨n', args', h1', h2', h3', h4'⟩ := hmem i hi
            rw [h1] at h1'
            simp only [Expr.apply.injEq, true_and] at h1'
            obtain ⟨rfl, rfl⟩ := h1'
            exact ⟨h2', h3', h4'⟩
          generalize (rootNodes Mf (I k) (P.framesOf A N k) (Dk.rootsOf A k)[k2])[k3] = ν
            at h1 hlen hsame ⊢
          obtain ⟨e0, F0, b0, a0, S0⟩ := ν
          simp only at h1 hlen hsame
          subst h1
          refine group_leG Mt d l F0 b0 a0 S0 hlen _ Φf aLen
            (fun i hi => ⟨(hsame i hi).1, (hsame i hi).2.1⟩) ?_
          intro i hi j hj hij
          rw [(hsame i hi).2.2, (hsame j hj).2.2, hij]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp

theorem args_answer {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} (hS : Setup c A L)
    (hR : ∀ e ∈ es, Made c es e.place.frame.instance)
    (hX : ∀ e ∈ es, e.place ∈ rootPlaces c.prog A L.rows (Memo.ofEntries es) (answerInstances es) ∨
      e.place ∈ sizeOfPlaces c.prog (answerInstances es)) (d l : Nat) :
    ∑ i ∈ answerInstances es d, argLen (Memo.ofEntries es) i l ≤
      appSum c.prog A L.rows (Memo.ofEntries es) (answerInstances es) d l := by
  refine args_leG hS.planned.haccepted.hshaped _ _ _ _ d l (applyInst d) ?_
  intro i hi hne
  obtain ⟨p, k2, k3, Φ, D, ro, ν, n, args, hD, hro, hν, h1, h2, h3⟩ := appData_exists hR hX hi hne
  refine ⟨p, k2, k3, Φ, D, ro, ν, n, args, hD, hro, hν, h1, h2, ?_, h3⟩
  rw [h3]
  simp only [argLen, Instance.argument, applyInst, Instance.arguments, List.find?_map, argT]
  cases hf : args.find? (fun x => decide (x.1 = l)) with
  | none => simp [hf]
  | some a0 => simp [hf, lenThunk]

end BoundProof

end Lemma.Ir
