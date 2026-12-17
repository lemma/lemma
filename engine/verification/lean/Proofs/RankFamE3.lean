module
public import Proofs.RankFamE1

/-! Rank preservation for `unique`, `index` and `lookup`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankFamE

theorem parseRows_mem (P : Program) :
    ∀ (fuel : Nat) (vs : List Value) (rows : List (Instance × List Value)),
      P.parseRows fuel vs = some rows →
      ∀ r ∈ rows, Value.inst r.1 ∈ vs ∧ ∀ x ∈ r.2, x ∈ vs
  | 0, vs, rows, h => by
    cases vs with
    | nil =>
      simp only [Program.parseRows, Option.some.injEq] at h
      subst h
      simp
    | cons x xs => simp [Program.parseRows] at h
  | fuel + 1, vs, rows, h => by
    cases vs with
    | nil =>
      simp only [Program.parseRows, Option.some.injEq] at h
      subst h
      simp
    | cons x xs =>
      cases x with
      | inst j =>
        simp only [Program.parseRows] at h
        obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
        by_cases hlt : xs.length < n
        · simp [hlt] at h
        · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨rest, hrest, rfl⟩ := h
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _
              (List.mem_of_mem_take hx)⟩
          · obtain ⟨h1, h2⟩ := parseRows_mem P fuel _ rest hrest r hr
            exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_drop h1),
              fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_drop (h2 x hx))⟩
      | bool _ => simp [Program.parseRows] at h
      | num _ => simp [Program.parseRows] at h
      | amt _ _ | radical _ _ => simp [Program.parseRows] at h
      | text _ => simp [Program.parseRows] at h
      | range _ _ => simp [Program.parseRows] at h
      | list _ => simp [Program.parseRows] at h
      | keyed _ => simp [Program.parseRows] at h

theorem keyedOut_val {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value} {v : Value}
    (h : keyedOut c Φ idx vs = some (.val v)) :
    (∃ b, v = .bool b) ∨ ∃ rows, c.prog.parseRows vs.length vs = some rows ∧ v = .keyed rows := by
  unfold keyedOut at h
  rcases hp : c.prog.parseRows vs.length vs with _ | rows
  · simp [hp] at h
  · rw [hp] at h
    simp only [Option.bind_some] at h
    split_ifs at h
    all_goals first
      | exact absurd rfl (violationOf_noValue (show violationOf _ = some (.val v) from h) v)
      | (simp only [Option.some.injEq, Outcome.val.injEq] at h
         subst h
         first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl, rfl⟩)

theorem lookupOut_val {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value}
    (h : lookupOut c Φ vs = some (.val v)) :
    ∃ rows vs', vs = .keyed rows :: vs' ∧ ∃ r key, (r, key) ∈ rows ∧ v = .inst r := by
  unfold lookupOut at h
  split at h
  · rename_i rows vs'
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, h⟩ := h
    refine ⟨rows, vs', rfl, ?_⟩
    split_ifs at h with hex
    · simp only [Outcome.val.injEq] at h
      obtain ⟨key, hmem, -⟩ := hex.choose_spec
      exact ⟨_, key, hmem, h.symm⟩
    · simp [Ctx.raise] at h
  · simp at h

theorem keys_val {c : Ctx} {A : Annotations} {M : Memo} {κ π : Place} (hM : MemoR c A M)
    (hκ : c.Lower A κ π) :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, Keys c M ts rs os →
      (∀ t ∈ ts, ThunkRk c A (FrameRk c A) κ t) → (∀ r ∈ rs, c.Lower A r π) →
      ∀ o ∈ os, ∀ v, o = .val v → ValRk c A (FrameRk c A) π v
  | _, _, _, .nil, _, _, o, ho, _, _ => by simp at ho
  | _, _, _, .cons hf hp hk hr, hts, hrs, o, ho, v, hv => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact forces_val hM hf (hts _ List.mem_cons_self) hκ
        (fun r hr' => hrs r (by simp [hr'])) v hv
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨r, hr', hm⟩ := gets_mem hk o ho
        subst hv
        exact readVal hM hm (hrs r (by simp [hr']))
      · exact keys_val hM hκ hr (fun t ht => hts t (List.mem_cons_of_mem _ ht))
          (fun r hr' => hrs r (by simp [hr'])) o ho v hv
  | _, _, _, .none hf hn hr, hts, hrs, o, ho, v, hv => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact (hn v hv).elim
    · exact keys_val hM hκ hr (fun t ht => hts t (List.mem_cons_of_mem _ ht))
        (fun r hr' => hrs r (by simp [hr'])) o ho v hv

theorem keyed_rows {c : Ctx} {A : Annotations} {π : Place} {vs : List Value}
    {rows : List (Instance × List Value)}
    (hall : ∀ x ∈ vs, ValRk c A (FrameRk c A) π x)
    (hp : c.prog.parseRows vs.length vs = some rows) :
    ValRk c A (FrameRk c A) π (.keyed rows) := by
  have hm := parseRows_mem _ _ _ _ hp
  refine .keyed (fun r hr => ?_) (fun r hr => ?_) (fun r hr x hx => hall x ((hm r hr).2 x hx))
  · have := hall _ (hm r hr).1
    cases this with
    | inst h _ => exact h
  · have := hall _ (hm r hr).1
    cases this with
    | inst _ hr' => exact hr'

theorem keys_all {c : Ctx} {A : Annotations} {M : Memo} {π : Place} {l : Expr} {Φ : Frame}
    {v : Value} {ts : List Thunk} {rs' : List Place} {os : List Outcome} {vs : List Value}
    (hM : MemoR c A M) (hl : M ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts)
    (hk : Keys c M ts rs' os) (hκ : c.Lower A ⟨Φ, l⟩ π) (hrs : ∀ r ∈ rs', c.Lower A r π)
    (hvs : os.mapM Outcome.value? = some vs) : ∀ x ∈ vs, ValRk c A (FrameRk c A) π x := by
  intro x hx
  exact keys_val hM hκ hk (RankFamD.valRk_asList (memoVal hM hl) hva) hrs _
    (mapM_value_mem hvs x hx) x rfl

theorem rankFam_keyed : RankFam Fam.keyed := by
  intro c A L M Φ e rs o hS hfam hπ hM hlow hstep
  refine ⟨reads_framed hM hstep, rankV_iff.mpr ?_⟩
  intro v hv
  cases e <;> try exact hfam.elim
  case unique l =>
    cases hstep with
    | unique hl hva hk ho =>
      rcases FSeek.strict_cases ho with ⟨S, hS', rfl⟩ | ⟨vs, hvs, hf⟩
      · cases hv
      · subst hv
        rcases keyedOut_val hf with ⟨b, rfl⟩ | ⟨rows, hp, rfl⟩
        · exact .bool
        · exact keyed_rows (keys_all hM hl hva hk (hlow _ List.mem_cons_self)
            (fun r hr => hlow r (List.mem_cons_of_mem _ hr)) hvs) hp
    | uniqueNone hl hn => exact (hn v hv).elim
  case index l =>
    cases hstep with
    | index hl hva hk ho =>
      rcases FSeek.strict_cases ho with ⟨S, hS', rfl⟩ | ⟨vs, hvs, hf⟩
      · cases hv
      · subst hv
        rcases keyedOut_val hf with ⟨b, rfl⟩ | ⟨rows, hp, rfl⟩
        · exact .bool
        · exact keyed_rows (keys_all hM hl hva hk (hlow _ List.mem_cons_self)
            (fun r hr => hlow r (List.mem_cons_of_mem _ hr)) hvs) hp
    | indexNone hl hn => exact (hn v hv).elim
  case lookup t ks =>
    cases hstep with
    | lookup hg ho =>
      rcases strict_vals hM hg (fun r hr => hr) hlow ho with ⟨S, hS', rfl⟩ | ⟨vs, hf, hvs⟩
      · cases hv
      · subst hv
        obtain ⟨rows, vs', rfl, r, key, hmem, rfl⟩ := lookupOut_val hf
        have := hvs _ List.mem_cons_self
        cases this with
        | keyed h1 h2 h3 => exact .inst (h1 _ hmem) (h2 _ hmem)

end RankFamE

end Lemma.Ir
