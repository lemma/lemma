module
public import Proofs.QueryOutcomeChainClosure
public import Proofs.RequiredInputs
public import Proofs.QueryDemandRunLoop

/-! No representative choice or renaming is needed by widening when
every list input has a fallback. The accepting world is separate. -/

@[expose] public section

namespace Lemma.Ir.ListsNeverMissing

open Demand

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {T : List Key} {π ρ : Place}

theorem empty_table (lists : ListsNeverMissing c.prog c.ann)
    (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (run : Run (c.widening A L) (fun t => Asked (c.widening A L) t e.place) T) : T = [] := by
  have roots := goodMet_roots (run_query hs ht he run).1
  cases T with
  | nil => rfl
  | cons r rs =>
    obtain ⟨_,hr⟩ := roots r (List.mem_cons_self ..)
    exact (lists.no_widening_root hr).elim

theorem asked_concrete (lists : ListsNeverMissing c.prog c.ann)
    (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (run : Run (c.widening A L) (fun t => Asked (c.widening A L) t e.place) T)
    (ask : Asked (c.widening A L) T e.place π) (n : Nat) :
    ¬ RootAt π.frame.instance.path n := by
  intro root
  obtain ⟨_,cls,rep,_,raw,_⟩ := run_query hs ht he run
  have reg := region_demRaw (env_widening hs) cls rep
    (QueryDepthW.Rank.answer_good_widening hs _ ht e he)
    (entry_region_widening hs ht he) (raw _ ask)
  obtain ⟨_,hr⟩ := reg.instance'.holds.2.1 n root
  exact lists.no_widening_root hr

private theorem fixed {w : World} (h : Demand.Done w [] π ρ) : ρ = π := by
  obtain ⟨_,loop,_⟩ := h
  cases loop with
  | refl => rfl
  | step _ _ h _ _ =>
    obtain ⟨_,mem,_⟩ := h
    contradiction

/-- The full set of possible requests to ensure is precisely the closure
of the entry under ordinary demands, including unit walks. -/
theorem asked_iff (lists : ListsNeverMissing c.prog c.ann)
    (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (run : Run (c.widening A L) (fun t => Asked (c.widening A L) t e.place) T) :
    Asked (c.widening A L) T e.place π ↔
      Relation.ReflTransGen (Demands (c.widening A L)) e.place π := by
  have empty := lists.empty_table hs ht he run
  subst T
  constructor
  · intro ask
    induction ask with
    | entry => exact .refl
    | walk h loop first _ _ =>
      cases loop with
      | refl => exact (lists.asked_concrete hs ht he run h _ first.1).elim
      | step _ _ hi _ _ =>
        obtain ⟨_,mem,_⟩ := hi
        contradiction
    | demand _ done demand ih =>
      rw [fixed done] at demand
      exact .tail ih demand
    | global _ done read resolved ih =>
      rw [fixed done] at read
      rw [fixed resolved]
      exact .tail ih (.read (Ren.openRead_mayRead read))
  · intro reach
    induction reach with
    | refl => exact .entry
    | tail _ demand ih =>
      exact .demand ih ⟨0,.refl,fun n root => (lists.asked_concrete hs ht he run ih n root).elim⟩ demand


private theorem concrete_prefix {a b : Key}
    (h : ∀ n, ¬ RootAt (a ++ b) n) : ∀ n, ¬ RootAt a n :=
  fun n hr => h n ((rootAt_append hr.le_length).mpr hr)

/-- A pattern without unknown rows matches at most one legal site.
Position markers in an application body are not row positions. -/
theorem match_site {P : Program} {ev : Evidence} {q : Key} {d : Nat} (site : Site P ev q d)
    {p : Key} (hm : Key.Matches p q) (h : ∀ n, ¬ RootAt p n) : p = q := by
  induction site generalizing p with
  | root => cases hm; rfl
  | @app k d n f args hs ha ih =>
    obtain ⟨a,s,rfl,matchA,matchS⟩ := matches_snoc_right hm
    have nonzero : s ≠ .position 0 := by
      rintro rfl
      obtain ⟨_,bad,_⟩ := matchS
      cases bad
    rw [ih matchA (concrete_prefix h), Segment.eq_of_matches nonzero matchS]
  | @row k d l f j D m hs hd hm' hg ht hj ih =>
    have pair : Key.Matches p ((k ++ [.label l]) ++ [.position j]) := by simpa using hm
    obtain ⟨b,t,rfl,matchB,matchT⟩ := matches_snoc_right pair
    obtain ⟨a,s,rfl,matchA,matchS⟩ := matches_snoc_right matchB
    have nonzero : s ≠ .position 0 := by
      rintro rfl
      obtain ⟨_,bad,_⟩ := matchS
      cases bad
    have eq := Segment.eq_of_matches nonzero matchS
    subst s
    have pos : t ≠ .position 0 := by
      rintro rfl
      apply h (a.length + 2)
      refine ⟨by omega,l,?_,?_⟩
      · simp
      · simp
    rw [ih matchA (concrete_prefix (concrete_prefix h)), Segment.eq_of_matches pos matchT]
    simp

theorem needed_at_site (lists : ListsNeverMissing c.prog c.ann)
    (hs : Setup c A L) (ht : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {k : Key} (key : c.evidence.KeyOf c.prog k) :
    Needed c A L e.place k ↔
      ∃ Φ l, Pending (c.widening A L) e.place ⟨Φ, .given l none⟩ ∧
        Φ.instance.argument l = none ∧ Φ.keyOf l = k ∧ c.req k = none := by
  obtain ⟨p,r,d,D,m,rfl,site,_⟩ := key
  have hsit := (c.sitesRight p d).mp site
  constructor
  · rintro ⟨Φ,l,pend,hb,matchKey,missing⟩
    obtain ⟨a,b,eq,ha,hb'⟩ := Ren.matches_append matchKey
    obtain ⟨t,rfl,ht'⟩ := Ren.matches_one hb'
    rw [Ren.seg_label ht'] at eq
    obtain ⟨rfl,last⟩ := List.append_inj' eq rfl
    cases last
    exact ⟨Φ,r,pend,hb,congrArg (fun path : Key => path ++ [Segment.label r])
      (match_site hsit ha (lists.pending_concrete hs ht he pend)),missing⟩
  · rintro ⟨Φ,l,pend,hb,eq,missing⟩
    refine ⟨Φ,l,pend,hb,?_,missing⟩
    rw [eq]
    exact Key.matches_self (by simp [OutcomeChain.site_noZero hsit])

end Lemma.Ir.ListsNeverMissing
