module
public import Proofs.Query.RustWorldCanon

/-! Part C9a of goal 5, continued: the premise `CanonModel` of `canonicalize_spec` from the run of
the model (`run_query`, `run_must` of `Proofs/QueryDemandRunLoop.lean`).

The set of tables is that of the run with the place asked for: `G T := Run w Ask T ∧ Ask T ρ`. A turn
of the loop meets a root at a state of the loop of `ρ`, so the table with it is a table of the run
(`Run.meet`), under which `ρ` is still asked for (`asked_ins`); at that table the run gives what the
Rust checks: the root is at a site, a root (reached when the world widens), the place below it; its
representative is of its class (`ClassChoice.rep`), whose swap is a renaming (`Env.wlaws`). The place
that the loop ends at is its own end: the roots up to `start` are the first of the table with their
keys (`FixedIn`, kept by every turn, `fixedIn_next`), so the loop from it meets each of them as its
own representative. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The end of the loop is its own end -/

/-- Every turn keeps the roots up to `start` the first of the table with their keys. -/
theorem loop_fixedIn {T : List Key} (hG : GoodMet w T) {s s' : Nat} {π π' : Place}
    (h : Loop w T s π s' π') : FixedIn w T s (Place.path π) → FixedIn w T s' (Place.path π') := by
  induction h with
  | refl => exact id
  | step hf _ hin _ _ ih => exact fun hfx => ih (fixedIn_next hG hf hfx hin)

/-- From a place whose roots up to `s` are the first of the table with their keys, and none after
`s`, the loop from any `t` ends at the place itself. -/
theorem loop_self (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {c : Place} {s : Nat}
    (hfx : FixedIn w T s (Place.path c)) (hroots : ∀ n, RootAt (Place.path c) n → n ≤ s) :
    ∀ m t, (Place.path c).length - t ≤ m →
      ∃ s', Loop w T t c s' c ∧ ∀ n, RootAt (Place.path c) n → n ≤ s' := by
  intro m
  induction m with
  | zero =>
    intro t ht
    refine ⟨t, .refl, fun n hn => ?_⟩
    have := hn.le_length
    omega
  | succ m ih =>
    intro t ht
    by_cases hex : ∃ n, RootAt (Place.path c) n ∧ t < n
    · let n := Nat.find hex
      have hn : RootAt (Place.path c) n ∧ t < n := Nat.find_spec hex
      have hf : FirstRoot (Place.path c) t n :=
        ⟨hn.1, hn.2, fun n' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
      have hle := hn.1.le_length
      have hfind := hfx n hn.1 (hroots n hn.1)
      have hmem := List.mem_of_find?_eq_some hfind
      have hk0 := List.find?_some hfind
      have hsame : SameKey w ((Place.path c).take n) ((Place.path c).take n) :=
        of_decide_eq_true hk0
      have hin : InT w T ((Place.path c).take n) := ⟨_, hmem, hsame⟩
      have he : firstMet w T ((Place.path c).take n) = (Place.path c).take n := firstMet_find hfind
      obtain ⟨⟨dd, hR⟩, -, -⟩ := hG _ hmem
      have hs : Sited w ((Place.path c).take n) := sited_iff.mpr ⟨dd, isRoot_site E hR⟩
      have hlen : ((Place.path c).take n).length = n := by simp; omega
      obtain ⟨s', hl, hr⟩ := ih n (by omega)
      refine ⟨s', .step hf hs hin (fun h => absurd he h) ?_, hr⟩
      rw [next_self he, he, hlen]
      exact hl
    · refine ⟨t, .refl, fun n hn => ?_⟩
      by_contra hc
      exact hex ⟨n, hn, by omega⟩

/-- **The place that the loop ends at is its own end** (`self.canon[c] = Some(c)`). -/
theorem done_self (E : Demand.Env w A L) {T : List Key} (hG : GoodMet w T) {ρ c : Place}
    (h : Done w T ρ c) : Done w T c c := by
  obtain ⟨s, hl, hroots⟩ := h
  have hfx := loop_fixedIn hG hl (fixedIn_zero T _)
  obtain ⟨s', hl', hr'⟩ := loop_self E hG hfx hroots _ 0 le_rfl
  exact ⟨s', hl', hr'⟩

/-! ## `CanonModel` -/

/-- The facts of a state from what the run gives at the table with the root met. -/
theorem stateFacts_of (E : Demand.Env w A L) {wid : Bool} {T : List Key} {π : Place} {n : Nat}
    (hch : ClassChoice w (firstMet w (ins w T ((Place.path π).take n))))
    (hs : ∃ d, w.ctx.evidence.site (Demand.zeroToOne ((Place.path π).take n)) = some d)
    {dd : Nat} (hR : IsRoot w ((Place.path π).take n) dd)
    (hreach : wid = true → Ren.Reached w ((Place.path π).take n) dd)
    (hb : oP (Below ((Place.path π).take n) ((Place.path π).take n)) π) :
    StateFacts w wid T π n := by
  refine ⟨hs, fun hw dd' hdd' => ?_, hb, fun _ => ?_⟩
  · have e := isRoot_site E hR
    rw [e] at hdd'
    cases hdd'
    exact hreach hw
  · have hO := hch.rep _ dd hR
    exact ⟨⟨dd, hO⟩, E.wlaws hO, oF_mono (fun k hk => hk.elim Or.inl Or.inl) hb⟩

variable {c : Lemma.Ir.Ctx} {es : List Entry} {e : Entry}

/-- **`CanonModel` of `query`** (the widening world), for a place asked for, over the tables of the
run under which it is asked for. -/
theorem canonModel_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (ρ : Place) :
    CanonModel (c.widening A L) true
      (fun T => Demand.Run (c.widening A L) (fun T ρ => Asked (c.widening A L) T e.place ρ) T ∧
        Asked (c.widening A L) T e.place ρ) ρ := by
  have E := env_widening hS
  refine ⟨fun T π s n hG hl hf => ?_, fun T c' hG hd => ?_⟩
  · have hR' := Demand.Run.meet hG.1 hG.2 hl hf
    have hA' := asked_ins (R := (Place.path π).take n) hG.2
    obtain ⟨-, hch, -, -, -, -, hlast⟩ := run_query hS hT he hR'
    obtain ⟨hs, ⟨dd, hIs, hreach⟩, hb⟩ := hlast ρ π s n hA' (loop_ins hl) hf
    exact ⟨stateFacts_of E hch hs hIs (fun _ => hreach) hb, hR', hA'⟩
  · exact done_self E (run_query hS hT he hG.1).1 hd

/-- **`CanonModel` of `must`** (the accepting world), for a place asked for, over the tables of the
run under which it is asked for. -/
theorem canonModel_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (ρ : Place) :
    CanonModel (c.accepting A L) false
      (fun T => Demand.Run (c.accepting A L) (fun T ρ => AskedM (c.accepting A L) T e.place ρ) T ∧
        AskedM (c.accepting A L) T e.place ρ) ρ := by
  have E := env_accepting hS
  refine ⟨fun T π s n hG hl hf => ?_, fun T c' hG hd => ?_⟩
  · have hR' := Demand.Run.meet hG.1 hG.2 hl hf
    have hA' := askedM_ins (R := (Place.path π).take n) hG.2
    obtain ⟨-, hch, -, -, -, -, hlast⟩ := run_must hS hT he hR'
    obtain ⟨hs, ⟨dd, hIs⟩, hb⟩ := hlast ρ π s n hA' (loop_ins hl) hf
    exact ⟨stateFacts_of E hch hs hIs (fun h => absurd h (by simp)) hb, hR', hA'⟩
  · exact done_self E (run_must hS hT he hG.1).1 hd

end Lemma.Link.QueryWorld
