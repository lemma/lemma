module
public import Proofs.Query.RoomCountCntMustSplitCarrier

/-! Indexed producers of pending elements in the original total answer. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- Each step either creates the thunk or identifies the earlier list containing it. -/
inductive ItemProducer (P : Program) (es : List Entry) (i : Nat) (y : Expr) : Frame → Place → Prop where
  | literal {Φ : Frame} {xs : List Expr} {ty : Elem} {k : Nat}
      (item : xs[k]? = some y) : ItemProducer P es i y Φ ⟨Φ, .list xs ty⟩
  | map {Φ : Frame} {src : Expr} {t : Thunk} {k : Nat}
      (selects : SelectedEntry es Φ (.map src y) t (k + 1)) :
      ItemProducer P es i y (Φ.extend (.map src y) t (k + 1)) ⟨Φ, .map src y⟩
  | part {Φ : Frame} {x p : Expr} {k h : Nat} (part : x.parts[k]? = some p)
      (flow : (∃ a b, x = .append a b) ∨ (∃ d bs ty, x = .choose d bs ty ∧
        (k = 0 ∨ ∃ n < bs.length, k = 2 * n + 2)) ∨ SubOf x = some p ∧ k = 0)
      (earlier : h < i) (item : ListItemAt es h ⟨Φ,p⟩ (.pending y Θ)) : ItemProducer P es i y Θ ⟨Φ,x⟩
  | fallback {Φ : Frame} {l h : Nat} {f : Expr} (earlier : h < i)
      (item : ListItemAt es h ⟨Φ,f⟩ (.pending y Θ)) : ItemProducer P es i y Θ ⟨Φ,.given l (some f)⟩
  | argument {Φ Ψ : Frame} {l h : Nat} {fb : Option Expr} {x : Expr}
      (bound : Φ.instance.argument l = some (.pending x Ψ)) (earlier : h < i)
      (item : ListItemAt es h ⟨Ψ,x⟩ (.pending y Θ)) : ItemProducer P es i y Θ ⟨Φ,.given l fb⟩
  | named {Φ : Frame} {l h : Nat} {D : Definition} {m : MemberDecl}
      (hd : P.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (earlier : h < i) (item : ListItemAt es h ⟨Φ.instance.frame l,m.expr⟩ (.pending y Θ)) :
      ItemProducer P es i y Θ ⟨Φ,.name l⟩
  | project {Φ : Frame} {p : Expr} {l h : Nat} {ds : Finset Nat} {ty : Ty}
      {j : Instance} {D : Definition} {m : MemberDecl}
      (operand : Memo.ofEntries es ⟨Φ,p⟩ = some (.val (.inst j)))
      (hd : P.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (earlier : h < i) (item : ListItemAt es h ⟨j.frame l,m.expr⟩ (.pending y Θ)) :
      ItemProducer P es i y Θ ⟨Φ,.project p l ds ty⟩

theorem ListItemAt.producer (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {i : Nat} {π : Place} {y : Expr} {Θ : Frame} (item : ListItemAt es i π (.pending y Θ)) :
    ItemProducer c.prog es i y Θ π := by
  obtain ⟨e, v, ts, k, he, whereAt, hv, hl, ht⟩ := item.entry
  have he' := List.mem_of_getElem? he
  have good := answer_good_widening hS (chOf c A L) hT e he'
  have value := OutcomeChain.ReachHold.entries_mayOut_widening hS hT i e he
  rw [whereAt, hv] at value
  rw [whereAt] at good
  have notElem : ¬ ElemExpr π.expr := fun h =>
    Option.some_ne_none _ (hl.symm.trans (elemExpr_noList (famW_widening hS).hyp good h value))
  have step := hT.1.2 i e he
  rw [whereAt, hv] at step
  have earlier {π' : Place} {v' : Value} {ts' : List Thunk}
      (read : Memo.ofEntries (es.take i) π' = some (.val v'))
      (list : v'.asList? = some ts') (atItem : .pending y Θ ∈ ts') :
      ∃ h < i, ListItemAt es h π' (.pending y Θ) := by
    obtain ⟨h, r, lt, index, loc, val⟩ := Memo.ofEntries_take read
    obtain ⟨k', hk⟩ := List.mem_iff_getElem?.mp atItem
    exact ⟨h, lt, r, v', ts', k', index, loc, val, list, hk⟩
  have mem := List.mem_of_getElem? ht
  generalize e.reads = rs at step
  cases step <;> try exact (notElem trivial).elim
  case «name» hd hm read =>
    obtain ⟨_, lt, it⟩ := earlier read hl mem
    exact .named hd hm lt it
  case project op hd hm read =>
    obtain ⟨_, lt, it⟩ := earlier read hl mem
    obtain ⟨_, r, _, ri, rp, rv⟩ := Memo.ofEntries_take op
    exact .project (by rw [← rp, ← rv]; exact Memo.ofEntries_of_mem hT.1.1 (List.mem_of_getElem? ri)) hd hm lt it
  case givenBound bound force =>
    cases force with
    | ready => obtain ⟨_, _, eq⟩ := good_argument good bound; cases eq
    | pending read =>
      obtain ⟨_, lt, it⟩ := earlier read hl mem
      exact .argument bound lt it
  case givenSupplied bound hd hm req supplied =>
    rcases givenSupplied_lists (fb := ‹Option Expr›) (w := c.widening A L) bound hd hm req supplied hl with rows | scalar
    · obtain ⟨_, eq⟩ := givenRows_ready rows hl _ mem
      cases eq
    · obtain ⟨_, eq, _⟩ := scalar _ mem
      cases eq
  case givenFallback bound req read =>
    obtain ⟨_, lt, it⟩ := earlier read hl mem
    exact .fallback lt it
  case choose choose =>
    rcases chooses_out choose with ⟨p, _, read, frame, branch⟩ | no
    · obtain ⟨_, lt, it⟩ := earlier read hl mem
      obtain ⟨Ψ,x⟩ := p
      dsimp only at frame branch
      subst Ψ
      rcases branch with rfl | branch
      · exact .part (k := 0) rfl (Or.inr (Or.inl ⟨_, _, _, rfl, Or.inl rfl⟩)) lt it
      · rw [List.map_reverse, List.mem_reverse] at branch
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp branch
        obtain ⟨n, index⟩ := List.mem_iff_getElem?.mp hb
        exact .part (by rw [choose_parts, index]; rfl)
          (Or.inr (Or.inl ⟨_, _, _, rfl, Or.inr ⟨n, (List.getElem?_eq_some_iff.mp index).1, rfl⟩⟩)) lt it
    · exact (no _ rfl).elim
  case list =>
    simp only [Value.asList?, Option.some.injEq] at hl
    subst ts
    rw [List.getElem?_map] at ht
    obtain ⟨_, index, eq⟩ := Option.map_eq_some_iff.mp ht
    cases eq
    exact .literal index
  case map read ls =>
    simp only [Value.asList?, Option.some.injEq] at hl
    subst ts
    rw [List.getElem?_mapIdx] at ht
    obtain ⟨t, index, eq⟩ := Option.map_eq_some_iff.mp ht
    cases eq
    obtain ⟨_, r, _, ri, rp, rv⟩ := Memo.ofEntries_take read
    exact .map ⟨_, _, rfl, r, List.mem_of_getElem? ri, rp, _, _, k, rv, ls, index, rfl⟩
  case append reads op =>
    obtain ⟨x, y', rfl, rx, ry⟩ := gets_pair reads
    obtain ⟨vs, vals, res⟩ := strict_val_of op
    obtain ⟨a, b, rfl, rfl, rfl⟩ := mapM_pair vals
    obtain ⟨_, _, eq, _, _, ha, hb, sub⟩ := appendOut_mem res hl
    cases eq
    rcases sub _ mem with left | right
    · obtain ⟨_, lt, it⟩ := earlier rx ha left
      exact .part (k := 0) rfl (Or.inl ⟨_, _, rfl⟩) lt it
    · obtain ⟨_, lt, it⟩ := earlier ry hb right
      exact .part (k := 1) rfl (Or.inl ⟨_, _, rfl⟩) lt it
  case filter read ls _ op | sort read ls _ op =>
    obtain ⟨_, _, res⟩ := strict_val_of op
    simp only [Option.some.injEq, Outcome.val.injEq] at res
    subst v
    simp only [Value.asList?, Option.some.injEq] at hl
    subst ts
    obtain ⟨_, lt, it⟩ := earlier read ls (by first | exact FIter.keep_mem mem | exact FIter.sortThunks_mem mem)
    exact .part (k := 0) rfl (Or.inr (Or.inr ⟨rfl,rfl⟩)) lt it
  case top reads op =>
    obtain ⟨_, _, rfl, rx, _⟩ := gets_pair reads
    obtain ⟨_, vals, res⟩ := strict_val_of op
    obtain ⟨_, _, rfl, rfl, rfl⟩ := mapM_pair vals
    obtain ⟨_, _, eq, _, ls, sub⟩ := topOut_mem res hl
    cases eq
    obtain ⟨_, lt, it⟩ := earlier rx ls (sub _ mem)
    exact .part (k := 0) rfl (Or.inr (Or.inr ⟨rfl,rfl⟩)) lt it
  case index _ _ _ op =>
    obtain ⟨_, _, res⟩ := strict_val_of op
    obtain ⟨_, _, _, _, eq⟩ := keyedOut_rows res hl mem
    cases eq
  case sizeOf _ _ _ _ op => exact (Option.some_ne_none _ (hl.symm.trans (sizeOut_noList op))).elim
  all_goals first
    | exact (‹Outcome.NoValue (.val _)› _ rfl).elim
    | obtain ⟨_, _, res⟩ := strict_val_of ‹_›; exact (raise_not_val _ _ _ _ (Option.some.inj res)).elim

end Lemma.Link.RoomCount.MustSplit
