import Proofs.Analyses
import Proofs.Laws
import Proofs.Loops
import Proofs.Written
import Specification.Trees

/-! What `number` writes a tree down as (`core/src/ir/number.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program Specification

/-! ## Copies -/

theorem usizes_clone (v : alloc.vec.Vec Usize) :
    alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := vec_clone (fun _ => rfl) v

theorem path_clone (x : Path) : Path.Insts.CoreCloneClone.clone x = ok x := by
  simp [Path.Insts.CoreCloneClone.clone, Root.Insts.CoreCloneClone.clone, usizes_clone]

theorem measure_type_clone (m : MeasureType) : MeasureType.Insts.CoreCloneClone.clone m = ok m := by
  obtain ⟨f, u, o⟩ := m
  cases o <;> simp [MeasureType.Insts.CoreCloneClone.clone, Owned.Insts.CoreCloneClone.clone,
    usizes_clone, path_clone, core.clone.impls.CloneUsize.clone, lift]

theorem end_type_clone (e : EndType) : EndType.Insts.CoreCloneClone.clone e = ok e := by
  cases e <;> simp [EndType.Insts.CoreCloneClone.clone, measure_type_clone]

theorem index_type_clone (x : IndexType) : IndexType.Insts.CoreCloneClone.clone x = ok x := by
  have : alloc.vec.CloneVec.clone KeyPart.Insts.CoreCloneClone x.key = ok x.key :=
    vec_clone (fun _ => rfl) x.key
  simp [IndexType.Insts.CoreCloneClone.clone, usizes_clone, this,
    core.clone.impls.CloneUsize.clone, lift]

theorem ty_clone (t : Ty) : Ty.Insts.CoreCloneClone.clone t = ok t := by
  obtain ⟨l, b⟩ := t
  cases b <;> simp [Ty.Insts.CoreCloneClone.clone, Base.Insts.CoreCloneClone.clone, usizes_clone,
    measure_type_clone, end_type_clone, index_type_clone, core.clone.impls.CloneUsize.clone, lift]

/-! ## Parts are smaller -/

theorem listN_size {α : Type} [SizeOf α] {n : Nat} (l : Aeneas.Data.ListN.ListN α n) {a : α}
    (h : a ∈ l.toList) : sizeOf a < sizeOf l := by
  induction l with
  | nil => simp [Aeneas.Data.ListN.ListN.toList] at h
  | cons b l ih =>
    simp only [Aeneas.Data.ListN.ListN.toList, List.mem_cons] at h
    simp only [Aeneas.Data.ListN.ListN.cons.sizeOf_spec]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem vec_size {α : Type} [SizeOf α] {v : alloc.vec.Vec α} {a : α} (h : a ∈ v.val) :
    sizeOf a < sizeOf v := by
  obtain ⟨⟨n, l, b⟩⟩ := v
  have := listN_size l h
  simp only [alloc.vec.Vec.mk.sizeOf_spec, Slice.mk.sizeOf_spec]
  omega

/-! ## Terms -/

/-- As many terms as planning accepts, at most. -/
def Small (terms : alloc.vec.Vec Node) : Prop := terms.val.length ≤ planning.sizes.SIZE.val

/-- The terms written so far have room for one that shows that there is no more. -/
def Roomy (terms : alloc.vec.Vec Node) : Prop := terms.val.length ≤ ir.number.ROOM.val

theorem small_before {a b : alloc.vec.Vec Node} (h : a.val <+: b.val) (hb : Small b) : Small a :=
  Nat.le_trans h.length_le hb

@[step]
theorem added_spec {α : Type} (v : alloc.vec.Vec α) (a : α)
    (h : v.val.length ≤ ir.number.ROOM.val) :
    ir.number.added v a ⦃ r => v.val <+: r.val ∧ r.val.length ≤ ir.number.ROOM.val ∧
      (r.val.length ≤ planning.sizes.SIZE.val → r.val = v.val ++ [a]) ⦄ := by
  unfold ir.number.added
  simp only [ir.number.ROOM, planning.sizes.SIZE] at *
  split_ifs with hc
  · step as ⟨r, hr⟩
    refine ⟨hr ▸ List.prefix_append _ _, by simp [hr]; scalar_tac, fun _ => hr⟩
  · simp only [spec_ok]
    exact ⟨List.prefix_refl _, h, fun hs => by scalar_tac⟩

@[step]
theorem push_spec (terms : alloc.vec.Vec Node) (ty : Ty) (term : Term) (h : Roomy terms) :
    ir.number.push terms ty term ⦃ w => terms.val <+: w.terms.val ∧ Roomy w.terms ∧
      (Small w.terms → ∃ node, w.terms.val[w.place.val]? = some node ∧ node.term = term) ⦄ := by
  unfold ir.number.push
  simp only [ty_clone]
  unfold Roomy at h
  step as ⟨r, hp, hr, hs⟩
  refine ⟨hp, hr, ?_⟩
  intro hsm
  refine ⟨⟨ir.number.SCOPE, ty, term⟩, ?_, rfl⟩
  simp [hs hsm]

/-- What writing a tree gives. -/
def Writes (count : Nat) (terms : alloc.vec.Vec Node) (t : ir.tree.Term) (w : ir.number.Written) :
    Prop :=
  terms.val <+: w.terms.val ∧ Roomy w.terms ∧ (Small w.terms → ∀ T, TreeTerm count t T →
    ∀ p : Program, w.terms.val <+: p.terms.val → WrittenTerm p count w.place T)

/-- Writing a tree gives what it should, from any terms. -/
def Good (count : Nat) (t : ir.tree.Term) : Prop := ∀ terms, Roomy terms →
  ir.number.write terms t ⦃ w => Writes count terms t w ⦄

theorem at_prefix {α : Type} {a b : List α} (h : a <+: b) {i : Nat} {x : α}
    (hi : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨c, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
  exact hi


theorem write_list_spec (count : Nat) (list : Slice ir.tree.Term)
    (hg : ∀ t ∈ list.val, Good count t) : ∀ (n : Nat) terms (places : alloc.vec.Vec Usize),
    list.val.length - places.val.length = n → places.val.length ≤ list.val.length → Roomy terms →
    ir.number.write_list terms list places ⦃ w => terms.val <+: w.terms.val ∧ Roomy w.terms ∧
      w.places.val.length = list.val.length ∧ places.val <+: w.places.val ∧
      (Small w.terms → ∀ (i : Nat) t e T, places.val.length ≤ i → list.val[i]? = some t →
        w.places.val[i]? = some e → TreeTerm count t T → ∀ p : Program,
        w.terms.val <+: p.terms.val → WrittenTerm p count e T) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro terms places hn hl hr
    rw [ir.number.write_list]
    have : ¬ alloc.vec.Vec.len places < Slice.len list := by scalar_tac
    simp only [this, ite_false, spec_ok]
    refine ⟨List.prefix_refl _, hr, by omega, List.prefix_refl _, fun _ i t e T hi _ he => ?_⟩
    simp [List.getElem?_eq_none hi] at he
  | succ n ih =>
    intro terms places hn hl hr
    rw [ir.number.write_list]
    have hlt : places.val.length < list.val.length := by omega
    have : alloc.vec.Vec.len places < Slice.len list := by scalar_tac
    simp only [this, ite_true]
    step as ⟨t, ht⟩
    have hmem : t ∈ list.val := by simp [ht]
    have hgt := hg t hmem terms hr
    step with hgt as ⟨w, hall⟩
    obtain ⟨hp, hrw, hw⟩ := hall
    step as ⟨places', hpl⟩
    have hlen : places'.val.length = places.val.length + 1 := by simp [hpl]
    have hrec := ih w.terms places' (by omega) (by omega) hrw
    step with hrec as ⟨w', hp', hr', hl', hpp, hw'⟩
    refine ⟨hp.trans hp', hr', hl', (hpl ▸ List.prefix_append _ _).trans hpp, ?_⟩
    intro hs i t' e T hi ht' he hT p hpre
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · have h1 : places'.val[places.val.length]? = some w.place := by simp [hpl]
      have h2 := at_prefix hpp h1
      have he' : e = w.place := by rw [h2] at he; exact (Option.some.inj he).symm
      have ht'' : t' = t := by
        rw [List.getElem?_eq_getElem hlt] at ht'
        rw [ht]; exact (Option.some.inj ht').symm
      subst he' ht''
      exact hw (small_before hp' hs) T hT p (hp'.trans hpre)
    · exact hw' hs i t' e T (by omega) ht' he hT p hpre

theorem write_branches_spec (count : Nat) (list : Slice ir.tree.Branch)
    (hg : ∀ b ∈ list.val, Good count b.condition ∧ Good count b.body) :
    ∀ (n : Nat) terms (branches : alloc.vec.Vec Branch),
    list.val.length - branches.val.length = n → branches.val.length ≤ list.val.length →
    Roomy terms →
    ir.number.write_branches terms list branches ⦃ w => terms.val <+: w.terms.val ∧
      Roomy w.terms ∧ w.branches.val.length = list.val.length ∧ branches.val <+: w.branches.val ∧
      (Small w.terms → ∀ (i : Nat) b e, branches.val.length ≤ i → list.val[i]? = some b →
        w.branches.val[i]? = some e → ∀ p : Program, w.terms.val <+: p.terms.val →
        (∀ T, TreeTerm count b.condition T → WrittenTerm p count e.condition T) ∧
        (∀ T, TreeTerm count b.body T → WrittenTerm p count e.body T)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro terms branches hn hl hr
    rw [ir.number.write_branches]
    have : ¬ alloc.vec.Vec.len branches < Slice.len list := by scalar_tac
    simp only [this, ite_false, spec_ok]
    refine ⟨List.prefix_refl _, hr, by omega, List.prefix_refl _, fun _ i b e hi _ he => ?_⟩
    simp [List.getElem?_eq_none hi] at he
  | succ n ih =>
    intro terms branches hn hl hr
    rw [ir.number.write_branches]
    have hlt : branches.val.length < list.val.length := by omega
    have : alloc.vec.Vec.len branches < Slice.len list := by scalar_tac
    simp only [this, ite_true]
    step as ⟨b, hb⟩
    have hmem : b ∈ list.val := by simp [hb]
    obtain ⟨hc, hbd⟩ := hg b hmem
    have hc := hc terms hr
    step with hc as ⟨c, hall⟩
    obtain ⟨hpc, hrc, hwc⟩ := hall
    step as ⟨b', hb'⟩
    have hbb : b' = b := by rw [hb, hb']
    subst hbb
    have hbd := hbd c.terms hrc
    step with hbd as ⟨w, hall⟩
    obtain ⟨hp, hrw, hw⟩ := hall
    step as ⟨branches', hpl⟩
    have hlen : branches'.val.length = branches.val.length + 1 := by simp [hpl]
    have hrec := ih w.terms branches' (by omega) (by omega) hrw
    step with hrec as ⟨w', hp', hr', hl', hpp, hw'⟩
    refine ⟨hpc.trans (hp.trans hp'), hr', hl', (hpl ▸ List.prefix_append _ _).trans hpp, ?_⟩
    intro hs i t' e hi ht' he p hpre
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · have h1 : branches'.val[branches.val.length]? = some ⟨c.place, w.place⟩ := by simp [hpl]
      have h2 := at_prefix hpp h1
      have he' : e = ⟨c.place, w.place⟩ := by rw [h2] at he; exact (Option.some.inj he).symm
      have ht'' : t' = b' := by
        rw [List.getElem?_eq_getElem hlt] at ht'
        rw [hb]; exact (Option.some.inj ht').symm
      subst he' ht''
      have hsw := small_before hp' hs
      exact ⟨fun T hT => hwc (small_before hp hsw) T hT p (hp.trans (hp'.trans hpre)),
        fun T hT => hw hsw T hT p (hp'.trans hpre)⟩
    · exact hw' hs i t' e (by omega) ht' he p hpre

/-- Every tree is written as it should be. -/
theorem write_good (count : Nat) : ∀ (n : Nat) (t : ir.tree.Term), sizeOf t < n → Good count t := by
  intro n
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t hn terms hr
    obtain ⟨ty, form⟩ := t
    have hform : sizeOf form < n := by
      simp only [ir.tree.Term.mk.sizeOf_spec] at hn; omega
    rw [ir.number.write]
    simp only [ir.tree.Term.form._simpLemma_, ir.tree.Term.ty._simpLemma_]
    cases form with
    | Boolean b =>
      step as ⟨w, hp, hrw, hw⟩
      refine ⟨hp, hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw hs
      cases hT
      exact .boolean (at_prefix hpre hnode) hterm
    | Number q =>
      simp only [rational_clone_eq]
      step as ⟨w, hp, hrw, hw⟩
      refine ⟨hp, hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw hs
      cases hT
      exact .number (at_prefix hpre hnode) hterm
    | Read l =>
      step as ⟨w, hp, hrw, hw⟩
      refine ⟨hp, hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw hs
      cases hT with
      | parameter hl => exact .parameter (at_prefix hpre hnode) hterm hl
      | result hl => exact .result (at_prefix hpre hnode) hterm hl
    | Primitive op es =>
      have hg : ∀ t ∈ es.val, Good count t := fun t ht => ih t (by
        have := vec_size ht
        simp only [ir.tree.Form.Primitive.sizeOf_spec] at hform; omega)
      have hl := write_list_spec count (alloc.vec.Vec.deref es) (by rw [deref_val]; exact hg) _ terms
        (alloc.vec.Vec.new Usize) rfl (by simp) hr
      step with hl as ⟨list, hp, hrl, hlen, hpp, hw⟩
      step as ⟨w, hp', hrw, hw'⟩
      refine ⟨hp.trans hp', hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw' hs
      cases hT with
      | primitive hlt hts =>
        exact .primitive (at_prefix hpre hnode) hterm (by rw [deref_val] at hlen; exact hlen.trans hlt) fun i a t ha ht => by
          have hi : i < es.val.length := hlt ▸ (List.getElem?_eq_some_iff.mp ht).1
          exact hw (small_before hp' hs) i es.val[i] a t (by simp)
            (by rw [deref_val]; exact List.getElem?_eq_getElem hi) ha (hts i _ t (List.getElem?_eq_getElem hi) ht) p
            (hp'.trans hpre)
    | Junction β es =>
      have hg : ∀ t ∈ es.val, Good count t := fun t ht => ih t (by
        have := vec_size ht
        simp only [ir.tree.Form.Junction.sizeOf_spec] at hform; omega)
      have hl := write_list_spec count (alloc.vec.Vec.deref es) (by rw [deref_val]; exact hg) _ terms
        (alloc.vec.Vec.new Usize) rfl (by simp) hr
      step with hl as ⟨list, hp, hrl, hlen, hpp, hw⟩
      step as ⟨w, hp', hrw, hw'⟩
      refine ⟨hp.trans hp', hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw' hs
      cases hT with
      | junction hlt hts =>
        exact .junction (at_prefix hpre hnode) hterm (by rw [deref_val] at hlen; exact hlen.trans hlt) fun i a t ha ht => by
          have hi : i < es.val.length := hlt ▸ (List.getElem?_eq_some_iff.mp ht).1
          exact hw (small_before hp' hs) i es.val[i] a t (by simp)
            (by rw [deref_val]; exact List.getElem?_eq_getElem hi) ha (hts i _ t (List.getElem?_eq_getElem hi) ht) p
            (hp'.trans hpre)
    | Choose d bs =>
      have hgd : Good count d := ih d (by
        simp only [ir.tree.Form.Choose.sizeOf_spec] at hform; omega)
      have hg : ∀ b ∈ bs.val, Good count b.condition ∧ Good count b.body := fun b hb => by
        have hsz := vec_size hb
        obtain ⟨c, e⟩ := b
        simp only [ir.tree.Form.Choose.sizeOf_spec] at hform
        simp only [ir.tree.Branch.mk.sizeOf_spec] at hsz
        exact ⟨ih c (by omega), ih e (by omega)⟩
      have hgd := hgd terms hr
      step with hgd as ⟨d', hall⟩
      obtain ⟨hpd, hrd, hwd⟩ := hall
      have hl := write_branches_spec count (alloc.vec.Vec.deref bs) (by rw [deref_val]; exact hg) _ d'.terms
        (alloc.vec.Vec.new Branch) rfl (by simp) hrd
      step with hl as ⟨list, hp, hrl, hlen, hpp, hw⟩
      step as ⟨w, hp', hrw, hw'⟩
      refine ⟨hpd.trans (hp.trans hp'), hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw' hs
      have hsl := small_before hp' hs
      cases hT with
      | choose hd hlt hcs hbs =>
        refine .choose (at_prefix hpre hnode) hterm
          (hwd (small_before hp hsl) _ hd p (hp.trans (hp'.trans hpre))) (by rw [deref_val] at hlen; exact hlen.trans hlt) ?_ ?_
        · intro i b x hb hx
          have hi : i < bs.val.length := hlt ▸ (List.getElem?_eq_some_iff.mp hx).1
          exact (hw hsl i bs.val[i] b (by simp)
            (by rw [deref_val]; exact List.getElem?_eq_getElem hi) hb p
            (hp'.trans hpre)).1 _ (hcs i _ x (List.getElem?_eq_getElem hi) hx)
        · intro i b x hb hx
          have hi : i < bs.val.length := hlt ▸ (List.getElem?_eq_some_iff.mp hx).1
          exact (hw hsl i bs.val[i] b (by simp)
            (by rw [deref_val]; exact List.getElem?_eq_getElem hi) hb p
            (hp'.trans hpre)).2 _ (hbs i _ x (List.getElem?_eq_getElem hi) hx)
    | Veto kind m =>
      step as ⟨w, hp, hrw, hw⟩
      refine ⟨hp, hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw hs
      cases hT
      exact .veto (at_prefix hpre hnode) hterm
    | Probe a =>
      have hga := ih a (by simp only [ir.tree.Form.Probe.sizeOf_spec] at hform; omega) terms hr
      step with hga as ⟨a', hall⟩
      obtain ⟨hpa, hra, hwa⟩ := hall
      step as ⟨w, hp, hrw, hw⟩
      refine ⟨hpa.trans hp, hrw, fun hs T hT p hpre => ?_⟩
      obtain ⟨node, hnode, hterm⟩ := hw hs
      cases hT with
      | isVeto ht =>
        exact .isVeto (at_prefix hpre hnode) hterm
          (hwa (small_before hp hs) _ ht p (hp.trans hpre))

theorem good (count : Nat) (t : ir.tree.Term) : Good count t :=
  write_good count _ t (Nat.lt_succ_self _)

/-! ## Definitions -/

theorem write_default_spec (count : Nat) (terms : alloc.vec.Vec Node) (default : Option ir.tree.Term)
    (hr : Roomy terms) : ir.number.write_default terms default ⦃ w => terms.val <+: w.terms.val ∧
      Roomy w.terms ∧ (Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
        ∀ q : Option Meaning.Term,
        (match default, q with
          | none, none => True
          | some e, some t => TreeTerm count e t
          | _, _ => False) →
        match w.place, q with
          | none, none => True
          | some e, some t => WrittenTerm p count e t
          | _, _ => False) ⦄ := by
  unfold ir.number.write_default
  cases default with
  | none =>
    simp only [spec_ok]
    refine ⟨List.prefix_refl _, hr, fun _ p _ q h => ?_⟩
    cases q <;> simp_all
  | some t =>
    have hg := good count t terms hr
    step with hg as ⟨w, hall⟩
    obtain ⟨hp, hrw, hw⟩ := hall
    refine ⟨hp, hrw, fun hs p hpre q h => ?_⟩
    cases q with
    | none => simp at h
    | some T => exact hw hs T h p hpre

/-- What is written of the parameters of a definition so far. -/
structure Parameters (count : Nat) (list : List ir.tree.Parameter) (x : Nat)
    (w : ir.number.Writing) : Prop where
  terms : Roomy w.terms
  scopes : w.scopes.val.length ≤ ir.number.ROOM.val
  binders : w.«variables».val.length ≤ ir.number.ROOM.val
  outlets : w.outlets.val = []
  length : w.parameters.val.length = x
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (i : Nat) y z q, w.parameters.val[i]? = some y → list[i]? = some z →
      TreeParameter count z q → WrittenParameter p count y q

theorem variables_of_spec (declared : Ty) : ∃ v, ir.number.variables_of declared = ok v := by
  unfold ir.number.variables_of
  have h := pushed_spec (alloc.vec.Vec.new Variable) ⟨declared⟩ (by simp; scalar_tac)
  obtain ⟨v, hv, _⟩ := spec_imp_exists h
  exact ⟨v, by rw [ty_clone, bind_ok]; exact hv⟩

theorem write_parameter_spec (count : Nat) (list : List ir.tree.Parameter) (x : Nat)
    (w : ir.number.Writing) (z : ir.tree.Parameter) (h : Parameters count list x w)
    (hz : list[x]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_parameter w z ⦃ w' => w.terms.val <+: w'.terms.val ∧
      Parameters count list (x + 1) w' ⦄ := by
  have hx : x < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  have hterms := h.terms
  have hscopes := h.scopes
  have hvars := h.binders
  unfold ir.number.write_parameter
  step as ⟨own, hp1, hr1, hw1⟩
  step as ⟨given, hp2, hr2, hw2⟩
  have hd := write_default_spec count given.terms z.default hr2
  step with hd as ⟨d, hp3, hr3, hw3⟩
  simp only [ty_clone]
  step as ⟨scopes, _, hsc, _⟩
  obtain ⟨vs, hvs⟩ := variables_of_spec z.declared
  simp only [hvs]
  step as ⟨vars, _, hvr, _⟩
  step as ⟨ps, hps⟩
  have hpre : w.terms.val <+: d.terms.val := hp1.trans (hp2.trans hp3)
  refine ⟨hpre, hr3, hsc, hvr, h.outlets, by simp [hps, hlen], ?_⟩
  intro hs p hpp i y z' q hy hz' hq
  rw [hps] at hy
  rcases Nat.lt_or_ge i x with hi | hi
  · rw [List.getElem?_append_left (by omega)] at hy
    exact h.written (small_before hpre hs) p (hpre.trans hpp) i y z' q hy hz' hq
  · rw [List.getElem?_append_right (by omega)] at hy
    have hi' : i - w.parameters.val.length = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp [hk] at hy
    have : i = x := by omega
    subst this
    rw [hi'] at hy
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    rw [hz] at hz'
    cases hz'
    subst hy
    exact ⟨hq.label, hq.declared, by simp, hw3 hs p hpp q.default hq.default⟩

theorem write_parameters_spec (count : Nat) (w : ir.number.Writing) (list : Slice ir.tree.Parameter)
    (h : Parameters count list.val 0 w) :
    ir.number.write_parameters w list ⦃ w' => Parameters count list.val list.val.length w' ⦄ := by
  unfold ir.number.write_parameters ir.number.write_parameters_loop
  apply loop.spec_decr_nat (measure := fun (q : ir.number.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ Parameters count list.val q.2.val q.1)
  · rintro ⟨w, x⟩ ⟨hx, hw⟩
    simp only at hx hw ⊢
    unfold ir.number.write_parameters_loop.body
    simp only
    split_ifs with hc
    · have hlt : x.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      have hs := write_parameter_spec count list.val x.val w z hw (by simp [hz, hlt])
        list.property
      step with hs as ⟨w', _, hw'⟩
      step as ⟨x', hx'⟩
      refine ⟨by scalar_tac, by rw [hx']; exact hw', by scalar_tac⟩
    · simp only [spec_ok]
      have : x.val = list.val.length := by scalar_tac
      rw [← this]; exact hw
  · exact ⟨by simp, h⟩

/-- What is written of the results of a definition so far, after its parameters. -/
structure Outlets (count : Nat) (start : ir.number.Writing) (list : List ir.tree.Outlet) (i : Nat)
    (w : ir.number.Writing) : Prop where
  before : start.terms.val <+: w.terms.val
  terms : Roomy w.terms
  parameters : w.parameters = start.parameters
  length : w.outlets.val.length = i
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y z, w.outlets.val[j]? = some y → list[j]? = some z →
      y.label = z.label ∧ ∀ T, TreeTerm count z.body T → WrittenTerm p count y.body T

theorem write_outlet_spec (count : Nat) (start : ir.number.Writing) (list : List ir.tree.Outlet)
    (i : Nat) (w : ir.number.Writing) (z : ir.tree.Outlet) (h : Outlets count start list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_outlet w z ⦃ w' => Outlets count start list (i + 1) w' ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  unfold ir.number.write_outlet
  have hg := good count z.body w.terms h.terms
  step with hg as ⟨b, hall⟩
  obtain ⟨hp, hr, hw⟩ := hall
  simp only [ty_clone]
  step as ⟨os, hos⟩
  refine ⟨h.before.trans hp, hr, h.parameters, by simp [hos, hlen], ?_⟩
  intro hs p hpp j y z' hy hz'
  rw [hos] at hy
  rcases Nat.lt_or_ge j i with hj | hj
  · rw [List.getElem?_append_left (by omega)] at hy
    exact h.written (small_before hp hs) p (hp.trans hpp) j y z' hy hz'
  · rw [List.getElem?_append_right (by omega)] at hy
    have hj' : j - w.outlets.val.length = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp [hk] at hy
    have : j = i := by omega
    subst this
    rw [hj'] at hy
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    rw [hz] at hz'
    cases hz'
    subst hy
    exact ⟨rfl, fun T hT => hw hs T hT p hpp⟩

theorem write_outlets_spec (count : Nat) (start w : ir.number.Writing)
    (list : Slice ir.tree.Outlet) (h : Outlets count start list.val 0 w) :
    ir.number.write_outlets w list ⦃ w' => Outlets count start list.val list.val.length w' ⦄ := by
  unfold ir.number.write_outlets ir.number.write_outlets_loop
  apply loop.spec_decr_nat (measure := fun (q : ir.number.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ Outlets count start list.val q.2.val q.1)
  · rintro ⟨w, i⟩ ⟨hi, hw⟩
    simp only at hi hw ⊢
    unfold ir.number.write_outlets_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      have hs := write_outlet_spec count start list.val i.val w z hw (by simp [hz, hlt])
        list.property
      step with hs as ⟨w', hw'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, by rw [hi']; exact hw', by scalar_tac⟩
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hw
  · exact ⟨by simp, h⟩

theorem number_spec (t : ir.tree.Definition) : ir.number.number t ⦃ p => ∀ D, TreeDefinition t D →
    p.terms.val.length ≤ planning.sizes.SIZE.val →
    ∃ d, p.definitions.val[p.root.val]? = some d ∧ WrittenDefinition p d D ⦄ := by
  unfold ir.number.number
  have hscopes : ir.number.first_scopes ⦃ v => v.val.length = 3 ⦄ := by
    unfold ir.number.first_scopes
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp [hc, hb, ha]
  have hvars : ir.number.first_variables ⦃ v => v.val.length = 3 ⦄ := by
    unfold ir.number.first_variables
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp [hc, hb, ha]
  step with hscopes as ⟨scopes, hsc⟩
  step with hvars as ⟨vars, hvr⟩
  have hps := write_parameters_spec t.parameters.val.length
    ⟨alloc.vec.Vec.new Node, scopes, vars, alloc.vec.Vec.new Parameter, alloc.vec.Vec.new Outlet⟩
    (alloc.vec.Vec.deref t.parameters)
    { terms := by simp [Roomy]
      scopes := by simp [ir.number.ROOM, hsc]
      binders := by simp [ir.number.ROOM, hvr]
      outlets := by simp
      length := by simp
      written := by simp }
  step with hps as ⟨w, hw⟩
  have hos := write_outlets_spec t.parameters.val.length w w (alloc.vec.Vec.deref t.outlets)
    ⟨List.prefix_refl _, hw.terms, rfl, by simp [hw.outlets], by simp [hw.outlets]⟩
  step with hos as ⟨w', hw'⟩
  unfold ir.number.written
  step as ⟨ds, hds⟩
  intro D hD hs
  refine ⟨_, by simp [hds]; rfl, ?_, ?_⟩
  · have hl : w'.parameters.val.length = t.parameters.val.length := by
      rw [hw'.parameters, hw.length, deref_val]
    simp only [hl]
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.parameters
    refine List.forall₂_iff_get.mpr ⟨hl.trans hlen, fun i h1 h2 => ?_⟩
    have hi : i < t.parameters.val.length := by omega
    refine hw.written (small_before hw'.before hs) _ hw'.before i _ t.parameters.val[i] _ ?_ ?_
      (hall i hi h2)
    · rw [← hw'.parameters]; simp
    · rw [deref_val]; simp
  · have hl : w'.parameters.val.length = t.parameters.val.length := by
      rw [hw'.parameters, hw.length, deref_val]
    simp only [hl]
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.results
    have hlo : w'.outlets.val.length = t.outlets.val.length := by
      rw [hw'.length, deref_val]
    refine List.forall₂_iff_get.mpr ⟨hlo.trans hlen, fun i h1 h2 => ?_⟩
    have hi : i < t.outlets.val.length := by omega
    obtain ⟨hlabel, hbody⟩ := hw'.written hs
      ⟨ds, alloc.vec.Vec.new Family, alloc.vec.Vec.new Implicit, w'.scopes, w'.«variables», w'.terms,
        0#usize, alloc.vec.Vec.new Usize⟩ (List.prefix_refl _) i (w'.outlets.val[i])
      t.outlets.val[i] (by simp) (by rw [deref_val]; simp)
    obtain ⟨hl', ht'⟩ := hall i hi h2
    exact ⟨by simpa [hlabel] using hl', hbody _ ht'⟩

theorem number_answers : NumberAnswers := fun t => by
  obtain ⟨p, hp, _⟩ := spec_imp_exists (number_spec t)
  exact ⟨p, hp⟩

theorem number_writes : NumberWrites := fun t p D hp hD hs => by
  obtain ⟨p', hp', h⟩ := spec_imp_exists (number_spec t)
  rw [hp] at hp'
  obtain rfl : p = p' := by simpa using hp'
  exact h D hD hs

theorem tree_means : TreeMeans := by
  intro t p rk limits plan request answer d D σ κ ht h hi ha hD hd hσ hκ
  obtain ⟨-, -, hp, -, -⟩ := plan_accepts h
  have hsized : p.terms.val.length ≤ planning.sizes.SIZE.val := by
    simpa [planning.sizes.SIZE] using hp.size.terms
  obtain ⟨d', hd', hw⟩ := number_writes t p D ht hD hsized
  rw [hd] at hd'
  cases hd'
  exact eval_means p rk limits plan request answer d D σ κ h hi ha hd hw hσ hκ

end Lemma.Proofs
