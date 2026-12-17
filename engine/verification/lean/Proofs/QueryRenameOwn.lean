module
public import Proofs.QueryRenameFns

/-! The places of a region: every instance in a place, a thunk or a value is
at a key that `K` holds (below the root of the region), recursively through arguments, binders and
values, and every keyed table in it has distinct rows. A rule at such a place reads such places, and
gives such values (`QueryRenameStep.lean`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

section

variable (K : Key → Prop)

mutual

def oV : Value → Prop
  | .bool _ => True
  | .num _ => True
  | .radical _ _ => True
  | .amt _ _ => True
  | .text _ => True
  | .range a b => oV a ∧ oV b
  | .list ts => oTs ts
  | .inst i => oI i
  | .keyed rows => oRows rows ∧ Distinct rows

def oT : Thunk → Prop
  | .ready v => oV v
  | .pending _ Φ => oF Φ

def oI : Instance → Prop
  | .mk _ p args => K p ∧ oArgs args

def oF : Frame → Prop
  | .mk i bs _ => oI i ∧ oBs bs

def oTs : List Thunk → Prop
  | [] => True
  | t :: ts => oT t ∧ oTs ts

def oArgs : List (Nat × Thunk) → Prop
  | [] => True
  | a :: as => oT a.2 ∧ oArgs as

def oBs : List ((Thunk × Nat) × Expr) → Prop
  | [] => True
  | b :: bs => oT b.1.1 ∧ oBs bs

def oRows : List (Instance × List Value) → Prop
  | [] => True
  | r :: rs => (oI r.1 ∧ oVs r.2) ∧ oRows rs

def oVs : List Value → Prop
  | [] => True
  | v :: vs => oV v ∧ oVs vs

end

/-- A place of the region: its frame is. -/
def oP (π : Place) : Prop := oF K π.frame

/-- An outcome of the region: its value is; a violation always. -/
def oO (o : Outcome) : Prop := ∀ v, o = .val v → oV K v

theorem oTs_iff (ts : List Thunk) : oTs K ts ↔ ∀ t ∈ ts, oT K t := by
  induction ts with
  | nil => simp [oTs]
  | cons t ts ih => simp [oTs, ih]

theorem oArgs_iff (as : List (Nat × Thunk)) : oArgs K as ↔ ∀ a ∈ as, oT K a.2 := by
  induction as with
  | nil => simp [oArgs]
  | cons a as ih => simp [oArgs, ih]

theorem oBs_iff (bs : List ((Thunk × Nat) × Expr)) : oBs K bs ↔ ∀ b ∈ bs, oT K b.1.1 := by
  induction bs with
  | nil => simp [oBs]
  | cons b bs ih => simp [oBs, ih]

theorem oVs_iff (vs : List Value) : oVs K vs ↔ ∀ v ∈ vs, oV K v := by
  induction vs with
  | nil => simp [oVs]
  | cons v vs ih => simp [oVs, ih]

theorem oRows_iff (rows : List (Instance × List Value)) :
    oRows K rows ↔ ∀ r ∈ rows, oI K r.1 ∧ ∀ v ∈ r.2, oV K v := by
  induction rows with
  | nil => simp [oRows]
  | cons r rs ih => simp [oRows, ih, oVs_iff]

@[simp] theorem oV_list (ts : List Thunk) : oV K (.list ts) ↔ ∀ t ∈ ts, oT K t := by
  simp [oV, oTs_iff]

@[simp] theorem oV_inst (i : Instance) : oV K (.inst i) ↔ oI K i := by simp [oV]

@[simp] theorem oV_range (a b : Value) : oV K (.range a b) ↔ oV K a ∧ oV K b := by simp [oV]

@[simp] theorem oV_keyed (rows : List (Instance × List Value)) :
    oV K (.keyed rows) ↔ (∀ r ∈ rows, oI K r.1 ∧ ∀ v ∈ r.2, oV K v) ∧ Distinct rows := by
  simp [oV, oRows_iff]

@[simp] theorem oT_ready (v : Value) : oT K (.ready v) ↔ oV K v := by simp [oT]

@[simp] theorem oT_pending (e : Expr) (Φ : Frame) : oT K (.pending e Φ) ↔ oF K Φ := by simp [oT]

@[simp] theorem oI_mk (d : Nat) (p : Key) (args : List (Nat × Thunk)) :
    oI K (.mk d p args) ↔ K p ∧ ∀ a ∈ args, oT K a.2 := by simp [oI, oArgs_iff]

theorem oI_path {i : Instance} (h : oI K i) : K i.path := by
  cases i; simp [Instance.path] at h ⊢; exact h.1

theorem oI_arg {i : Instance} (h : oI K i) {l : Nat} {t : Thunk} (ht : i.argument l = some t) :
    oT K t := by
  cases i with
  | mk d p args =>
    simp only [Instance.argument, Instance.arguments, Option.map_eq_some_iff] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    exact ((oI_mk K d p args).1 h).2 a (List.mem_of_find?_eq_some ha)

theorem oF_iff (Φ : Frame) : oF K Φ ↔ oI K Φ.instance ∧ ∀ b ∈ Φ.bound, oT K b.1.1 := by
  cases Φ; simp [oF, oBs_iff, Frame.instance, Frame.bound]

theorem oF_instance {Φ : Frame} (h : oF K Φ) : oI K Φ.instance := ((oF_iff K Φ).1 h).1

theorem oF_bound {Φ : Frame} (h : oF K Φ) {k : Nat} {b : (Thunk × Nat) × Expr}
    (hk : Φ.bound[k]? = some b) : oT K b.1.1 :=
  ((oF_iff K Φ).1 h).2 b (List.mem_of_getElem? hk)

theorem oF_binder {Φ : Frame} (h : oF K Φ) {k : Nat} {t : Thunk} (hk : Φ.binders[k]? = some t) :
    oT K t := by
  simp only [Frame.binders, List.getElem?_map, Option.map_eq_some_iff] at hk
  obtain ⟨b, hb, rfl⟩ := hk
  exact oF_bound K h hb

theorem oF_extend {Φ : Frame} (h : oF K Φ) (op : Expr) {t : Thunk} (ht : oT K t) (j : Nat) :
    oF K (Φ.extend op t j) := by
  rw [oF_iff] at h ⊢
  refine ⟨by simpa [Frame.extend, Frame.instance] using h.1, ?_⟩
  intro b hb
  simp [Frame.extend, Frame.bound] at hb
  rcases hb with rfl | hb
  · exact ht
  · exact h.2 b (by cases Φ; simpa [Frame.bound] using hb)

theorem oI_frame {i : Instance} (h : oI K i) (l : Nat) : oF K (i.frame l) := by
  simp [oF, Instance.frame, oBs, h]

theorem oI_frameOf {i : Instance} (h : oI K i) (o : Option Nat) : oF K (i.frameOf o) := by
  simp [oF, Instance.frameOf, oBs, h]

theorem oI_sizeFrame {i : Instance} (h : oI K i) : oF K i.sizeFrame := by
  simp [oF, Instance.sizeFrame, oBs, h]

theorem rigid_oV {v : Value} (h : v.Rigid) : oV K v := by
  induction h with
  | scalar h => rename_i v; cases v <;> simp_all [view, oV]
  | range _ _ iha ihb => exact ⟨iha, ihb⟩

theorem oO_violation (S : List Source) (h : S ≠ []) : oO K (.violation S h) := by
  intro v hv; cases hv

theorem oO_raise (c : Ctx) (Φ : Frame) (r : Requirement) : oO K (c.raise Φ r) := by
  intro v hv; cases hv

theorem oO_val {v : Value} : oO K (.val v) ↔ oV K v := by
  constructor
  · intro h; exact h v rfl
  · intro h v' hv; cases hv; exact h

theorem oO_violationOf {S : List Source} {o : Outcome} (h : violationOf S = some o) : oO K o := by
  unfold violationOf at h; split at h
  · simp at h
  · cases h; exact oO_violation K _ _

theorem oO_combined {os : List Outcome} {o : Outcome} (h : Outcome.combined os = some o) :
    oO K o := oO_violationOf K h

theorem oO_raiseAll {c : Ctx} {Φ : Frame} {rs : List Requirement} {o : Outcome}
    (h : c.raiseAll Φ rs = some o) : oO K o := oO_violationOf K h

theorem oO_strict {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hf : ∀ vs o', os.mapM Outcome.value? = some vs → f vs = some o' →
      oO K o') : oO K o := by
  unfold strict at h
  split at h
  · cases hv : os.mapM Outcome.value? with
    | none => simp [hv] at h
    | some vs => simp [hv] at h; exact hf vs o hv h
  · exact oO_combined K h

theorem oO_junction {b : Bool} {os : List Outcome} {o : Outcome} (h : junction b os = some o) :
    oO K o := by
  unfold junction at h
  split at h
  · cases h; simp [oO_val, oV]
  · split at h
    · cases h; simp [oO_val, oV]
    · exact oO_combined K h

theorem value_mem {os : List Outcome} {vs : List Value} (h : os.mapM Outcome.value? = some vs)
    {v : Value} (hv : v ∈ vs) : Outcome.val v ∈ os := by
  induction os generalizing vs with
  | nil => simp at h; subst h; simp at hv
  | cons o os ih =>
    cases o with
    | val w =>
      cases h' : os.mapM Outcome.value? with
      | none => simp [List.mapM_cons, Outcome.value?, h'] at h
      | some vs' =>
      simp [List.mapM_cons, Outcome.value?, h'] at h
      subst h
      simp at hv
      rcases hv with rfl | hv
      · simp
      · exact List.mem_cons_of_mem _ (ih h' hv)
    | violation => simp [List.mapM_cons, Outcome.value?] at h

end

/-! ## Renaming a place of a region gives a place of the region of the other root -/

section

variable {fk : Key → Key} {K K' : Key → Prop}

mutual

theorem oV_rV (hKK : ∀ k, K k → K' (fk k)) : ∀ {v : Value}, oV K v → oV K' (rV fk v)
  | .bool _, _ => trivial
  | .num _, _ => trivial
  | .radical _ _, _ => trivial
  | .amt _ _, _ => trivial
  | .text _, _ => trivial
  | .range a b, h => ⟨oV_rV hKK h.1, oV_rV hKK h.2⟩
  | .list ts, h => by simp only [rV, oV]; exact oTs_rTs hKK h
  | .inst i, h => by simp only [rV, oV]; exact oI_rI hKK h
  | .keyed rows, h => by
      simp only [rV, oV]
      refine ⟨oRows_rRows hKK h.1, ?_⟩
      rw [rRows_eq]
      exact (distinct_rV (fk := fk) rows).2 h.2

theorem oT_rT (hKK : ∀ k, K k → K' (fk k)) : ∀ {t : Thunk}, oT K t → oT K' (rT fk t)
  | .ready _, h => oV_rV hKK h
  | .pending _ _, h => oF_rF hKK h

theorem oI_rI (hKK : ∀ k, K k → K' (fk k)) : ∀ {i : Instance}, oI K i → oI K' (rI fk i)
  | .mk _ p _, h => ⟨hKK p h.1, oArgs_rArgs hKK h.2⟩

theorem oF_rF (hKK : ∀ k, K k → K' (fk k)) : ∀ {Φ : Frame}, oF K Φ → oF K' (rF fk Φ)
  | .mk _ _ _, h => ⟨oI_rI hKK h.1, oBs_rBs hKK h.2⟩

theorem oTs_rTs (hKK : ∀ k, K k → K' (fk k)) : ∀ {ts : List Thunk}, oTs K ts → oTs K' (rTs fk ts)
  | [], _ => trivial
  | _ :: _, h => ⟨oT_rT hKK h.1, oTs_rTs hKK h.2⟩

theorem oArgs_rArgs (hKK : ∀ k, K k → K' (fk k)) : ∀ {as : List (Nat × Thunk)}, oArgs K as → oArgs K' (rArgs fk as)
  | [], _ => trivial
  | _ :: _, h => ⟨oT_rT hKK h.1, oArgs_rArgs hKK h.2⟩

theorem oBs_rBs (hKK : ∀ k, K k → K' (fk k)) : ∀ {bs : List ((Thunk × Nat) × Expr)}, oBs K bs → oBs K' (rBs fk bs)
  | [], _ => trivial
  | _ :: _, h => ⟨oT_rT hKK h.1, oBs_rBs hKK h.2⟩

theorem oRows_rRows (hKK : ∀ k, K k → K' (fk k)) : ∀ {rows : List (Instance × List Value)}, oRows K rows →
    oRows K' (rRows fk rows)
  | [], _ => trivial
  | _ :: _, h => ⟨⟨oI_rI hKK h.1.1, oVs_rVs hKK h.1.2⟩, oRows_rRows hKK h.2⟩

theorem oVs_rVs (hKK : ∀ k, K k → K' (fk k)) : ∀ {vs : List Value}, oVs K vs → oVs K' (rVs fk vs)
  | [], _ => trivial
  | _ :: _, h => ⟨oV_rV hKK h.1, oVs_rVs hKK h.2⟩

end

theorem oP_rP (hKK : ∀ k, K k → K' (fk k)) {π : Place} (h : oP K π) : oP K' (rP fk π) := oF_rF hKK h

theorem oO_rO (hKK : ∀ k, K k → K' (fk k)) {o : Outcome} (h : oO K o) : oO K' (rO fk o) := by
  cases o with
  | val v => rw [rO_val, oO_val]; exact oV_rV hKK ((oO_val K).1 h)
  | violation => simp [rO, oO]

end

end Ren

end Lemma.Ir
