module
public import Proofs.Plan.TypingNarrowMain

/-! The head of a typing: the premises of the one rule that types an expression, and the type it
gives, before subsumption. A typing is a head and a subsumption (`Typed.hd`). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

/-- The premises of the rule of an expression, and the type the rule gives. -/
@[reducible] def Hd (P : Program) (Γ : Scope) : Expr → Ty → Prop
  | .boolean _, T0 => T0 = .elem .boolean
  | .number q, T0 => Fits q ∧ T0 = .elem .number
  | .text s, T0 =>
    s.length < 2 ^ bits ∧ (∀ x ∈ s, x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)) ∧
      T0 = .elem .text
  | .given l fb, T0 =>
    P.memberTy Γ.definition l = some T0 ∧ Ty.WF P Γ.definition T0 ∧
      ∀ f, fb = some f → Typed P Γ f T0
  | .name l, T0 => P.memberTy Γ.definition l = some T0 ∧ Ty.WF P Γ.definition T0
  | .binder k, T0 => Γ.binders[k]? = some T0
  | .self, T0 =>
    Ty.WF P Γ.definition (.elem (.inst {Γ.definition})) ∧ T0 = .elem (.inst {Γ.definition})
  | .project e l s T, T0 =>
    Typed P Γ e (.elem (.inst s)) ∧
      (∀ d ∈ s, ∃ T', P.memberTy d l = some T' ∧ Ty.Sub T'.callee T) ∧
      Ty.WF P Γ.definition T ∧ T0 = T
  | .apply f _ args, T0 =>
    (∀ a ∈ args, (∃ T, P.memberTy f a.1 = some T) ∧
        (((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven))) ∧
      (∀ a ∈ args, ∀ T, P.memberTy f a.1 = some T → Typed P Γ a.2 T) ∧
      Ty.WF P Γ.definition (.elem (.inst {f})) ∧ T0 = .elem (.inst {f})
  | .unit fs, T0 =>
    fs ≠ [] ∧ (∀ f ∈ fs, f.2.1 < P.measures.length ∧ f.2.2.2 ≠ 0) ∧
      (∃ ss : List (Finset Nat), ss.length = fs.length ∧
        (∀ p ∈ fs.zip ss, Typed P Γ p.1.1 (.elem (.inst p.2))) ∧
        (∀ p ∈ fs.zip ss, ∀ d ∈ p.2,
          ((P.definitions[d]?).bind (·.size p.1.2.1 p.1.2.2.1)).isSome)) ∧
      (∀ f ∈ fs, ∀ g ∈ fs, f.2.1 = g.2.1 → f.1 = g.1) ∧
      P.combDim (fs.map fun f => (f.2.1, f.2.2.2)) ≠ 0 ∧
      Ty.WF P Γ.definition
        (.elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2)))))) ∧
      T0 = .elem (.measure (.dimension (P.combDim (fs.map fun f => (f.2.1, f.2.2.2)))))
  | .prim op es, T0 =>
    ∃ (ts : List Elem) (E : Elem), es.length = ts.length ∧
      (∀ p ∈ es.zip ts, Typed P Γ p.1 (.elem p.2)) ∧
      opType op (ts.zip (es.map Expr.lit?)) = some E ∧
      Ty.WF P Γ.definition (.elem E) ∧ T0 = .elem E
  | .range lo hi, T0 =>
    ∃ r : RangeOf, Typed P Γ lo (.elem r.elem) ∧ Typed P Γ hi (.elem r.elem) ∧
      T0 = .elem (.range r)
  | .lower e, T0 => ∃ r : RangeOf, Typed P Γ e (.elem (.range r)) ∧ T0 = .elem r.elem
  | .upper e, T0 => ∃ r : RangeOf, Typed P Γ e (.elem (.range r)) ∧ T0 = .elem r.elem
  | .member x e, T0 =>
    ∃ r : RangeOf, Typed P Γ x (.elem r.elem) ∧ Typed P Γ e (.elem (.range r)) ∧
      T0 = .elem .boolean
  | .and es, T0 => (∀ e ∈ es, Typed P Γ e (.elem .boolean)) ∧ T0 = .elem .boolean
  | .or es, T0 => (∀ e ∈ es, Typed P Γ e (.elem .boolean)) ∧ T0 = .elem .boolean
  | .choose d bs T, T0 =>
    Typed P Γ d T ∧ (∀ b ∈ bs, Typed P Γ b.1 (.elem .boolean)) ∧
      (∀ b ∈ bs, Typed P Γ b.2 T) ∧ Ty.WF P Γ.definition T ∧ T0 = T
  | .violate _ es T, T0 =>
    (∃ Es : List Elem, Es.length = es.length ∧ (∀ p ∈ es.zip Es, Typed P Γ p.1 (.elem p.2)) ∧
      ∀ E ∈ Es, E.IsArgument) ∧ Ty.WF P Γ.definition T ∧ T0 = T
  | .list es E, T0 =>
    (∀ e ∈ es, Typed P Γ e (.elem E)) ∧ Ty.WF P Γ.definition (.list E) ∧ T0 = .list E
  | .append a b, T0 =>
    ∃ E : Elem, Typed P Γ a (.list E) ∧ Typed P Γ b (.list E) ∧
      Ty.WF P Γ.definition (.list E) ∧ T0 = .list E
  | .map l b, T0 =>
    ∃ E E' : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b (.elem E') ∧
      T0 = .list E'
  | .filter l c, T0 =>
    ∃ E : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) c (.elem .boolean) ∧
      T0 = .list E
  | .sort l k _, T0 =>
    ∃ E K : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) k (.elem K) ∧
      K.Ordered ∧ T0 = .list E
  | .find l c, T0 =>
    ∃ E : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) c (.elem .boolean) ∧
      T0 = .elem E
  | .any l c, T0 =>
    ∃ E : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) c (.elem .boolean) ∧
      T0 = .elem .boolean
  | .all l c, T0 =>
    ∃ E : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) c (.elem .boolean) ∧
      T0 = .elem .boolean
  | .sum l b T, T0 =>
    ∃ E : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b (.elem T) ∧
      (T = .number ∨ ∃ m, T = .measure m) ∧ Ty.WF P Γ.definition (.elem T) ∧ T0 = .elem T
  | .product l b, T0 =>
    ∃ E T : Elem, Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b (.elem T) ∧
      (T = .number ∨ T = .measure .ratio) ∧ T0 = .elem T
  | .top l c, T0 =>
    ∃ E : Elem, Typed P Γ l (.list E) ∧ Typed P Γ c (.elem .number) ∧ T0 = .list E
  | .first l, T0 => ∃ E : Elem, Typed P Γ l (.list E) ∧ T0 = .elem E
  | .last l, T0 => ∃ E : Elem, Typed P Γ l (.list E) ∧ T0 = .elem E
  | .unique l, T0 =>
    ∃ (E : Elem) (s : Finset Nat) (ps : List KeyPart), Typed P Γ l (.list E) ∧
      E.instDefs = some s ∧ KeyParts P s ps ∧ T0 = .elem .boolean
  | .index l, T0 =>
    ∃ (E : Elem) (s : Finset Nat) (ps : List KeyPart), Typed P Γ l (.list E) ∧
      E.instDefs = some s ∧ KeyParts P s ps ∧ Ty.WF P Γ.definition (.keyed s ps) ∧
      T0 = .keyed s ps
  | .lookup t ks, T0 =>
    ∃ (s : Finset Nat) (ps : List KeyPart), Typed P Γ t (.keyed s ps) ∧ ks.length = ps.length ∧
      (∀ p ∈ ks.zip ps, Typed P Γ p.1 (.elem p.2.elem)) ∧
      Ty.WF P Γ.definition (.elem (.inst s)) ∧ T0 = .elem (.inst s)
  | .sizeOf _ _, _ => False

/-- A typing is a head and a subsumption. -/
theorem Typed.hd {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∃ T0, Hd P Γ e T0 ∧ Ty.Sub T0 T := by
  induction h with
  | sub _ hs _ ih =>
    obtain ⟨T0, h0, h1⟩ := ih
    exact ⟨T0, h0, tySub_trans h1 hs⟩
  | boolean => exact ⟨_, rfl, Ty.Sub.refl _⟩
  | number h => exact ⟨_, ⟨h, rfl⟩, Ty.Sub.refl _⟩
  | text h hs => exact ⟨_, ⟨h, hs, rfl⟩, Ty.Sub.refl _⟩
  | given hT hw hf => exact ⟨_, ⟨hT, hw, hf⟩, Ty.Sub.refl _⟩
  | name h hw => exact ⟨_, ⟨h, hw⟩, Ty.Sub.refl _⟩
  | binder h => exact ⟨_, h, Ty.Sub.refl _⟩
  | self hw => exact ⟨_, ⟨hw, rfl⟩, Ty.Sub.refl _⟩
  | project he hm hw _ => exact ⟨_, ⟨he, hm, hw, rfl⟩, Ty.Sub.refl _⟩
  | apply ha hb hw _ => exact ⟨_, ⟨ha, hb, hw, rfl⟩, Ty.Sub.refl _⟩
  | unit hne hf hss hi ht hone hd hw _ =>
    exact ⟨_, ⟨hne, hf, ⟨_, hss, hi, ht⟩, hone, hd, hw, rfl⟩, Ty.Sub.refl _⟩
  | prim hl hts ho hw _ => exact ⟨_, ⟨_, _, hl, hts, ho, hw, rfl⟩, Ty.Sub.refl _⟩
  | range hlo hhi _ _ => exact ⟨_, ⟨_, hlo, hhi, rfl⟩, Ty.Sub.refl _⟩
  | lower h _ => exact ⟨_, ⟨_, h, rfl⟩, Ty.Sub.refl _⟩
  | upper h _ => exact ⟨_, ⟨_, h, rfl⟩, Ty.Sub.refl _⟩
  | member hx he _ _ => exact ⟨_, ⟨_, hx, he, rfl⟩, Ty.Sub.refl _⟩
  | and h _ => exact ⟨_, ⟨h, rfl⟩, Ty.Sub.refl _⟩
  | or h _ => exact ⟨_, ⟨h, rfl⟩, Ty.Sub.refl _⟩
  | choose hd hc hb hw _ _ _ => exact ⟨_, ⟨hd, hc, hb, hw, rfl⟩, Ty.Sub.refl _⟩
  | violate hl h ha hw _ => exact ⟨_, ⟨⟨_, hl, h, ha⟩, hw, rfl⟩, Ty.Sub.refl _⟩
  | list h hw _ => exact ⟨_, ⟨h, hw, rfl⟩, Ty.Sub.refl _⟩
  | append ha hb hw _ _ => exact ⟨_, ⟨_, ha, hb, hw, rfl⟩, Ty.Sub.refl _⟩
  | map hl hb _ _ => exact ⟨_, ⟨_, _, hl, hb, rfl⟩, Ty.Sub.refl _⟩
  | filter hl hc _ _ => exact ⟨_, ⟨_, hl, hc, rfl⟩, Ty.Sub.refl _⟩
  | sort hl hk ho _ _ => exact ⟨_, ⟨_, _, hl, hk, ho, rfl⟩, Ty.Sub.refl _⟩
  | find hl hc _ _ => exact ⟨_, ⟨_, hl, hc, rfl⟩, Ty.Sub.refl _⟩
  | any hl hc _ _ => exact ⟨_, ⟨_, hl, hc, rfl⟩, Ty.Sub.refl _⟩
  | all hl hc _ _ => exact ⟨_, ⟨_, hl, hc, rfl⟩, Ty.Sub.refl _⟩
  | sum hl hb hT hw _ _ => exact ⟨_, ⟨_, hl, hb, hT, hw, rfl⟩, Ty.Sub.refl _⟩
  | product hl hb hT _ _ => exact ⟨_, ⟨_, _, hl, hb, hT, rfl⟩, Ty.Sub.refl _⟩
  | top hl hc _ _ => exact ⟨_, ⟨_, hl, hc, rfl⟩, Ty.Sub.refl _⟩
  | first hl _ => exact ⟨_, ⟨_, hl, rfl⟩, Ty.Sub.refl _⟩
  | last hl _ => exact ⟨_, ⟨_, hl, rfl⟩, Ty.Sub.refl _⟩
  | unique hl hs hk _ => exact ⟨_, ⟨_, _, _, hl, hs, hk, rfl⟩, Ty.Sub.refl _⟩
  | index hl hs hk hw _ => exact ⟨_, ⟨_, _, _, hl, hs, hk, hw, rfl⟩, Ty.Sub.refl _⟩
  | lookup ht hl hk hw _ _ => exact ⟨_, ⟨_, _, ht, hl, hk, hw, rfl⟩, Ty.Sub.refl _⟩

/-- The head types the expression. -/
theorem Hd.typed {P : Program} {Γ : Scope} {e : Expr} {T0 : Ty} (h : Hd P Γ e T0) :
    Typed P Γ e T0 := by
  cases e with
  | boolean b => rw [h]; exact Typed.boolean
  | number q => obtain ⟨h1, rfl⟩ := h; exact Typed.number h1
  | text s => obtain ⟨h1, h2, rfl⟩ := h; exact Typed.text h1 h2
  | given l fb => obtain ⟨h1, h2, h3⟩ := h; exact Typed.given h1 h2 h3
  | name l => obtain ⟨h1, h2⟩ := h; exact Typed.name h1 h2
  | binder k => exact Typed.binder h
  | self => obtain ⟨h1, rfl⟩ := h; exact Typed.self h1
  | project e l s T => obtain ⟨h1, h2, h3, rfl⟩ := h; exact Typed.project h1 h2 h3
  | apply f n args => obtain ⟨h1, h2, h3, rfl⟩ := h; exact Typed.apply h1 h2 h3
  | unit fs =>
    obtain ⟨h1, h2, ⟨ss, h3, h4, h5⟩, h6, h7, h8, rfl⟩ := h
    exact Typed.unit h1 h2 h3 h4 h5 h6 h7 h8
  | prim op es =>
    obtain ⟨ts, E, h1, h2, h3, h4, rfl⟩ := h
    exact Typed.prim h1 h2 h3 h4
  | range lo hi => obtain ⟨r, h1, h2, rfl⟩ := h; exact Typed.range h1 h2
  | lower e => obtain ⟨r, h1, rfl⟩ := h; exact Typed.lower h1
  | upper e => obtain ⟨r, h1, rfl⟩ := h; exact Typed.upper h1
  | member x e => obtain ⟨r, h1, h2, rfl⟩ := h; exact Typed.member h1 h2
  | and es => obtain ⟨h1, rfl⟩ := h; exact Typed.and h1
  | or es => obtain ⟨h1, rfl⟩ := h; exact Typed.or h1
  | choose d bs T => obtain ⟨h1, h2, h3, h4, rfl⟩ := h; exact Typed.choose h1 h2 h3 h4
  | violate g es T =>
    obtain ⟨⟨Es, h1, h2, h3⟩, h4, rfl⟩ := h
    exact Typed.violate h1 h2 h3 h4
  | list es E => obtain ⟨h1, h2, rfl⟩ := h; exact Typed.list h1 h2
  | append a b => obtain ⟨E, h1, h2, h3, rfl⟩ := h; exact Typed.append h1 h2 h3
  | map l b => obtain ⟨E, E', h1, h2, rfl⟩ := h; exact Typed.map h1 h2
  | filter l c => obtain ⟨E, h1, h2, rfl⟩ := h; exact Typed.filter h1 h2
  | sort l k dir => obtain ⟨E, K, h1, h2, h3, rfl⟩ := h; exact Typed.sort h1 h2 h3
  | find l c => obtain ⟨E, h1, h2, rfl⟩ := h; exact Typed.find h1 h2
  | any l c => obtain ⟨E, h1, h2, rfl⟩ := h; exact Typed.any h1 h2
  | all l c => obtain ⟨E, h1, h2, rfl⟩ := h; exact Typed.all h1 h2
  | sum l b T => obtain ⟨E, h1, h2, h3, h4, rfl⟩ := h; exact Typed.sum h1 h2 h3 h4
  | product l b => obtain ⟨E, T, h1, h2, h3, rfl⟩ := h; exact Typed.product h1 h2 h3
  | top l c => obtain ⟨E, h1, h2, rfl⟩ := h; exact Typed.top h1 h2
  | first l => obtain ⟨E, h1, rfl⟩ := h; exact Typed.first h1
  | last l => obtain ⟨E, h1, rfl⟩ := h; exact Typed.last h1
  | unique l => obtain ⟨E, s, ps, h1, h2, h3, rfl⟩ := h; exact Typed.unique h1 h2 h3
  | index l => obtain ⟨E, s, ps, h1, h2, h3, h4, rfl⟩ := h; exact Typed.index h1 h2 h3 h4
  | lookup t ks => obtain ⟨s, ps, h1, h2, h3, h4, rfl⟩ := h; exact Typed.lookup h1 h2 h3 h4
  | sizeOf m u => exact h.elim

/-- `e` has a type exactly when its head does. -/
theorem typed_iff_hd {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (hw : Ty.WF P Γ.definition T) :
    Typed P Γ e T ↔ ∃ T0, Hd P Γ e T0 ∧ Ty.Sub T0 T :=
  ⟨Typed.hd, fun ⟨_, h0, hs⟩ => Typed.sub h0.typed hs hw⟩

end Lemma.Ir.Typing
