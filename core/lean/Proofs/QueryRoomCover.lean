module
public import Proofs.QueryRoomCount

/-! The room of the query (proof plan G14, part B7), the cover: a place tied to an occurrence of the
program (`OccR`) is, with the position `0` of its binders moved to `1` (`liftF`), a place of the nodes
of the roots (`rootPlaces`) or of the sizes (`sizeOfPlaces`), when the instance of its frame is one of
the instances counted and each binder is bound to an element of the list of the memo at the frame
outside it (`BindsIn`). The memo is any: the query gives it the lists that its frames bind. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Room

open BoundProof

/-- The binders `bs` of a frame with the instance `i` and the owner `ow`, the nearest first, are
bound, with the position `0` moved to `1`, to elements of the lists that the memo `M` has at the
lists of their operators in the frames outside them, also moved. -/
def BindsIn (M : Memo) (i : Instance) (ow : Option Nat) : List ((Thunk × Nat) × Expr) → Prop
  | [] => True
  | ((t, j), op) :: bs => BindsIn M i ow bs ∧ ∃ (l b : Expr) (v : Value) (ts : List Thunk),
      op.bodyOp? = some (l, b) ∧ M ⟨liftF (.mk i bs ow), l⟩ = some (.val v) ∧
      v.asList? = some ts ∧ ts[(if j = 0 then 1 else j) - 1]? = some t

theorem liftF_cons (i : Instance) (t : Thunk) (j : Nat) (op : Expr)
    (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) :
    liftF (.mk i (((t, j), op) :: bs) ow) =
      (liftF (.mk i bs ow)).extend op t (((if j = 0 then 1 else j) - 1) + 1) := by
  have : ((if j = 0 then 1 else j) - 1) + 1 = (if j = 0 then 1 else j) := by split <;> omega
  rw [this]
  rfl

variable {P : Program} {A : Annotations} {N : Nat} {M : Memo} {I : Nat → Finset Instance}

/-- **The cover**: a place tied to an occurrence of the program, in a frame whose instance is counted
and whose binders are bound in the memo, is, moved, a place of the nodes or of the sizes. -/
theorem cover_occR (hsh : Shaped P A) {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {x : Expr} {a : Ann}
    (h : OccR P A d Γ ns ops oe ow x a) :
    ∀ (i : Instance) (bs : List ((Thunk × Nat) × Expr)), i ∈ I d → i.definition = d →
      bs.map (·.2) = oe → BindsIn M i ow bs →
      (⟨liftF (.mk i bs ow), x⟩ : Place) ∈ BoundProof.rootPlaces P A N M I ∨
        (⟨liftF (.mk i bs ow), x⟩ : Place) ∈ sizeOfPlaces P I := by
  induction h with
  | @member D m hD hm =>
    intro i bs hi hid hbs _
    obtain rfl : bs = [] := List.map_eq_nil_iff.mp hbs
    left
    have hi' : i ∈ I i.definition := hid ▸ hi
    have hD' : P.definitions[i.definition]? = some D := hid ▸ hD
    exact rootPlaces_member_of_mem (N := N) (M := M) hi' hD' hm
  | @size D t r hD ht hr =>
    intro i bs hi hid hbs _
    obtain rfl : bs = [] := List.map_eq_nil_iff.mp hbs
    left
    have hro : ((none, r.size, A.size d t.measure r.name) : Option Nat × Expr × Ann) ∈
        D.rootsOf A d := by
      unfold Definition.rootsOf
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    exact rootPlaces_intro (P := P) (A := A) (N := N) (M := M) (I := I) hD hro
      (rootNodes_head M (I d) (P.framesOf A N d) _)
      (Φ := Frame.mk i [] none) (by
        show _ ∈ rootFrames (I d) none
        unfold rootFrames
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  | @sizeOf D t r hD ht hr =>
    intro i bs hi hid hbs _
    obtain rfl : bs = [] := List.map_eq_nil_iff.mp hbs
    right
    refine mem_sizeOfPlaces.mpr ⟨d, D, i, t, r, hD, hi, ht, hr, ?_⟩
    rfl
  | @part Γ ns ops oe ow e p a pa ho hp hn hg ih =>
    intro i bs hi hid hbs hB
    rcases ih i bs hi hid hbs hB with h | h
    · exact Or.inl (rootPlaces_part hsh h hn (List.of_mem_zip hp).1)
    · obtain ⟨_, _, _, _, _, _, _, _, _, hπ⟩ := mem_sizeOfPlaces.mp h
      simp only [Place.mk.injEq] at hπ
      obtain ⟨-, rfl⟩ := hπ
      simp [Expr.parts] at hp
  | @operand Γ ns ops oe ow e l b a al ab ho hb hp ih =>
    intro i bs hi hid hbs hB
    rcases ih i bs hi hid hbs hB with h | h
    · exact Or.inl (rootPlaces_operand hsh h hb)
    · obtain ⟨_, _, _, _, _, _, _, _, _, hπ⟩ := mem_sizeOfPlaces.mp h
      simp only [Place.mk.injEq] at hπ
      obtain ⟨-, rfl⟩ := hπ
      simp [Expr.bodyOp?] at hb
  | @body Γ ns ops oe ow e l b a al ab E ho hb hp hT T₀ hty hrb ih =>
    intro i bs hi hid hbs hB
    obtain ⟨⟨⟨t, j⟩, op⟩, bs', rfl⟩ : ∃ b0 bs', bs = b0 :: bs' := by
      cases bs with
      | nil => simp at hbs
      | cons b0 bs' => exact ⟨b0, bs', rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hbs
    obtain ⟨rfl, hbs'⟩ := hbs
    obtain ⟨hB', l', b', v, ts, hb', hM, hv, ht⟩ := hB
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    rcases ih i bs' hi hid hbs' hB' with h | h
    · left
      rw [liftF_cons]
      exact rootPlaces_body hsh h hb hM hv ht
    · obtain ⟨_, _, _, _, _, _, _, _, _, hπ⟩ := mem_sizeOfPlaces.mp h
      simp only [Place.mk.injEq] at hπ
      obtain ⟨-, rfl⟩ := hπ
      simp [Expr.bodyOp?] at hb
  | @fallback Γ ns ops oe ow l fb a pa f ho hp ih =>
    intro i bs hi hid hbs hB
    rcases ih i bs hi hid hbs hB with h | h
    · exact Or.inl (rootPlaces_part hsh h rfl (by simpa [Expr.parts] using (List.of_mem_zip hp).1))
    · obtain ⟨_, _, _, _, _, _, _, _, _, hπ⟩ := mem_sizeOfPlaces.mp h
      simp only [Place.mk.injEq] at hπ
      obtain ⟨-, hπ⟩ := hπ
      cases hπ

end Room

end Lemma.Ir
