module
public import Generated.Funs

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Link.Lists

theorem one_place_spec (p : eval.outcome.Place) :
    eval.copies.one_place p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.copies.one_place alloc.vec.Vec.with_capacity
  step*

end Lemma.Link.Lists

namespace Lemma.Link

theorem s1_one_id (a : Usize) : eval.copies.one_id a ⦃ r => r.val = [a] ⦄ := by
  unfold eval.copies.one_id alloc.vec.Vec.with_capacity
  step*

end Lemma.Link
