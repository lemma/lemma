module
public import Proofs.Query.RustCloseVisitLoopL

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

/-- **The keys a visit of the place `σ` interns and the heap may not hold are objects of the
universe or charged against the table `T`**, for the length `b` of its innermost root (the root of
the node it is met in): at a `given` that no argument binds, the rest of its path (`rel`) when the
place has a root (`0 < b`; with no root, `rel` is the path of the instance of the place, which the
heap holds, rd-run-25); the keys of the routes of its own reads. The keys of the member that
`supplies` interns are not here: the place is finished, so they are held (`GivenHeld`,
rd-run-24). -/
def PlaceCover (U : Univ) (w : World) (G : List Key → Prop) (T : List Key) (σ : Place)
    (reads : Place → Prop := MayReadOwn w σ) : Prop :=
  ∀ b, Innermost (Place.path σ) b →
    (∀ l fb, σ.expr = .given l fb → σ.frame.instance.argument l = none → 0 < b →
      KeysCover U T (σ.frame.instance.path.drop b)) ∧
    (∀ ρ, reads ρ → RouteAfter U w G T b ρ)

/-- **The keys below the root of the node at a free `given`, charged against the table**
(`rel` of `visit_given`, rd-run-24): at a `given` `σ` that no argument binds, with a root on its
path (`0 < b`), the nonempty prefixes of the rest of its path after its innermost root are objects
charged against `T` (`U.robj T`). `compute` does not intern them (rd-run-23, Rust counterexample
`rd23_given_rel.patch`); the planner charges them in the third sum of `Hglob` (rp-run-11), and
`UnivRun.relCover` discharges this (rd-run-25). With no root on the path (`b = 0`) the keys are the
prefixes of the path of the instance of the place, which the heap holds (`visit_given_specL`). -/
def RelCover (U : Univ) (T : List Key) (σ : Place) : Prop :=
  ∀ b, Innermost (Place.path σ) b → 0 < b → ∀ l fb, σ.expr = .given l fb →
    σ.frame.instance.argument l = none → ∀ k, k <+: σ.frame.instance.path.drop b → k ≠ [] →
      SObj.key k ∈ U.robj T

/-- **The keys of the routes of the own reads of `σ`** covered (`RouteCover`). -/
def ReadsCover (U : Univ) (w : World) (G : List Key → Prop) (T : List Key) (σ : Place)
    (reads : Place → Prop := MayReadOwn w σ) : Prop :=
  ∀ b, Innermost (Place.path σ) b → ∀ ρ, reads ρ → RouteAfter U w G T b ρ

/-- **`PlaceCover` from `RelCover` and `ReadsCover`.** -/
theorem placeCover_of {G : List Key → Prop} {U : Univ} {T : List Key} {σ : Place} (hR : RelCover U T σ)
    {reads : Place → Prop} (hD : ReadsCover U w G T σ reads) : PlaceCover U w G T σ reads :=
  fun b hb => ⟨fun l fb he ha h0 k hk hne => Or.inr (hR b hb h0 l fb he ha k hk hne), hD b hb⟩

end Lemma.Link.QueryClose
