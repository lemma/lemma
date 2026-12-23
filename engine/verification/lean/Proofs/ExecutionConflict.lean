module
public import Proofs.Steps.GroupStorage
public import Proofs.ExecutionQuantifierStorage

/-! The table storing range positions, the vector of kept rows and
the sorting buffers all use the same host. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Proofs Lemma.Link.Merge

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

theorem conflict_layout {n stride writes bits work}
    (c : ConflictCost n stride writes) (size : stride ≤ 8) (le : n ≤ work)
    (room : (work + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 16 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  induction c with
  | empty => simp [Addressable]
  | table cost => exact cost.layout (by omega) (by omega)
  | sort cost => exact sort_layout cost size le items
  | @push g k width few small =>
    exact g.push_layout (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (small.trans (by decide))) room)
  | @space k width few small =>
    have fits := lt_of_le_of_lt (Nat.mul_le_mul (few.trans le) small)
      (show work * 24 < 2 ^ (bits - 1) by omega)
    unfold freshEvents
    split <;> simp [Addressable,fits]
  | append _ _ left right => exact Addressable.append left right

theorem index_denial {m : Machine} {xs reason} (h : GrowthStop m xs reason) :
    SC.WriteStop m xs reason := by
  cases reason with
  | Index => exact False.elim h
  | Layout => obtain ⟨b,hb⟩ := h; exact ⟨b,.inr ⟨rfl,hb⟩⟩
  | Refused => obtain ⟨b,hb⟩ := h; exact ⟨b,.inl ⟨rfl,hb⟩⟩

def MergeHost.keys {M : Type} {host : storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {word entry : Usize}
    (b : MergeHost host m live word entry) (width : m.bits = Usize.numBits)
    (limbs : FreshHost U32 host m live 4#usize) : KeyHost M where
  sort := ⟨CopyTrace.checked m live,word.val,plan.premises.TableBuffer.Blanket U32 host,
    plan.premises.TableBuffer.Blanket Usize host,CopyTrace.checked_fresh limbs width,
    CopyTrace.checked_fresh b.slots width⟩
  buffer := table.IndexBuffer.Blanket host
  start := by
    rintro s n prior t ⟨xs,cost,here,paid⟩ get
    obtain ⟨next,⟨call,h⟩ | ⟨reason,call,h⟩⟩ := checked_new_index b.slots here paid width get
    · exact ⟨next,.inl ⟨call,_,cost.append (.table (.start b.wordSize)),by rwa [← List.append_assoc]⟩⟩
    · exact ⟨next,.inr ⟨reason,call,_,cost.append (.table (.start b.wordSize)),
        by rwa [← List.append_assoc]⟩⟩
  mark := by
    rintro s n prior t out key value added ⟨xs,cost,here,paid⟩ few put
    obtain ⟨writes,charge,next,⟨call,h⟩ | ⟨reason,call,h⟩⟩ := b.mark width here paid few put
    · refine ⟨next,.inl ⟨?_,_,cost.append (.table charge),by rwa [← List.append_assoc]⟩⟩
      simp [table.IndexBuffer.Blanket.remember,call,uncurry]
    · refine ⟨next,.inr ⟨reason,?_,_,cost.append (.table charge),?_⟩⟩
      · simp [table.IndexBuffer.Blanket.remember,call,uncurry]
      · rw [← List.append_assoc]; exact index_denial h
  store := by
    rintro s n prior v dst x ⟨xs,cost,here,paid⟩ few room put
    obtain ⟨g,next,res⟩ := SlotsAt.write b.ids width here paid (v := v) x (by omega)
    have charge : MergeWrites n (g.push word.val v.val.length) := .push b.wordSize few
    rcases res with ⟨other,call,same,h⟩ | ⟨reason,call,h⟩
    · rw [put] at same
      cases ok_injective same
      exact ⟨next,.inl ⟨call,_,cost.append (.table charge),by rwa [← List.append_assoc]⟩⟩
    · exact ⟨next,.inr ⟨reason,call,_,cost.append (.table charge),
        by rw [← List.append_assoc]; exact index_denial h⟩⟩


structure ConflictHost {M : Type} (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) where
  word : Usize
  entry : Usize
  header : Usize
  link : Usize
  headerSize : header.val ≤ 24
  linkSize : link.val ≤ 16
  table : MergeHost host m live word entry
  groups : SlotsAt (alloc.vec.Vec Usize) host m live header
  links : SlotsAt (Option Usize) host m live link
  flags : FreshHost Bool host m live 1#usize
  limbs : FreshHost U32 host m live 4#usize

namespace ConflictHost

variable {M T : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}

theorem pushes (b : ConflictHost host m live) (width : m.bits = Usize.numBits)
    {stride : Usize} (slots : SlotsAt T host m live stride) (small : stride.val ≤ 24) :
    Pushes (b.table.keys width b.limbs).sort (plan.typing.Slot.Blanket T host) := by
  rintro s n prior v dst x ⟨xs,cost,here,paid⟩ few room put
  obtain ⟨g,next,res⟩ := SlotsAt.write slots width here paid (v := v) x (by omega)
  have charge : ConflictCost n b.word.val (g.push stride.val v.val.length) := .push few small
  rcases res with ⟨other,call,same,h⟩ | ⟨reason,call,h⟩
  · rw [put] at same
    cases ok_injective same
    exact ⟨next,.inl ⟨call,_,cost.append charge,by rwa [← List.append_assoc]⟩⟩
  · exact ⟨next,.inr ⟨reason,call,_,cost.append charge,
      by rw [← List.append_assoc]; exact index_denial h⟩⟩

def runner (b : ConflictHost host m live) (width : m.bits = Usize.numBits) : GroupHost M where
  toKeyHost := b.table.keys width b.limbs
  groups := plan.typing.Slot.Blanket _ host
  links := plan.typing.Slot.Blanket _ host
  flags := plan.premises.TableBuffer.Blanket Bool host
  group := b.pushes width b.groups b.headerSize
  link := b.pushes width b.links (by have := b.linkSize; omega)
  marks := CopyTrace.checked_fresh b.flags width

end ConflictHost
end Lemma.Ir.Execution
