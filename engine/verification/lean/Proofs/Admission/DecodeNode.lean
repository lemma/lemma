module
public import Proofs.Admission.Operands
public import Proofs.Admission.NodeParts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open HeapSpec Lemma.Ir.Execution PlanRoom

theorem decode_node {ns : List ir.program.Node} {i : Nat} {n : ir.program.Node}
    (get : ns[i]? = some n) (wf : NodeValid n)
    (fields : plan.admission.valid_node n nodeLimitWord = ok true)
    (room : ∀ r, plan.room.largest_node n = ok r → r.val ≤ stepRoom / 2)
    (parts : ∀ j ∈ nodeParts n, Decodable ns j) :
    ∃ e, ExprRep ns i e ∧ e.Named ∧ e.CountedSelf := by
  obtain ⟨largest,call⟩ := node_max_total n
  have bound := room _ call
  unfold plan.room.largest_node at call
  obtain ⟨names,check,rest⟩ := (bind_eq_ok ..).mp call
  obtain ⟨arity,_,join⟩ := (bind_eq_ok ..).mp rest
  have small := (larger_left_right join bound).1
  cases n with
  | Boolean b => exact ⟨_,.boolean get,trivial,trivial⟩
  | SelfInstance => exact ⟨_,.self get,trivial,trivial⟩
  | Number q =>
    have size := numeric_size (r := q) wf fields
    exact ⟨_,.number get wf rfl size,size,trivial⟩
  | Text v =>
    refine ⟨_,.text get rfl,?_,?_⟩
    · intro p hp
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
      have h := u.hmax
      unfold nameLimit
      scalar_tac
    · simpa [Expr.CountedSelf,plan.admission.valid_node,input_named,ok.injEq] using fields
  | Given l fallback =>
    have h : l.val < nameLimit := by
      simpa [plan.admission.valid_node,input_named,ok.injEq] using fields
    cases fallback with
    | none => exact ⟨_,.givenNone get ⟨rfl,h⟩,h,trivial⟩
    | some j =>
      obtain ⟨_,rep⟩ := parts j.val (by simp [nodeParts])
      exact ⟨_,.givenSome get ⟨rfl,h⟩ rep,h,trivial⟩
  | Name l =>
    have h : l.val < nameLimit := by
      simpa [plan.admission.valid_node,input_named,ok.injEq] using fields
    exact ⟨_,.name get ⟨rfl,h⟩,h,trivial⟩
  | Binder l =>
    have h : l.val < nameLimit := by
      simpa [plan.admission.valid_node,input_named,ok.injEq] using fields
    exact ⟨_,.binder get ⟨rfl,h⟩,h,trivial⟩
  | SizeOf m u => cases ok_injective fields
  | Apply d k args =>
    unfold plan.admission.valid_node at fields
    obtain ⟨b,hb,loop⟩ := (bind_eq_ok ..).mp fields
    obtain ⟨rfl,labels⟩ := argument_fields loop
    obtain ⟨_,rep,valid⟩ := decode_arguments labels parts
    split at hb
    · simp [input_named] at hb
      split at hb
      · rename_i hd
        have hk := of_decide_eq_true (ok_injective hb)
        exact ⟨_,.apply get ⟨rfl,hd⟩ ⟨rfl,hk⟩ rep,⟨hd,hk,valid⟩,trivial⟩
      · cases ok_injective hb
    · cases ok_injective hb
  | Unit fs =>
    obtain ⟨_,rep,valid⟩ := decode_factors (factor_fields fields).2 parts
    exact ⟨_,.unit get rep,valid,trivial⟩
  | Project j l ds t =>
    obtain ⟨_,rep⟩ := parts j.val (by simp [nodeParts])
    simp only [plan.admission.valid_node,input_named,bind_ok,decide_eq_true_eq] at fields
    split at fields
    · rename_i label
      obtain ⟨b,good,ty⟩ := (bind_eq_ok ..).mp fields
      cases b with
      | false => cases ok_injective ty
      | true =>
        obtain ⟨m,hm,next⟩ := (bind_eq_ok ..).mp check
        obtain ⟨k,hk,h⟩ := (bind_eq_ok ..).mp next
        obtain ⟨left,right⟩ := larger_left_right h small
        obtain ⟨_,set,ns,cs⟩ := decode_set (xs := ds) good hm left
        obtain ⟨_,typ,nt,ct⟩ := decode_type (t := t) ty hk right
        exact ⟨_,.project get rep ⟨rfl,label⟩ set typ,⟨label,ns,nt⟩,⟨cs,ct⟩⟩
    · cases ok_injective fields
  | Choose j bs t =>
    simp only [nodeParts,List.forall_mem_cons] at parts
    obtain ⟨_,rep⟩ := parts.1
    obtain ⟨_,branches⟩ := decode_branches (xs := bs.val) parts.2
    obtain ⟨_,typ,nt,ct⟩ := decode_type (choose_fields fields).2 check small
    exact ⟨_,.choose get rep branches typ,nt,ct⟩
  | Violate g xs t =>
    obtain ⟨_,es⟩ := decode_many parts
    simp only [plan.admission.valid_node,input_named,bind_ok,decide_eq_true_eq] at fields
    split at fields
    · split at fields
      · rename_i label
        obtain ⟨_,typ,nt,ct⟩ := decode_type (t := t) fields check small
        exact ⟨_,.violate get ⟨rfl,label⟩ es typ,⟨label,nt⟩,ct⟩
      · cases ok_injective fields
    · cases ok_injective fields
  | List xs t =>
    obtain ⟨_,es⟩ := decode_many parts
    simp only [plan.admission.valid_node] at fields
    split at fields
    · obtain ⟨_,typ,nt,ct⟩ := decode_element (e := t) fields check small
      exact ⟨_,.list get es typ,nt,ct⟩
    · cases ok_injective fields
  | Sum a b t =>
    obtain ⟨_,x⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,y⟩ := parts b.val (by simp [nodeParts])
    obtain ⟨_,typ,nt,ct⟩ := decode_element (e := t) fields check small
    exact ⟨_,.sum get x y typ,nt,ct⟩
  | Lookup j keys =>
    simp only [nodeParts,List.forall_mem_cons] at parts
    obtain ⟨_,rep⟩ := parts.1
    obtain ⟨_,es⟩ := decode_many parts.2
    exact ⟨_,.lookup get rep es,trivial,trivial⟩
  | Prim op xs =>
    obtain ⟨_,es⟩ := decode_many parts
    exact ⟨_,.prim get es,trivial,trivial⟩
  | And xs =>
    obtain ⟨_,es⟩ := decode_many parts
    exact ⟨_,.and get es,trivial,trivial⟩
  | Or xs =>
    obtain ⟨_,es⟩ := decode_many parts
    exact ⟨_,.or get es,trivial,trivial⟩
  | Lower a =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    exact ⟨_,.lower get ha,trivial,trivial⟩
  | Upper a =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    exact ⟨_,.upper get ha,trivial,trivial⟩
  | First a =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    exact ⟨_,.first get ha,trivial,trivial⟩
  | Last a =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    exact ⟨_,.last get ha,trivial,trivial⟩
  | Unique a =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    exact ⟨_,.unique get ha,trivial,trivial⟩
  | Index a =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    exact ⟨_,.index get ha,trivial,trivial⟩
  | IsVeto a =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    exact ⟨_,.isVeto get ha,trivial,trivial⟩
  | Range a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.range get ha hb,trivial,trivial⟩
  | Member a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.member get ha hb,trivial,trivial⟩
  | Append a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.append get ha hb,trivial,trivial⟩
  | Map a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.map get ha hb,trivial,trivial⟩
  | Filter a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.filter get ha hb,trivial,trivial⟩
  | «Sort» a b d =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.sort get ha hb,trivial,trivial⟩
  | Find a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.find get ha hb,trivial,trivial⟩
  | Any a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.any get ha hb,trivial,trivial⟩
  | All a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.all get ha hb,trivial,trivial⟩
  | Product a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.product get ha hb,trivial,trivial⟩
  | Top a b =>
    obtain ⟨_,ha⟩ := parts a.val (by simp [nodeParts])
    obtain ⟨_,hb⟩ := parts b.val (by simp [nodeParts])
    exact ⟨_,.top get ha hb,trivial,trivial⟩

theorem indexed_decodes {ns : List ir.program.Node} {sl : List Usize} {ss : List U64}
    (indexed : Indexed ns sl ss ns.length) (room : NodesBelow ns (stepRoom / 2))
    (i : Nat) (lt : i < ns.length) : ∃ e, ExprRep ns i e ∧ e.Named ∧ e.Counted := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have get := List.getElem?_eq_getElem lt
    have mem : ns[i] ∈ ns := List.getElem_mem lt
    have inside : ns[i] ∈ ns.take ns.length := by simp
    have fields := indexed.fields _ inside
    obtain ⟨k,_,measured⟩ := indexed.children i lt _ get
    have children : ∀ j ∈ nodeParts ns[i], Decodable ns j := by
      intro j hj
      have bound := (expanded_sound measured).1 j hj
      simp only [List.length_take] at bound
      obtain ⟨e,rep,_⟩ := ih j (by omega) (by omega)
      exact ⟨e,rep⟩
    obtain ⟨e,rep,named,counted⟩ :=
      decode_node get (indexed.valid _ inside) fields (room _ mem) children
    exact ⟨e,rep,named,by rw [← (rep.parts_rep get).length_eq]; exact node_width fields,counted⟩

end Lemma.Link.Admission
