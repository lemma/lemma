module
public import Proofs.Steps.KeyedRows
public import Proofs.Steps.ListsFrame
public import Proofs.Steps.ListsMemo

/-! `key_places` of `core/src/eval/keyed.rs`: the places of the members of the key of an instance,
for a heap with room for one frame per member (`Pure.keyPlaces` with the growth of the heap). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_make_frame_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (inst : Usize)
    (owner : Option Usize) (I : Instance) (ol : Option Nat)
    (hwf : WfHeap nodes heap.cells.val) (hlen : heap.cells.val.length < Usize.max)
    (hI : InstanceRep nodes heap.cells.val inst.val I) (ho : OptNatRep owner ol) :
    eval.cells.make_frame heap inst owner ⦃ r => Grew nodes heap r.2 1 ∧
      FrameRep nodes r.2.cells.val r.1.val (.mk I [] ol) ⦄ := by
  unfold eval.cells.make_frame
  apply spec_mono (intern_grew heap (.Frame inst (alloc.vec.Vec.new eval.heap.Bind) owner) hwf hlen
    (fun c _ => same_cell_frame c inst _ owner) ?_ (fun _ => by simp [CellSmallAt, alloc.vec.Vec.new]))
  · intro r ⟨hg, hr⟩
    exact ⟨hg, .mk hr (instanceMono hg.1 hI) .nil ho⟩
  · intro hne
    refine wf_push_frame hwf (by simp [FrameKind]) ?_ trivial ?_ ?_
    · intro j hj
      simp only [cellParts, List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact instance_lt hI
      · simp [alloc.vec.Vec.new] at hj
    · intro j hj
      simp [alloc.vec.Vec.new] at hj
    · intro j' Ψ hj1 hn hj2
      cases hn
      case mk hinst hbind hopt h' =>
        rw [getElem_new] at h'
        cases h'
        have hj3 := frameDown hwf.2.1 hj2 hj1
        cases hj3 with
        | mk h3 hi3 hb3 ho3 =>
          rename_i j3 bs3 o3
          have hinst' := instanceDown hwf.2.1 hinst (instance_lt hI)
          have e1 : j3 = inst := UScalar.eq_of_val_eq (hwf.2.2.2.2.2.1 _ _ _ hi3 hinst')
          rename_i bl' _
          have hbl : bl' = [] := by
            have h0 : (alloc.vec.Vec.new eval.heap.Bind).val = [] := rfl
            rw [h0] at hbind
            cases hbind
            rfl
          subst hbl
          have e2 : bs3.val = [] := by
            generalize hv : bs3.val = v at hb3
            cases hb3
            rfl
          have e2' : bs3 = alloc.vec.Vec.new eval.heap.Bind := (alloc.vec.Vec.eq_iff _ _).mpr (by simp [e2, alloc.vec.Vec.new])
          have e3 : o3 = owner := optNat_inj ho3 hopt
          exact hne _ (List.mem_of_getElem? h3) (by rw [e1, e2', e3])

theorem kd_member_place_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap) (inst label expr : Usize)
    (I : Instance) (l : Nat) (e : Expr) (hwf : WfHeap nodes heap.cells.val)
    (hlen : heap.cells.val.length < Usize.max) (hI : InstanceRep nodes heap.cells.val inst.val I)
    (hl : NatRep label l) (he : ExprRep nodes expr.val e) :
    eval.cells.member_place heap inst label expr ⦃ r => Grew nodes heap r.2 1 ∧
      PlaceRep nodes r.2.cells.val r.1 ⟨I.frame l, e⟩ ⦄ := by
  unfold eval.cells.member_place
  step with kd_make_frame_spec heap inst (some label) I (some l) hwf hlen hI hl as ⟨f, h1, hg, hf⟩
  exact ⟨hg, hf, he⟩

theorem kd_member_expr_eq (ctx : eval.context.Ctx) (d label : Usize) :
    eval.context.Ctx.member_expr ctx d label =
      Std.bind (eval.context.Ctx.member ctx d label) (fun m => ok (Option.map (·.expr) m)) := by
  unfold eval.context.Ctx.member_expr eval.context.Ctx.member
  simp only [Std.bind_assoc]
  congr 1
  funext o
  cases o with
  | none => simp
  | some k => simp

theorem kd_member_expr_spec (ctx : eval.context.Ctx) (P : Program) (hp : ProgramRep ctx.program P)
    (d label : Usize) :
    eval.context.Ctx.member_expr ctx d label ⦃ r =>
      match P.definitions[d.val]? with
      | none => r = none
      | some D =>
        match D.member label.val with
        | none => r = none
        | some md => ∃ e, r = some e ∧ ExprRep ctx.program.exprs.nodes.val e.val md.expr ⦄ := by
  rw [kd_member_expr_eq]
  refine spec_bind (given_member hp d label) ?_
  intro m hm
  cases hP : P.definitions[d.val]? with
  | none =>
    rw [hP] at hm
    subst hm
    simp [spec_ok]
  | some D =>
    rw [hP] at hm
    dsimp only at hm ⊢
    cases hD : D.member label.val with
    | none =>
      rw [hD] at hm
      subst hm
      simp [spec_ok]
    | some md =>
      rw [hD] at hm
      obtain ⟨mm, rfl, hmm⟩ := hm
      simp only [Option.map_some, spec_ok]
      exact ⟨_, rfl, hmm.2.2.2⟩

/-- The place of a member of the key of an instance. -/
def KdKeyPlace (D : Definition) (I : Instance) (l : Nat) : Option Place :=
  (D.member l).map fun m => ⟨I.frame l, m.expr⟩

/-- The number of parts of the key of an instance, none for a definition the program lacks. -/
def KdKeyLen (P : Program) (I : Instance) : Nat := (P.keyLen I.definition).getD 0

theorem kd_keyPlaces_eq (P : Program) (dl : Nat) (kk : Key) (al : List (Nat × Ir.Thunk)) (D : Definition)
    (h : P.definitions[dl]? = some D) :
    keyPlaces P (.mk dl kk al) = D.key.mapM (KdKeyPlace D (.mk dl kk al)) := by
  unfold keyPlaces
  simp only [Instance.definition]
  rw [h]
  rfl

theorem kd_key_len_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (P : Program)
    (hp : ProgramRep ctx.program P) (inst : Usize) (I : Instance)
    (hI : InstanceRep ctx.program.exprs.nodes.val heap.cells.val inst.val I)
    (hs : (P.keyLen I.definition).isSome) :
    eval.keyed.key_len ctx heap inst ⦃ r => P.keyLen I.definition = some r.val ⦄ := by
  unfold eval.keyed.key_len
  cases hI with
  | @mk _ dd pp args dl kk al hcell hd hpath ha =>
    have h3 : eval.cells.instance_definition heap inst ⦃ r => r = dd ⦄ := by
      rw [given_instance_definition heap inst dd pp args hcell]
      exact (spec_ok _).mpr rfl
    step with h3 as ⟨d', hd'⟩
    subst hd'
    step with kd_definition_spec ctx P d' hp as ⟨o1, ho1⟩
    have hdl : d'.val = dl := hd.1
    rw [hdl] at ho1
    cases hPD : P.definitions[dl]? with
    | none =>
      simp [Program.keyLen, Instance.definition, hPD] at hs
    | some D =>
      rw [hPD] at ho1
      obtain ⟨rd, hrd, hkl, hdlt, hrdeq⟩ := ho1
      subst hrd
      have hkey : List.Forall₂ NatRep rd.key.val D.key := by
        have h1 := given_forall₂_getElem? hp.1 dl
        rw [hPD] at h1
        rw [List.getElem?_eq_getElem hdlt] at h1
        rw [hrdeq] at h1
        exact h1.2.1
      simp only [spec_ok]
      simp [Program.keyLen, Instance.definition, hPD, alloc.vec.Vec.len, hkey.length_eq]

theorem keyLen_proof : Pure.keyLen := by
  intro ctx heap c i I hpe hI hs
  obtain ⟨r, hr, hx⟩ := spec_imp_exists (kd_key_len_spec ctx heap c.prog hpe.1 i I hI hs)
  exact ⟨r, hr, hx⟩

theorem kd_mapM_getElem {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ m (hm : m < r.length),
      ∃ (hl : m < l.length), f l[m] = some r[m] := by
  intro l
  induction l with
  | nil => intro r h m hm; simp at h; subst h; simp at hm
  | cons x l ih =>
    intro r h m hm
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hr : l.mapM f with
      | none => simp [hx, hr] at h
      | some r' =>
        have h' : y :: r' = r := by simpa [hx, hr] using h
        subst h'
        cases m with
        | zero => exact ⟨by simp, by simpa using hx⟩
        | succ m =>
          obtain ⟨hl, hf⟩ := ih r' hr m (by simpa using hm)
          exact ⟨by simpa using hl, by simpa using hf⟩

theorem keyPlace_proof : Pure.keyPlace := by
  intro ctx heap c i m I ps hpe hI hps hm
  obtain ⟨hP, -, hwf, -, hroomH, hsm⟩ := hpe
  have hroom : heap.cells.val.length < Usize.max := by unfold HeapRoom at hroomH; omega
  unfold eval.keyed.key_place
  cases hI with
  | @mk _ dd pp args dl kk al hcell hd hpath ha =>
    have h3 : eval.cells.instance_definition heap i ⦃ r => r = dd ⦄ := by
      rw [given_instance_definition heap i dd pp args hcell]
      exact (spec_ok _).mpr rfl
    have hI' : InstanceRep ctx.program.exprs.nodes.val heap.cells.val i.val (.mk dl kk al) :=
      InstanceRep.mk hcell hd hpath ha
    obtain ⟨d', hd'r, hd'⟩ := spec_imp_exists h3
    subst hd'
    rw [hd'r]
    simp only [Std.bind_ok]
    obtain ⟨o1, ho1r, ho1⟩ := spec_imp_exists (kd_definition_spec ctx c.prog d' hP)
    rw [ho1r]
    simp only [Std.bind_ok]
    have hdl : d'.val = dl := hd.1
    rw [hdl] at ho1
    cases hPD : c.prog.definitions[dl]? with
    | none => simp [keyPlaces, Instance.definition, hPD] at hps
    | some D =>
      rw [hPD] at ho1
      obtain ⟨rd, hrd, hkl, hdlt, hrdeq⟩ := ho1
      subst hrd
      simp only
      have hkey : List.Forall₂ NatRep rd.key.val D.key := by
        have h1 := given_forall₂_getElem? hP.1 dl
        rw [hPD] at h1
        rw [List.getElem?_eq_getElem hdlt] at h1
        rw [hrdeq] at h1
        exact h1.2.1
      rw [kd_keyPlaces_eq c.prog dl kk al D hPD] at hps
      obtain ⟨hlt, hkp⟩ := kd_mapM_getElem _ _ _ hps m.val hm
      have hlen : m.val < rd.key.val.length := by rw [hkey.length_eq]; exact hlt
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) rd.key m =
          ok rd.key.val[m.val] := Lemma.Link.Lists.vec_index_ok _ _ _ (List.getElem?_eq_getElem hlen)
      rw [hidx]
      simp only [Std.bind_ok]
      obtain ⟨hh, hlabr⟩ := kd_forall₂_getElem hkey (j := m.val) hlen
      obtain ⟨o, hor, ho⟩ := spec_imp_exists (kd_member_expr_spec ctx c.prog hP d' rd.key.val[m.val])
      rw [hor]
      simp only [Std.bind_ok]
      rw [hdl, hPD] at ho
      dsimp only at ho
      have hlabv : rd.key.val[m.val].val = D.key[m.val] := hlabr.1
      rw [hlabv] at ho
      cases hmem : D.member D.key[m.val] with
      | none => simp [KdKeyPlace, hmem] at hkp
      | some md =>
        rw [hmem] at ho
        obtain ⟨e, rfl, he⟩ := ho
        simp only
        obtain ⟨⟨p, h2⟩, hr2, hg, hpp⟩ := spec_imp_exists
          (kd_member_place_spec heap i rd.key.val[m.val] e (.mk dl kk al) D.key[m.val] md.expr hwf hroom hI'
            hlabr he)
        rw [hr2]
        refine ⟨p, h2, rfl, hg.1, hg.2.1, hg.2.2.2 hsm, hg.2.2.1, ?_⟩
        intro q hq
        have : ps[m.val] = ⟨(Instance.mk dl kk al).frame D.key[m.val], md.expr⟩ := by
          have := hkp
          simp only [KdKeyPlace, hmem, Option.map_some, Option.some.injEq] at this
          exact this.symm
        have hq' : q = ps[m.val] := by
          rw [List.getElem?_eq_getElem hm] at hq; exact (Option.some.inj hq).symm
        rw [hq', this]
        exact hpp

end Lemma.Proofs
