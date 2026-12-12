module
public import Proofs.Room.Q49Tail

/-! `plan::room::query_room`, the middle part (`qrC`, the code of the Rust from `ins1` to `v`): the
global walks, the request, the place table, the closure and the heap (`Room.Hq`, `Room.H0`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

/-- `key_parts_below`: `Room.Kb`. -/
theorem key_parts_below_spec (P : Program) (r : U128) (R : Nat) (hr : r.val = cl R) (dn : U128)
    (hd : dn.val = cl P.definitions.length) (b : U128) (B : Nat) (hb : b.val = cl B) :
    plan.room.key_parts_below r dn b ⦃ x => x.val = cl (Kb P B R) ⦄ := by
  unfold plan.room.key_parts_below
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  step with key_parts_spec r R hr dn _ hd as ⟨k, hk⟩
  step with sat_add_cl r 1#u128 R 1 hr h1 as ⟨i1, hi1⟩
  step with sat_mul_cl dn b _ B hd hb as ⟨i2, hi2⟩
  step with sat_mul_cl i1 i2 _ _ hi1 hi2 as ⟨i3, hi3⟩
  step with sat_add_cl k i3 _ _ hk hi3 as ⟨x, hx⟩
  exact hx

/-- The code of `query_room` from `ins1` to `v`. -/
def qrC (program : ir.program.Program) (dn keys rho_max rho_u bound dc hq0 ins gst hglob : U128)
    (folds2 : plan.room.Folds) (reg : plan.room.Regions) : Result U128 := do
  let ins1 ← plan.bound.sat_mul plan.room.CM ins
  let gst1 ← plan.bound.sat_mul plan.room.CM gst
  let hglob1 ← plan.bound.sat_add hglob reg.rel
  let i5 ← plan.bound.sat_add 1#u128 folds2.binmax
  let given ← plan.bound.sat_mul i5 reg.given
  let hglob2 ← plan.bound.sat_add hglob1 given
  let (mg, amount_member) ← plan.room.given_members program
  let i4 ← plan.room.units program
  let amount_given ← if i4 > 0#u128
                       then ok amount_member
                       else ok false
  let hsup ← if mg > 0#u128
               then plan.room.REQ_CAP
               else ok 0#u128
  let ku ← plan.room.key_parts rho_u dn
  let hureq ←
    if amount_given
    then
      do
      let i5 ← plan.bound.sat_add rho_u 1#u128
      let i6 ← plan.bound.sat_add ku 4#u128
      let i7 ← plan.bound.sat_mul i5 i6
      let i8 ← plan.bound.sat_add ku 1#u128
      let i9 ← plan.bound.sat_mul 4#u128 i8
      let i10 ← plan.bound.sat_add i7 i9
      let i11 ← plan.room.FACTORS
      plan.bound.sat_mul i11 i10
    else ok 0#u128
  let rreq ←
    if amount_given
    then
      do
      let i5 ← plan.bound.sat_add rho_u 2#u128
      let i6 ← plan.bound.sat_add ku 1#u128
      let i7 ← plan.bound.sat_mul i5 i6
      let i8 ← plan.room.FACTORS
      plan.bound.sat_mul i8 i7
    else ok 0#u128
  let rr_static ← plan.bound.sat_mul plan.room.CM folds2.rr
  let i5 ← plan.bound.sat_add folds2.rr folds2.mat
  let i6 ← plan.bound.sat_mul plan.room.CM i5
  let i7 ← plan.bound.sat_add dc i6
  let i8 ← plan.bound.sat_mul 3#u128 rreq
  let pid ← plan.bound.sat_add i7 i8
  let sum_rr ← plan.bound.sat_add rr_static rreq
  let i9 ← plan.bound.sat_mul reg.ent_max dc
  let meets ← plan.bound.sat_add dc i9
  let i10 ← plan.bound.sat_mul reg.ent_max rr_static
  let i11 ← plan.bound.sat_add sum_rr i10
  let i12 ← plan.bound.sat_add i11 reg.sw
  let edges ← plan.bound.sat_add i12 1#u128
  let ks ← plan.room.key_parts rho_max dn
  let kk ← plan.room.key_parts_below rho_max dn folds2.binmax
  let j13 ← plan.bound.sat_mul 3#u128 kk
  let j14 ← plan.bound.sat_add 1#u128 j13
  let hren_cells ← plan.bound.sat_mul reg.hren j14
  let i13 ← plan.bound.sat_add hq0 hsup
  let i14 ← plan.bound.sat_add i13 hureq
  let i15 ← plan.bound.sat_add i14 reg.hpath
  let i16 ← plan.bound.sat_add i15 hren_cells
  let hq ← plan.bound.sat_add i16 hglob2
  let i17 ← 1#u128 <<< 41#i32
  let i18 ← 1#u128 <<< 32#i32
  let i19 ← i17 + i18
  let i20 ← i19 + 1#u128
  let i21 ← plan.room.K_HEAP
  let i22 ← plan.bound.sat_mul i21 bound
  let i23 ← plan.bound.sat_add i20 i22
  let i24 ← plan.bound.sat_mul bound bound
  let i25 ← plan.bound.sat_mul 2#u128 i24
  let h0 ← plan.bound.sat_add i23 i25
  let v ← plan.bound.sat_add h0 hq
  qrD program ks keys rho_max v dc pid meets edges rr_static mg ins1 gst1 i4 folds2 reg

theorem qrC_spec (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (N : Nat) (hin : PlanInputs rp ra P A)
    (dn keys rho_max rho_u bound dc hq0 ins gst hglob : U128)
    (folds2 : plan.room.Folds) (reg : plan.room.Regions)
    (hdn : dn.val = cl P.definitions.length) (hkeys : keys.val = cl (κ P))
    (hrm : rho_max.val = cl (rhoMax P A N)) (hru : rho_u.val = cl (rhoU P A N))
    (hb : bound.val = cl (P.bound A N)) (hdc : dc.val = cl (Dc P A N))
    (hq0v : hq0.val = cl (Hq0 P A N))
    (hins : ins.val = cl ((List.range P.definitions.length).map (P.framesOf A N)).sum)
    (hgst : gst.val = cl ((List.range P.definitions.length).map (gstAt P A N)).sum)
    (hhg : hglob.val = cl ((List.range P.definitions.length).map (hglobAt P A N)).sum)
    (hW : Walk2 P A N folds2)
    (hreg : RegAcc P A N P.definitions.length reg.hpath reg.hren reg.sw reg.ent_max reg.rel
      reg.given) :
    qrC rp dn keys rho_max rho_u bound dc hq0 ins gst hglob folds2 reg ⦃ r =>
      r.val = cl (P.queryRoom A N) ⦄ := by
  have hprog : ProgramRep rp P := hin.1
  have h1 : (1#u128 : U128).val = cl 1 := lit_cl 1 _ rfl (by unfold planCap; omega)
  have h2 : (2#u128 : U128).val = cl 2 := lit_cl 2 _ rfl (by unfold planCap; omega)
  have h3 : (3#u128 : U128).val = cl 3 := lit_cl 3 _ rfl (by unfold planCap; omega)
  have hpath : reg.hpath.val = cl (Hpath P A N) := hreg.hpath
  have hren : reg.hren.val = cl (Hren P A N) := hreg.hren
  have hsw : reg.sw.val = cl (Sw P A N) := hreg.sw
  have hent : reg.ent_max.val = cl (entMax P A N) := hreg.ent
  unfold qrC
  step with sat_mul_cl plan.room.CM ins _ _ cm_val hins as ⟨ins1, hins1⟩
  have hins1' : ins1.val = cl (Ins P A N) := hins1
  step with sat_mul_cl plan.room.CM gst _ _ cm_val hgst as ⟨gst1, hgst1⟩
  have hgst1' : gst1.val = cl (Gst P A N) := hgst1
  step with sat_add_cl hglob reg.rel _ _ hhg hreg.rel as ⟨hglob1, hhglob1⟩
  step with sat_add_cl 1#u128 folds2.binmax _ _ h1 hW.binmax as ⟨i5g, hi5g⟩
  step with sat_mul_cl i5g reg.given _ _ hi5g hreg.given as ⟨given, hgiven⟩
  step with sat_add_cl hglob1 given _ _ hhglob1 hgiven as ⟨hglob2, hhglob2⟩
  have hhglob1' : hglob2.val = cl (Hglob P A N) := hhglob2
  step with given_members_spec rp P hprog as ⟨mg, am, hmg, ham⟩
  step with units_spec rp ra P A hin as ⟨i4, hi4⟩
  step with amount_given_spec P i4 hi4 am ham as ⟨ag, hag⟩
  step with hsup_spec P mg hmg as ⟨hsup, hhsup⟩
  step with key_parts_spec rho_u _ hru dn _ hdn as ⟨ku, hku⟩
  have hku' : ku.val = cl (Kd P (rhoU P A N)) := hku
  step with hureq_spec P A N ag hag rho_u ku hru hku' as ⟨hureq, hhureq⟩
  step with rreq_spec P A N ag hag rho_u ku hru hku' as ⟨rreq, hrreq⟩
  step with sat_mul_cl plan.room.CM folds2.rr _ _ cm_val hW.rr as ⟨rr_static, hrr⟩
  step with sat_add_cl _ _ _ _ hW.rr hW.mat as ⟨i5, hi5⟩
  step with sat_mul_cl plan.room.CM i5 _ _ cm_val hi5 as ⟨i6, hi6⟩
  step with sat_add_cl _ _ _ _ hdc hi6 as ⟨i7, hi7⟩
  step with sat_mul_cl _ _ _ _ h3 hrreq as ⟨i8, hi8⟩
  step with sat_add_cl _ _ _ _ hi7 hi8 as ⟨pid, hpid⟩
  have hpid' : pid.val = cl (Pid P A N) := hpid
  step with sat_add_cl _ _ _ _ hrr hrreq as ⟨sum_rr, hsum⟩
  have hsum' : sum_rr.val = cl (SumRR P A N) := hsum
  step with sat_mul_cl _ _ _ _ hent hdc as ⟨i9, hi9⟩
  step with sat_add_cl _ _ _ _ hdc hi9 as ⟨meets, hmeets⟩
  have hmeets' : meets.val = cl (Room.meets P A N) := hmeets
  step with sat_mul_cl _ _ _ _ hent hrr as ⟨i10, hi10⟩
  step with sat_add_cl _ _ _ _ hsum' hi10 as ⟨i11, hi11⟩
  step with sat_add_cl _ _ _ _ hi11 hsw as ⟨i12, hi12⟩
  step with sat_add_cl _ _ _ _ hi12 h1 as ⟨edges, hedges⟩
  have hedges' : edges.val = cl (edgesC P A N) := hedges
  step with key_parts_spec rho_max _ hrm dn _ hdn as ⟨ks, hks⟩
  have hks' : ks.val = cl (Kd P (rhoMax P A N)) := hks
  step with key_parts_below_spec P rho_max _ hrm dn hdn folds2.binmax _ hW.binmax as ⟨kk, hkk'⟩
  step with sat_mul_cl _ _ _ _ h3 hkk' as ⟨j13, hj13⟩
  step with sat_add_cl _ _ _ _ h1 hj13 as ⟨j14, hj14⟩
  step with sat_mul_cl _ _ _ _ hren hj14 as ⟨hren_cells, hhren_cells⟩
  step with sat_add_cl _ _ _ _ hq0v hhsup as ⟨i13, hi13⟩
  step with sat_add_cl _ _ _ _ hi13 hhureq as ⟨i14, hi14⟩
  step with sat_add_cl _ _ _ _ hi14 hpath as ⟨i15, hi15⟩
  step with sat_add_cl _ _ _ _ hi15 hhren_cells as ⟨i16, hi16⟩
  step with sat_add_cl _ _ _ _ hi16 hhglob1' as ⟨hq, hhq⟩
  have hhq' : hq.val = cl (Hq P A N) := hhq
  step with shl1_spec 41#i32 41 (by decide) (by omega) (by decide) (by decide) as ⟨i17, hi17⟩
  step with shl1_spec 32#i32 32 (by decide) (by omega) (by decide) (by decide) as ⟨i18, hi18⟩
  step as ⟨i19, hi19⟩
  step as ⟨i20, hi20⟩
  have hi20' : i20.val = cl (2 ^ 41 + 2 ^ 32 + 1) := by
    rw [hi20, hi19, hi17, hi18, cl_of_le (by unfold planCap; omega)]
  step with k_heap_spec as ⟨i21, hi21⟩
  step with sat_mul_cl _ _ _ _ hi21 hb as ⟨i22, hi22⟩
  step with sat_add_cl _ _ _ _ hi20' hi22 as ⟨i23, hi23⟩
  step with sat_mul_cl _ _ _ _ hb hb as ⟨i24, hi24⟩
  step with sat_mul_cl _ _ _ _ h2 hi24 as ⟨i25, hi25⟩
  step with sat_add_cl _ _ _ _ hi23 hi25 as ⟨h0, hh0⟩
  have hh0' : h0.val = cl (H0 P A N) := hh0
  step with sat_add_cl _ _ _ _ hh0' hhq' as ⟨v, hv⟩
  exact qrD_spec rp P A N hprog.2.1.length_eq ks keys rho_max v dc pid meets edges rr_static mg
    ins1 gst1 i4 folds2 reg hks' hkeys hrm hv hdc hpid' hmeets' hedges' hrr hmg hins1' hgst1' hi4 hW
    hren hsw

end Lemma.Link.RoomQ
