module
public import Proofs.MultiRangeShape
public import Proofs.Table.Slots
public import Proofs.Plan.TypesSame

/-! Every kept row belongs to one group in the lookup index. Hash collisions form
chains. Rows in a group agree on exact values and are sorted by the start of their
first range. Single ranges use the places table. Composite ranges use a shared
vector of positions. The local registry for single ranges is discarded when the
builder publishes the index. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec

namespace Lemma.Proofs

open Lemma.Ir

/-- The numbers of a pair of the Rust. -/
def kdPv (q : Usize × Usize) : Nat × Nat := (q.1.val, q.2.val)

/-! ## The key of a row in the index -/

/-- The hash `h` of the values of a key at the places that are not `P`: that of every key with the
same values there. -/
def KdHashIs (nodes : List ir.program.Node) (heap : eval.heap.Heap) (P : Nat → Bool)
    (kv : List Value) (h : Nat) : Prop :=
  ∀ (s : Slice Usize) (xs : List Value), List.Forall₂ (ValueRep nodes heap) (s.val.map (·.val)) xs →
    KdSamePts P kv xs → ∃ hv : Usize, kdHash heap P s = ok hv ∧ hv.val = h

/-- The place and kind of a key in the index: `0` and `0` for a key with no range, the place
after its range and the kind of the start of the range for a key with one range. -/
def KdTag (kv : List Value) (b c : Nat) : Prop :=
  (b = 0 ∧ c = 0 ∧ ∀ k, kdSpanAt kv k = false) ∨
  (∃ p v l hi, b = p + 1 ∧ kv[p]? = some v ∧ kdShapeOf v = .span l hi ∧ c = scKind l ∧
    ∀ k, kdSpanAt kv k = true → k = p)

/-- Single spans use their position plus one. For a composite the admitted shape
occupies slot zero, and four disjoint tags distinguish its first scalar kind. -/
def KdIndexedTag (rl : List (Instance × List Value)) (kv : List Value) (b c : Nat) : Prop :=
  KdTag kv b c ∨
    (b = 1 ∧ kdPositions kv = kdIntervalsOf rl ∧
      ∃ p q ps v l hi, kdIntervalsOf rl = p :: q :: ps ∧ kv[p]? = some v ∧
        kdShapeOf v = .span l hi ∧ c = scKind l + 4)

theorem KdTag.small {kv : List Value} {b c : Nat} (tag : KdTag kv b c) : c < 4 := by
  rcases tag with ⟨_,rfl,_⟩ | ⟨p,v,l,hi,_,_,_,rfl,_⟩
  · decide
  · exact kd_scKind_lt l

/-- The key of the row `m` in the index. -/
def KdRowKey (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (m : Nat) (κ : Nat × Nat × Nat) : Prop :=
  KdHashIs nodes heap (kdSpanAt (kdKeyOf rl m)) (kdKeyOf rl m) κ.1 ∧
    KdIndexedTag rl (kdKeyOf rl m) κ.2.1 κ.2.2

theorem kd_tag_spanAt {kv kv' : List Value} {b c : Nat} (h : KdTag kv b c) (h' : KdTag kv' b c) :
    kdSpanAt kv = kdSpanAt kv' := by
  funext k
  rcases h with ⟨hb, -, hall⟩ | ⟨p, v, l, hi, hb, hv, hs, -, hk⟩
  · rcases h' with ⟨-, -, hall'⟩ | ⟨p', -, -, -, hb', -, -, -, -⟩
    · rw [hall, hall']
    · omega
  · rcases h' with ⟨hb', -, -⟩ | ⟨p', v', l', hi', hb', hv', hs', -, hk'⟩
    · omega
    · have hpp : p = p' := by omega
      subst hpp
      by_cases hkp : k = p
      · subst hkp
        simp [kdSpanAt, hv, hv', hs, hs', kdIsSpan]
      · cases h1 : kdSpanAt kv k
        · cases h2 : kdSpanAt kv' k
          · rfl
          · exact absurd (hk' k h2) hkp
        · exact absurd (hk k h1) hkp

theorem kd_samePts_symm {P : Nat → Bool} {xa xb : List Value} (h : KdSamePts P xa xb) :
    KdSamePts P xb xa := by
  obtain ⟨hl, hs⟩ := h
  refine ⟨hl.symm, fun k hb ha hP => ?_⟩
  obtain ⟨s, h1, h2⟩ := hs k ha hb hP
  exact ⟨s, h2, h1⟩

theorem kd_samePts_trans {P : Nat → Bool} {xa xb xc : List Value} (h1 : KdSamePts P xa xb)
    (h2 : KdSamePts P xb xc) : KdSamePts P xa xc := by
  obtain ⟨hl1, hs1⟩ := h1
  obtain ⟨hl2, hs2⟩ := h2
  refine ⟨hl1.trans hl2, fun k ha hc hP => ?_⟩
  have hb : k < xb.length := by omega
  obtain ⟨s, hs, hs'⟩ := hs1 k ha hb hP
  obtain ⟨t, ht, ht'⟩ := hs2 k hb hc hP
  rw [hs'] at ht
  cases ht
  exact ⟨s, hs, ht'⟩

/-- A key whose parts all match some scalar has the same values as itself at the places that are
no range. -/
theorem kd_samePts_refl {kv : List Value} (hk : ∀ v ∈ kv, kdShapeOf v ≠ .never) :
    KdSamePts (kdSpanAt kv) kv kv := by
  refine ⟨rfl, fun k hk1 _ hP => ?_⟩
  cases hsh : kdShapeOf kv[k] with
  | point s => exact ⟨s, kd_shape_point hsh, kd_shape_point hsh⟩
  | span l h =>
    simp [kdSpanAt, List.getElem?_eq_getElem hk1, hsh, kdIsSpan] at hP
  | never => exact absurd hsh (hk _ (List.getElem_mem hk1))

/-! ## The chains of the keys -/

/-- The groups of the keys `ks`, `n` of them: `firsts` gives the first group of each key, `nx` the
group after each in the chain of its key. -/
structure KdChainOk (ks : List (Nat × Nat × Nat)) (nx : List (Option Nat))
    (firsts : eval.table.KeyTable) (n : Nat) : Prop where
  len_ks : ks.length = n
  len_next : nx.length = n
  wf : WfKeyTable firsts
  room : firsts.entries.val.length ≤ n
  get : ∀ a b c, keyGet firsts a b c = (kdGk ks (a, b, c)).head?
  next : ∀ (g : Nat) (hg : g < ks.length), nx[g]? = some (kdSucc (kdChain ks ks[g]) g)
  slots : firsts.slots.val.length ≤ max 16 (4 * firsts.entries.val.length)

theorem kd_chainOk_init (firsts : eval.table.KeyTable) (h0 : firsts.entries.val = [])
    (hw : WfKeyTable firsts) (hs : firsts.slots.val.length ≤ 16) : KdChainOk [] [] firsts 0 := by
  refine ⟨rfl, rfl, hw, by simp [h0], fun a b c => ?_, by simp, by omega⟩
  simp [keyGet, h0, kdGk]

/-- A key with no group gets a new group, the first of its chain. -/
theorem kd_chainOk_alone {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)}
    {firsts : eval.table.KeyTable} {n : Nat} (H : KdChainOk ks nx firsts n) {κ : Nat × Nat × Nat}
    (hhead : keyGet firsts κ.1 κ.2.1 κ.2.2 = none)
    {firsts' : eval.table.KeyTable} (hw' : WfKeyTable firsts')
    (hn' : firsts'.entries.val.length ≤ firsts.entries.val.length + 1)
    (hg' : ∀ a b c, keyGet firsts' a b c = (keyGet firsts a b c).or
      (if κ.1 = a ∧ κ.2.1 = b ∧ κ.2.2 = c then some n else none))
    (hs' : firsts'.slots.val.length ≤ max 16 (4 * firsts'.entries.val.length)) :
    KdChainOk (ks ++ [κ]) (nx ++ [none]) firsts' (n + 1) := by
  have hgk : kdGk ks κ = [] := by
    have := H.get κ.1 κ.2.1 κ.2.2
    rw [hhead] at this
    exact List.head?_eq_none_iff.mp this.symm
  have hkl := H.len_ks
  have hnl := H.len_next
  have hroom := H.room
  refine ⟨by simp [hkl], by simp [hnl], hw', by omega, fun a b c => ?_, fun g hg => ?_, hs'⟩
  · rw [hg' a b c, H.get a b c, kd_gk_append]
    by_cases hab : κ.1 = a ∧ κ.2.1 = b ∧ κ.2.2 = c
    · obtain ⟨h1, h2, h3⟩ := hab
      have : κ = (a, b, c) := by rw [← h1, ← h2, ← h3]
      subst this
      simp [hgk, hkl]
    · have hne' : κ ≠ (a, b, c) := by
        rintro rfl; exact hab ⟨rfl, rfl, rfl⟩
      simp only [hne', ↓reduceIte, List.append_nil]
      simp [hab]
  · rw [List.length_append, List.length_singleton] at hg
    by_cases hgl : g < ks.length
    · rw [List.getElem_append_left hgl, List.getElem?_append_left (by omega), H.next g hgl]
      have hne' : κ ≠ ks[g] := by
        intro he
        have : g ∈ kdGk ks κ := kd_gk_mem.mpr ⟨hgl, he.symm⟩
        rw [hgk] at this; cases this
      rw [kd_chain_old ks hne']
    · have : g = ks.length := by omega
      subst this
      rw [List.getElem_append_right (le_refl _), List.getElem?_append_right (by omega)]
      simp only [hnl, ← hkl, Nat.sub_self, List.getElem?_cons_zero, List.getElem_cons_zero]
      rw [kd_chain_new hgk]
      simp [kdSucc]

/-- A key with groups gets a new group after the first of its chain. -/
theorem kd_chainOk_after {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)}
    {firsts : eval.table.KeyTable} {n : Nat} (H : KdChainOk ks nx firsts n) {κ : Nat × Nat × Nat}
    {hd : Nat} (hhead : keyGet firsts κ.1 κ.2.1 κ.2.2 = some hd) {o : Option Nat}
    (ho : nx[hd]? = some o) :
    KdChainOk (ks ++ [κ]) ((nx ++ [o]).set hd (some n)) firsts (n + 1) := by
  have hkl := H.len_ks
  have hnl := H.len_next
  have hroom := H.room
  obtain ⟨rest, hgk⟩ : ∃ rest, kdGk ks κ = hd :: rest := by
    have := H.get κ.1 κ.2.1 κ.2.2
    rw [hhead] at this
    cases he : kdGk ks κ with
    | nil => rw [he] at this; cases this
    | cons a rest =>
      rw [he] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨rest, by rw [this]⟩
  obtain ⟨hdl, hdk⟩ := kd_gk_mem.mp (show hd ∈ kdGk ks κ by rw [hgk]; simp)
  have hnd := kd_gk_nodup ks κ
  rw [hgk, List.nodup_cons] at hnd
  have hold : kdChain ks κ = hd :: rest.reverse := by rw [kd_chain_of, hgk]
  have hnew : kdChain (ks ++ [κ]) κ = hd :: ks.length :: rest.reverse := kd_chain_add hgk
  have ho' : o = rest.reverse[0]? := by
    have := H.next hd hdl
    rw [ho, hdk, hold] at this
    simp only [Option.some.injEq] at this
    rw [this]
    simp [kdSucc]
  refine ⟨by simp [hkl], by simp [hnl], H.wf, by omega, fun a b c => ?_, fun g hg => ?_, H.slots⟩
  · rw [H.get a b c, kd_gk_append]
    by_cases hab : κ = (a, b, c)
    · rw [← hab, hgk]; simp
    · simp [hab]
  · rw [List.length_append, List.length_singleton] at hg
    have hdn : hd ≠ ks.length := by omega
    by_cases hgd : g = hd
    · subst hgd
      rw [List.getElem?_set_self (by simp; omega), List.getElem_append_left hdl, hdk, hnew]
      simp [kdSucc, hkl]
    · rw [List.getElem?_set_ne (Ne.symm hgd)]
      by_cases hgl : g < ks.length
      · rw [List.getElem?_append_left (by omega), H.next g hgl, List.getElem_append_left hgl]
        by_cases hk : ks[g] = κ
        · rw [hk, hold, hnew]
          have hgr : g ∈ rest := by
            have : g ∈ kdGk ks κ := kd_gk_mem.mpr ⟨hgl, hk⟩
            rw [hgk, List.mem_cons] at this
            rcases this with h | h
            · exact absurd h hgd
            · exact h
          rw [kd_succ_shift hgd (by omega)]
        · rw [kd_chain_old ks (Ne.symm hk)]
      · have : g = ks.length := by omega
        subst this
        rw [List.getElem?_append_right (by omega), List.getElem_append_right (le_refl _)]
        simp only [hnl, ← hkl, Nat.sub_self, List.getElem?_cons_zero, List.getElem_cons_zero,
          hnew, ho']
        have hne1 : (hd == ks.length) = false := by simp [hdn]
        simp [kdSucc, List.idxOf_cons, hne1]

/-! ## `group_of` -/

/-- The value of a triple of the Rust. -/
def kdTv (κ : Usize × Usize × Usize) : Nat × Nat × Nat := (κ.1.val, κ.2.1.val, κ.2.2.val)

/-- `group_of`: the group of the chain of the key `κ` whose first row has the same values as the
row at the places that are not `P`; or a new group, empty, of the key `κ`. -/
theorem kd_group_of_spec {M} {c : Merge.GroupHost M} {prior : List Execution.Event}
    {state : M} {limit : Nat} (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (index : eval.keyed.KeyedIndex) (rows : Slice eval.heap.Row) (vs : Slice Usize)
    (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (key : Usize × Usize × Usize) (row : Usize) (sk : Slice Usize)
    (hsk : List.Forall₂ (ValueRep nodes heap) (sk.val.map (·.val)) (kdKeyOf rl row.val))
    (P : Nat → Bool) (ranges : Slice Usize)
    (hr : ranges.val.map (·.val) = (List.range (kdKeyOf rl row.val).length).filter P)
    (ks : List (Nat × Nat × Nat))
    (H : KdChainOk ks (index.next.val.map (·.map (·.val))) index.firsts
      (kdGs index.groups.val).length)
    (hne : ∀ l ∈ kdGs index.groups.val, l ≠ [])
    (hmem : ∀ l ∈ kdGs index.groups.val, ∀ m ∈ l, m < rows.val.length)
    (few : (kdGs index.groups.val).length < limit) (room : (kdGs index.groups.val).length + 2 ≤ Usize.max) (capacity : limit ≤ Usize.max)
    (live : Merge.Active c.sort limit prior state) :
    eval.keyed.group_of c.buffer c.sort.limbs c.groups c.links heap index rows vs key (sk,ranges) state
    ⦃ result => c.toKeyHost.Post limit prior (fun r =>
      eval.keyed.group_of Merge.GroupHost.direct.buffer Merge.GroupHost.direct.sort.limbs
        Merge.GroupHost.direct.groups Merge.GroupHost.direct.links heap index rows vs key
        (sk,ranges) () = ok (.Ok r,()) ∧
      r.2.places = index.places ∧ r.2.multiple = index.multiple ∧
      ∃ ks', KdChainOk ks' (r.2.next.val.map (·.map (·.val))) r.2.firsts
          (kdGs r.2.groups.val).length ∧ ks'[r.1.val]? = some (kdTv key) ∧
        ((kdGs r.2.groups.val = kdGs index.groups.val ∧ ks' = ks ∧
            KdSamePts P (kdKeyOf rl (kdFirst (kdGs index.groups.val) r.1.val))
              (kdKeyOf rl row.val)) ∨
          (kdGs r.2.groups.val = kdGs index.groups.val ++ [[]] ∧ ks' = ks ++ [kdTv key] ∧
            r.1.val = (kdGs index.groups.val).length))) result ⦄ := by
  have hGl : (kdGs index.groups.val).length = index.groups.val.length := by simp [kdGs]
  have hkl := H.len_ks
  have hnl : index.next.val.length = index.groups.val.length := by
    have := H.len_next; simp only [List.length_map] at this; rw [this, hGl]
  obtain ⟨head,headCall,hhead⟩ := spec_imp_exists (get_spec index.firsts key H.wf)
  simp only [eval.keyed.group_of,headCall,bind_ok]
  set L := kdChain ks (kdTv key) with hL
  have hmemL : ∀ y ∈ L, y < ks.length ∧ ks[y]? = some (kdTv key) := by
    intro y hy
    rw [hL, kd_chain_mem, kd_gk_mem] at hy
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨hy1, by rw [List.getElem?_eq_getElem hy1, hy2]⟩
  have hwL : ∀ y ∈ L, y < index.groups.val.length ∧ (kdGs index.groups.val).getD y [] ≠ [] ∧
      kdFirst (kdGs index.groups.val) y < rows.val.length := by
    intro y hy
    have hy1 := (hmemL y hy).1
    have hyg : y < (kdGs index.groups.val).length := by omega
    have hne' := hne _ (List.getElem_mem hyg)
    have hgd : (kdGs index.groups.val).getD y [] = (kdGs index.groups.val)[y] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyg]
    refine ⟨by omega, by rw [hgd]; exact hne', ?_⟩
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne'
    have ha : kdFirst (kdGs index.groups.val) y = a := by
      unfold kdFirst; rw [hgd, hal]; rfl
    rw [ha]
    exact hmem _ (List.getElem_mem hyg) a (by rw [hal]; exact List.mem_cons_self)
  have hnextL : ∀ (j : Nat) (hj : j < L.length),
      index.next.val[L[j]]?.map (·.map (·.val)) = some L[j + 1]? := by
    intro j hj
    obtain ⟨hy1, hy2⟩ := hmemL L[j] (List.getElem_mem hj)
    have := H.next L[j] hy1
    rw [List.getElem?_map] at this
    rw [this, List.getElem?_eq_getElem hy1, Option.some.injEq] at *
    rw [hy2]
    unfold kdSucc
    rw [← hL, (kd_chain_nodup ks _).idxOf_getElem j hj]
  have hheadL : head.map (·.val) = L.head? := by
    rw [hhead, hL, kd_chain_head, H.get]
    rfl
  have lengthEq : sk.val.length = (kdKeyOf rl row.val).length := by simpa using hsk.length_eq
  obtain ⟨⟨decision,t⟩,call,post⟩ := spec_imp_exists
    (kd_walk_checked (host := c.toKeyHost) heap rows vs rl hrows P index.groups index.next sk
      (kdKeyOf rl row.val) hsk ranges (by rw [lengthEq]; exact hr) L (kd_chain_nodup ks _)
      hwL hnextL head hheadL live)
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases decision with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,Merge.KeyHost.Post] using post
  | Ok found =>
  obtain ⟨active,valid⟩ := post
  obtain ⟨other,replay,expected⟩ := Merge.KeyHost.result
    (kd_walk_checked (host := Merge.KeyHost.direct) heap rows vs rl hrows P index.groups
      index.next sk (kdKeyOf rl row.val) hsk ranges (by rw [lengthEq]; exact hr)
      L (kd_chain_nodup ks _) hwL hnextL head hheadL
      (Merge.KeyHost.begin_call (prior := []) (s := ()) (n := 0)
        (c := Merge.KeyHost.direct) trivial))
  have eq := valid.unique expected
  subst other
  obtain ⟨hf1,hf2⟩ := valid
  simp only [Merge.GroupHost.direct,replay,uncurry,bind_ok]
  cases found with
  | some g =>
    obtain ⟨hgL, hgs,-⟩ := hf1 g rfl
    obtain ⟨hgk, hgv⟩ := hmemL g.val hgL
    apply (spec_ok _).mpr
    exact ⟨active,rfl,rfl, rfl, ks, H, hgv, Or.inl ⟨rfl, rfl, hgs⟩⟩
  | none =>
    simp only
    have hGm : index.groups.val.length < Usize.max := by omega
    obtain ⟨groups2,pushGroup,hgroups2⟩ := spec_imp_exists (alloc.vec.Vec.push_spec index.groups
      (alloc.vec.Vec.new Usize) hGm)
    obtain ⟨nextState,⟨write,grouped⟩ | ⟨reason,write,stop⟩⟩ := c.group active (by omega) (by omega) pushGroup
    case inr =>
      simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,Merge.KeyHost.Post]
      exact stop
    simp only [write,uncurry,bind_ok]
    have hg2 : kdGs groups2.val = kdGs index.groups.val ++ [[]] := by
      simp [kdGs, hgroups2, alloc.vec.Vec.new]
    cases head with
    | none =>
      have hhd : keyGet index.firsts (kdTv key).1 (kdTv key).2.1 (kdTv key).2.2 = none := by
        have := hhead
        simp only [Option.map_none] at this
        exact this.symm
      simp only
      obtain ⟨next2,push,hnext2⟩ := spec_imp_exists (alloc.vec.Vec.push_spec index.next none (by omega))
      obtain ⟨nextState,⟨write,linked⟩ | ⟨reason,write,stop⟩⟩ := c.link grouped (by omega) (by omega) push
      case inr =>
        simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Merge.KeyHost.Post]
        exact stop
      simp only [write,uncurry,bind_ok]
      have hroomf : index.firsts.entries.val.length + 2 ≤ Usize.max := by
        have := H.room; omega
      obtain ⟨⟨added,fs2⟩,insert,hins,hwq,hsq⟩ := spec_imp_exists
        (Lemma.Bytes.insert_slots_spec index.firsts key (alloc.vec.Vec.len index.groups) H.wf
          (fun _ => by omega))
      obtain ⟨nextState,⟨write,paid⟩ | ⟨reason,write,stop⟩⟩ := c.mark linked (by have := H.room; omega) insert
      case inr =>
        simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Merge.KeyHost.Post]
        exact stop
      simp only [write,uncurry,bind_ok]
      have hslq := Lemma.Bytes.Inserted.slots_le hins hsq H.slots
      obtain ⟨hnq, -⟩ := kd_inserted_props hins
      have hgq := keyGet_inserted hins
      simp only at hnq hgq hwq ⊢
      apply (spec_ok _).mpr
      have hnx : (next2.val.map (·.map (·.val))) =
          index.next.val.map (·.map (·.val)) ++ [none] := by simp [hnext2]
      refine ⟨paid,?_,rfl,rfl,ks ++ [kdTv key], ?_, ?_, Or.inr ⟨hg2, rfl, by simp [hGl]⟩⟩
      · simp [Merge.KeyHost.direct,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
          pushGroup,push,insert,uncurry]
      · rw [hnx, hg2, List.length_append, List.length_singleton]
        refine kd_chainOk_alone H hhd hwq hnq (fun a b c => ?_) hslq
        rw [hgq a b c]
        simp [kdTv, hGl]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp [hkl, hGl]
    | some hd =>
      have hhd : keyGet index.firsts (kdTv key).1 (kdTv key).2.1 (kdTv key).2.2 = some hd.val := by
        have := hhead
        simp only [Option.map_some] at this
        exact this.symm
      have hdl : hd.val < index.next.val.length := by
        have : hd.val ∈ L := by
          rw [hL, kd_chain_mem]
          have h2 := H.get (kdTv key).1 (kdTv key).2.1 (kdTv key).2.2
          rw [hhd] at h2
          cases he : kdGk ks (kdTv key) with
          | nil => rw [he] at h2; cases h2
          | cons a l => rw [he] at h2; simp at h2; subst h2; simp
        have := (hwL _ this).1
        omega
      simp only
      obtain ⟨o,readNext,ho⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec index.next hd hdl)
      change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Usize)) index.next hd = ok o at readNext
      simp only [readNext,bind_ok]
      obtain ⟨next2,push,hnext2⟩ := spec_imp_exists (alloc.vec.Vec.push_spec index.next o (by omega))
      obtain ⟨nextState,⟨write,linked⟩ | ⟨reason,write,stop⟩⟩ := c.link grouped (by omega) (by omega) push
      case inr =>
        simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Merge.KeyHost.Post]
        exact stop
      simp only [write,uncurry,bind_ok]
      obtain ⟨⟨w,back⟩,update,hw,hback⟩ := spec_imp_exists
        (alloc.vec.Vec.index_mut_usize_spec next2 hd (by simp [hnext2]; omega))
      rw [← alloc.vec.Vec.index_mut_slice_index] at update
      simp only [update,bind_ok,uncurry,hback,spec_ok]
      have hnx : ((next2.set hd (some (alloc.vec.Vec.len index.groups))).val.map (·.map (·.val))) =
          ((index.next.val.map (·.map (·.val))) ++ [o.map (·.val)]).set hd.val
            (some (kdGs index.groups.val).length) := by
        simp [hnext2, List.map_set, hGl]
      refine ⟨linked,?_,rfl,rfl,ks ++ [kdTv key], ?_, ?_, Or.inr ⟨hg2, rfl, by simp [hGl]⟩⟩
      · simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
          pushGroup,push,-alloc.vec.Vec.index_mut_slice_index,update,uncurry,hback]
      · rw [hnx, hg2, List.length_append, List.length_singleton]
        refine kd_chainOk_after H hhd ?_
        rw [List.getElem?_map, List.getElem?_eq_getElem hdl, ho]
        rfl
      · rw [List.getElem?_append_right (by simp; omega)]
        simp [hkl, hGl]


/-! ## The shapes of a key -/

/-- The loop over the parts of a key in `keyed_index`: whether every part matches some scalar,
and then the places of its ranges. -/
theorem kd_index_shapes_spec {M} {host : Merge.KeyHost M} {prior : List Execution.Event}
    {state : M} {limit : Nat} (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (small : ((List.range kv.length).filter (kdSpanAt kv)).length ≤ limit)
    (room : limit ≤ Usize.max) (live : Merge.Active host.sort limit prior state) :
    eval.keyed.index_shapes host.buffer.plantypingSlotSelfUsizeInst host.sort.limbs
      heap key state ⦃ r => host.Post limit prior (fun parts =>
      (parts.1 = true ↔ ∀ v ∈ kv, kdShapeOf v ≠ .never) ∧
      (parts.1 = true → parts.2.val.map (·.val) = (List.range kv.length).filter (kdSpanAt kv))) r ⦄ := by
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hmax := key.property
  unfold eval.keyed.index_shapes eval.keyed.index_shapes_loop
  apply loop.spec_decr_nat
    (measure := fun (s : M × alloc.vec.Vec Usize × Usize) => key.val.length - s.2.2.val)
    (inv := fun s => Merge.Active host.sort limit prior s.1 ∧ s.2.2.val ≤ key.val.length ∧
      (∀ (j : Nat) (hj : j < s.2.2.val) (hj' : j < kv.length), kdShapeOf kv[j] ≠ .never) ∧
      s.2.1.val.map (·.val) = (List.range s.2.2.val).filter (kdSpanAt kv))
  · rintro ⟨current,ranges,k⟩ ⟨here,hkl,hall,hrs⟩
    simp only at here hkl hall hrs ⊢
    unfold eval.keyed.index_shapes_loop.body
    by_cases done : k ≥ key.len
    · simp only [done,↓reduceIte,spec_ok]
      have hke : k.val = kv.length := by scalar_tac
      refine ⟨here,⟨fun _ v hv => ?_,fun _ => rfl⟩,fun _ => by rwa [← hke]⟩
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hv
      exact hall j (by omega) hj
    simp only [done,↓reduceIte]
    have hlt : k.val < key.val.length := by scalar_tac
    step as ⟨x,hx⟩
    obtain ⟨hkx,hxv⟩ := kd_forall₂_getElem hk (j := k.val) (by simpa using hlt)
    have rep : ValueRep nodes heap x.val kv[k.val] := by simpa [hx] using hxv
    obtain ⟨sh,_,call,hsh⟩ := kd_shape_of_checked heap x kv[k.val] nodes rep
    obtain ⟨⟨r,t⟩,get,post⟩ := spec_imp_exists (Merge.KeyHost.comparison (c := host) here call)
    change eval.keyed.try_shape_of host.sort.limbs heap x current = _ at get
    simp only [get,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    cases r with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from,Merge.KeyHost.Post] using post
    | Ok value =>
    obtain ⟨active,rfl⟩ := post
    have hsucc := kd_places_succ (kdSpanAt kv) k.val
    have hsa : kdSpanAt kv k.val = kdIsSpan (kdShapeOf kv[k.val]) := by
      simp [kdSpanAt,List.getElem?_eq_getElem hkx]
    have advance (good : kdShapeOf kv[k.val] ≠ .never) :
        ∀ j < k.val + 1, ∀ hj : j < kv.length, kdShapeOf kv[j] ≠ .never := by
      intro j hj bound
      by_cases lt : j < k.val
      · exact hall j lt bound
      · have : j = k.val := by omega
        subst j; exact good
    cases value with
    | Never =>
      simp only [bind_ok,spec_ok]
      exact ⟨active,⟨(fun h => nomatch h),fun h => absurd hsh
        (h _ (List.getElem_mem hkx))⟩,fun h => by cases h⟩
    | Point a kk =>
      obtain ⟨-,s,hs,-⟩ := hsh
      simp only [bind_ok]
      step as ⟨k1,hk1⟩
      exact ⟨active,by omega,by rw [hk1]; exact advance (by rw [hs]; simp),
        by rw [hk1,hsucc,hrs,hsa,hs]; simp [kdIsSpan],by omega⟩
    | Span lo hi kk =>
      obtain ⟨_,_,_,_,_,_,_,hs,_,_,_⟩ := hsh
      have few : ranges.val.length < limit := by
        have sub : (List.range (k.val + 1)).filter (kdSpanAt kv) ⊆
            (List.range kv.length).filter (kdSpanAt kv) := by
          intro j hj
          simp only [List.mem_filter,List.mem_range] at hj ⊢
          exact ⟨by omega,hj.2⟩
        have le := (((List.nodup_range).filter (kdSpanAt kv)).subperm sub).length_le.trans small
        rw [hsucc,← hrs,hsa,hs] at le
        simpa [kdIsSpan] using le
      obtain ⟨ranges2,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ranges k (by omega))
      obtain ⟨u,⟨put,ready⟩ | ⟨reason,put,stop⟩⟩ := host.store active few room push
      case inr =>
        simp [put,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Merge.KeyHost.Post]
        exact stop
      simp only [put,bind_ok,uncurry]
      step as ⟨k1,hk1⟩
      exact ⟨ready,by omega,by rw [hk1]; exact advance (by rw [hs]; simp),
        by rw [hk1,hsucc,← hrs,hsa,hs,eq]; simp [kdIsSpan],by omega⟩
  · exact ⟨live,by simp,fun _ j => absurd j (by simp),by simp [alloc.vec.Vec.new]⟩

/-! ## The groups of the index -/

open Classical in
/-- The rows below `i` whose parts all match some scalar. -/
noncomputable def kdKeptUpto (rl : List (Instance × List Value)) (i : Nat) : List Nat :=
  (List.range i).filter (kdKeptB rl)

open Classical in
theorem kd_keptUpto_succ (rl : List (Instance × List Value)) (i : Nat) :
    kdKeptUpto rl (i + 1) = kdKeptUpto rl i ++ (if KdKept rl i then [i] else []) := by
  unfold kdKeptUpto
  rw [List.range_succ, List.filter_append]
  by_cases h : KdKept rl i <;> simp [h, kdKeptB]

theorem kd_keptUpto_pos {rl : List (Instance × List Value)} {i : Nat} (h : KdKept rl i) :
    kdKeptUpto rl (i + 1) = kdKeptUpto rl i ++ [i] := by
  classical
  rw [kd_keptUpto_succ]; simp [h]

theorem kd_keptUpto_neg {rl : List (Instance × List Value)} {i : Nat} (h : ¬ KdKept rl i) :
    kdKeptUpto rl (i + 1) = kdKeptUpto rl i := by
  classical
  rw [kd_keptUpto_succ]; simp [h]

theorem kd_keptUpto_mem {rl : List (Instance × List Value)} {i m : Nat} :
    m ∈ kdKeptUpto rl i ↔ m < i ∧ KdKept rl m := by
  simp [kdKeptUpto, kdKeptB]

/-- The first range used to sort groups of a key, when present. -/
def kdSpanOf (rl : List (Instance × List Value)) (κ : Nat × Nat × Nat) : Option Nat :=
  if 4 ≤ κ.2.2 then (kdIntervalsOf rl).head? else if κ.2.1 = 0 then none else some (κ.2.1 - 1)

/-- The groups `gs` of the rows `K`, with their keys `ks`, chains `nx` and first groups `firsts`:
every group has rows, every row of `K` is in one group, a row of a group has the key of the group,
and the rows of a group have the same values at the places that are no range. -/
structure KdIdxInv (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (K : List Nat) (gs : List (List Nat))
    (ks : List (Nat × Nat × Nat)) (nx : List (Option Nat)) (firsts : eval.table.KeyTable) : Prop where
  chain : KdChainOk ks nx firsts gs.length
  ne : ∀ l ∈ gs, l ≠ []
  perm : gs.flatten.Perm K
  key : ∀ (g : Nat) (hg : g < ks.length), ∀ m ∈ gs.getD g [], KdRowKey nodes heap rl m ks[g]
  same : ∀ g, ∀ m ∈ gs.getD g [], ∀ m' ∈ gs.getD g [],
    KdSamePts (kdSpanAt (kdKeyOf rl m)) (kdKeyOf rl m) (kdKeyOf rl m')

/-- For a single range, every key length and range position of a row of `K` is in
`places`, and so is every key of `pidx`; every place of `places` is below its length. -/
structure KdPlacesOk (rl : List (Instance × List Value)) (K : List Nat)
    (places : List (Nat × Nat)) (pidx : eval.table.KeyTable) (i : Nat) : Prop where
  wf : WfKeyTable pidx
  room : pidx.entries.val.length ≤ i
  len : places.length ≤ i
  get : ∀ a b c, keyGet pidx a b c ≠ none → (a, b) ∈ places
  mem : (kdIntervalsOf rl).length ≤ 1 → ∀ m ∈ K, ∀ p, kdSpanAt (kdKeyOf rl m) p = true → ((kdKeyOf rl m).length, p) ∈ places
  lt : ∀ q ∈ places, q.2 < q.1
  slots : pidx.slots.val.length ≤ max 16 (4 * pidx.entries.val.length)

theorem kd_idxInv_init (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (firsts : eval.table.KeyTable)
    (h0 : firsts.entries.val = []) (hw : WfKeyTable firsts) (hs : firsts.slots.val.length ≤ 16) :
    KdIdxInv nodes heap rl [] [] [] [] firsts :=
  ⟨kd_chainOk_init firsts h0 hw hs, by simp, by simp, by simp, by simp⟩

theorem kd_length_le_flatten {gs : List (List Nat)} (hne : ∀ l ∈ gs, l ≠ []) :
    gs.length ≤ gs.flatten.length := by
  induction gs with
  | nil => simp
  | cons l gs ih =>
    have h1 : l ≠ [] := hne l (by simp)
    have h2 := ih (fun l' hl' => hne l' (by simp [hl']))
    have h3 : 1 ≤ l.length := by
      cases l with
      | nil => exact absurd rfl h1
      | cons _ _ => simp
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem kd_first_mem {gs : List (List Nat)} {g : Nat} (hne : gs.getD g [] ≠ []) :
    kdFirst gs g ∈ gs.getD g [] := by
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  unfold kdFirst
  rw [hal]
  exact List.mem_cons_self

/-- Rows in a group share the same range positions. -/
theorem kd_rowKey_spanAt {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {m m' : Nat} {κ : Nat × Nat × Nat}
    (h : KdRowKey nodes heap rl m κ) (h' : KdRowKey nodes heap rl m' κ) :
    kdSpanAt (kdKeyOf rl m) = kdSpanAt (kdKeyOf rl m') :=
  by
    rcases h.2 with ha | ⟨_,ea,p,q,ps,v,l,r,_,_,_,eq⟩ <;>
      rcases h'.2 with hb | ⟨_,eb,p',q',ps',v',l',r',_,_,_,eq'⟩
    · exact kd_tag_spanAt ha hb
    · have := ha.small; omega
    · have := hb.small; omega
    · funext k
      have mem (kv : List Value) : k ∈ kdPositions kv ↔ kdSpanAt kv k = true := by
        simp only [kdPositions,List.mem_filter,List.mem_range]
        exact ⟨And.right,fun hk => ⟨kd_spanAt_lt hk,hk⟩⟩
      rw [Bool.eq_iff_iff,← mem,← mem,ea,eb]

/-- The kept row `i` joins the group `g` of its key `κ`: a group of the groups `gs`, whose first row
has its values, or a new group. -/
theorem kd_idxInv_add {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {K : List Nat} {gs : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl K gs ks nx firsts) {i : Nat} (hi : KdKept rl i)
    {κ : Nat × Nat × Nat} (hk : KdRowKey nodes heap rl i κ)
    {gs1 : List (List Nat)} {ks' : List (Nat × Nat × Nat)} {nx' : List (Option Nat)}
    {firsts' : eval.table.KeyTable} {g : Nat} (hC : KdChainOk ks' nx' firsts' gs1.length)
    (hg : ks'[g]? = some κ)
    (hcase : (gs1 = gs ∧ ks' = ks ∧
        KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl (kdFirst gs g)) (kdKeyOf rl i)) ∨
      (gs1 = gs ++ [[]] ∧ ks' = ks ++ [κ] ∧ g = gs.length)) :
    KdIdxInv nodes heap rl (K ++ [i]) (gs1.set g (gs1.getD g [] ++ [i])) ks' nx' firsts' := by
  have hgl : g < ks'.length := (List.getElem?_eq_some_iff.mp hg).1
  have hkg : ks'[g] = κ := (List.getElem?_eq_some_iff.mp hg).2
  have hC1 := hC.len_ks
  have hg1 : g < gs1.length := by omega
  have hrefl : KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl i) (kdKeyOf rl i) :=
    kd_samePts_refl hi.2
  have hgd : (gs1.set g (gs1.getD g [] ++ [i])).getD g [] = gs1.getD g [] ++ [i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hg1]
  have hgo : ∀ g', g' ≠ g → (gs1.set g (gs1.getD g [] ++ [i])).getD g' [] = gs1.getD g' [] := by
    intro g' hne
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  -- the rows of the old group `g`, and the facts about them
  have hold : ∀ g', g' < gs1.length → ∀ m ∈ gs1.getD g' [], g' < gs.length ∧
      gs1.getD g' [] = gs.getD g' [] ∧ g' < ks.length ∧ ks'[g']? = ks[g']? := by
    intro g' hg' m hm
    have hkl := H.chain.len_ks
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hg', rfl, by omega, rfl⟩
    · simp only [List.length_append, List.length_singleton] at hg'
      by_cases hlt : g' < gs.length
      · refine ⟨hlt, ?_, by omega, ?_⟩
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · rw [List.getElem?_append_left (by omega)]
      · have : g' = gs.length := by omega
        subst this
        simp [List.getD_eq_getElem?_getD] at hm
  refine ⟨by rw [List.length_set]; exact hC, fun l hl => ?_, ?_, fun g' hg' m hm => ?_,
    fun g' m hm m' hm' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    rw [List.length_set] at hj
    by_cases hjg : j = g
    · subst hjg
      rw [List.getElem_set_self]
      simp
    · rw [List.getElem_set_ne (Ne.symm hjg)]
      rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, rfl⟩
      · exact H.ne _ (List.getElem_mem _)
      · have h2 : (gs ++ [[]]).length = gs.length + 1 := by simp
        have hjl : j < gs.length := by omega
        rw [List.getElem_append_left hjl]
        exact H.ne _ (List.getElem_mem _)
  · have e : (gs1.set g (gs1.getD g [] ++ [i])).flatten.Perm (gs1.flatten ++ [i]) := by
      have := kd_flatten_set_append gs1 g hg1 i
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg1] using this
    refine e.trans (List.Perm.append_right [i] ?_)
    rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact H.perm
    · simpa using H.perm
  · by_cases hgg : g' = g
    · subst hgg
      rw [hgd, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 m hm
        rw [he] at hm
        have := H.key g' hks m hm
        have e : κ = ks[g'] := by
          rw [hg, List.getElem?_eq_getElem hks] at hkk; exact Option.some.inj hkk
        rw [hkg, e]; exact this
      · rw [hkg]; exact hk
    · rw [hgo g' hgg] at hm
      obtain ⟨hgs, he, hks, hkk⟩ := hold g' (by omega) m hm
      rw [he] at hm
      rw [List.getElem?_eq_getElem hks, List.getElem?_eq_getElem hg'] at hkk
      simp only [Option.some.injEq] at hkk
      rw [hkk]; exact H.key g' hks m hm
  · by_cases hgg : g' = g
    · subst hgg
      rw [hgd, List.mem_append, List.mem_singleton] at hm hm'
      -- every old row of the group has the key `κ`, and so the places of `i`
      have hkey : ∀ x ∈ gs1.getD g' [], KdRowKey nodes heap rl x κ := by
        intro x hx
        obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 x hx
        rw [he] at hx
        have e : κ = ks[g'] := by
          rw [hg, List.getElem?_eq_getElem hks] at hkk; exact Option.some.inj hkk
        rw [e]; exact H.key g' hks x hx
      have hsp : ∀ x ∈ gs1.getD g' [], kdSpanAt (kdKeyOf rl x) = kdSpanAt (kdKeyOf rl i) :=
        fun x hx => kd_rowKey_spanAt (hkey x hx) hk
      -- an old row has the values of `i`
      have hto : ∀ x ∈ gs1.getD g' [],
          KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl x) (kdKeyOf rl i) := by
        intro x hx
        obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 x hx
        rcases hcase with ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl⟩
        · rw [he] at hx
          have hne : gs1.getD g' [] ≠ [] := by
            intro h; rw [h] at hx; cases hx
          have hf := kd_first_mem hne
          have h1 := H.same g' x hx _ hf
          rw [hsp x hx] at h1
          exact kd_samePts_trans h1 hs
        · simp [List.getD_eq_getElem?_getD] at hx
      rcases hm with hm | rfl
      · rcases hm' with hm' | rfl
        · obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 m hm
          have hm2 := hm; rw [he] at hm2
          have hm2' := hm'; rw [he] at hm2'
          exact H.same g' m hm2 m' hm2'
        · rw [hsp m hm]; exact hto m hm
      · rcases hm' with hm' | rfl
        · exact kd_samePts_symm (hto m' hm')
        · exact hrefl
    · rw [hgo g' hgg] at hm hm'
      have hg' : g' < gs1.length := by
        by_contra hc
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : gs1.length ≤ g')] at hm
      obtain ⟨hgs, he, -, -⟩ := hold g' hg' m hm
      rw [he] at hm hm'
      exact H.same g' m hm m' hm'


/-! ## The places and keys of a row -/

theorem kd_tag_nil {kv : List Value} (h : (List.range kv.length).filter (kdSpanAt kv) = []) :
    KdTag kv 0 0 := by
  refine Or.inl ⟨rfl, rfl, fun k => ?_⟩
  cases hk : kdSpanAt kv k
  · rfl
  · have : k ∈ (List.range kv.length).filter (kdSpanAt kv) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (kd_spanAt_lt hk), hk⟩
    rw [h] at this; cases this

theorem kd_tag_one {kv : List Value} {p : Nat}
    (h : (List.range kv.length).filter (kdSpanAt kv) = [p]) {v : Value} (hv : kv[p]? = some v)
    {s : Sc} (hst : kdStart (kdShapeOf v) = some s) : KdTag kv (p + 1) (scKind s) := by
  have hall : ∀ k, kdSpanAt kv k = true → k = p := by
    intro k hk
    have : k ∈ (List.range kv.length).filter (kdSpanAt kv) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (kd_spanAt_lt hk), hk⟩
    rw [h, List.mem_singleton] at this; exact this
  have hp : kdSpanAt kv p = true := by
    have : p ∈ (List.range kv.length).filter (kdSpanAt kv) := by rw [h]; simp
    exact (List.mem_filter.mp this).2
  have hsp : kdIsSpan (kdShapeOf v) = true := by simpa [kdSpanAt, hv] using hp
  cases hsh : kdShapeOf v with
  | span l hi =>
    rw [hsh] at hst
    simp only [kdStart, Option.some.injEq] at hst
    subst hst
    exact Or.inr ⟨p, v, l, hi, rfl, hv, hsh, rfl, hall⟩
  | point _ => rw [hsh] at hsp; cases hsp
  | never => rw [hsh] at hsp; cases hsp

theorem kd_hashIs_of {nodes : List ir.program.Node} {heap : eval.heap.Heap} {P : Nat → Bool}
    {key : Slice Usize} {kv : List Value}
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv) {h : Usize}
    (hh : kdHash heap P key = ok h) : KdHashIs nodes heap P kv h.val := by
  intro s xs hs hsame
  refine ⟨h, ?_, rfl⟩
  rw [← kd_hash_congr heap P key s nodes kv xs hk hs hsame]
  exact hh

/-! ## The places of the ranges after a row -/

theorem kd_placesOk_succ {rl : List (Instance × List Value)} {K : List Nat}
    {places : List (Nat × Nat)} {pidx : eval.table.KeyTable} {i : Nat}
    (H : KdPlacesOk rl K places pidx i) : KdPlacesOk rl K places pidx (i + 1) :=
  ⟨H.wf, by have := H.room; omega, by have := H.len; omega, H.get, H.mem, H.lt, H.slots⟩

theorem kd_placesOk_plain {rl : List (Instance × List Value)} {K : List Nat}
    {places : List (Nat × Nat)} {pidx : eval.table.KeyTable} {i : Nat}
    (H : KdPlacesOk rl K places pidx i) {x : Nat} (hx : ∀ p, kdSpanAt (kdKeyOf rl x) p = false) :
    KdPlacesOk rl (K ++ [x]) places pidx (i + 1) := by
  refine ⟨H.wf, by have := H.room; omega, by have := H.len; omega, H.get, fun few m hm p hp => ?_, H.lt,
    H.slots⟩
  rw [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact H.mem few m hm p hp
  · rw [hx p] at hp; cases hp

theorem kd_placesOk_span {rl : List (Instance × List Value)} {K : List Nat}
    {places : List (Nat × Nat)} {pidx : eval.table.KeyTable} {i : Nat}
    (H : KdPlacesOk rl K places pidx i) {x p : Nat}
    (hx : ∀ k, kdSpanAt (kdKeyOf rl x) k = true → k = p) (hpx : p < (kdKeyOf rl x).length)
    {key : Usize × Usize × Usize} (hkey : key.1.val = (kdKeyOf rl x).length ∧ key.2.1.val = p ∧
      key.2.2.val = 0)
    {added : Bool} {pidx' : eval.table.KeyTable} (hins : Inserted pidx key 0#usize (added, pidx'))
    (hsa : added = true →
      Lemma.Bytes.SlotsAdd pidx.entries.val.length pidx.slots.val.length pidx'.slots.val.length)
    (hw' : WfKeyTable pidx') {places' : List (Nat × Nat)}
    (hp' : places' = if added then places ++ [((kdKeyOf rl x).length, p)] else places) :
    KdPlacesOk rl (K ++ [x]) places' pidx' (i + 1) := by
  obtain ⟨hn, hiff⟩ := kd_inserted_props hins
  simp only at hn hiff
  have hroom := H.room
  have hlen := H.len
  have hsub : places ⊆ places' := by
    intro q hq; rw [hp']; split <;> simp [hq]
  have hin : ((kdKeyOf rl x).length, p) ∈ places' := by
    rcases hins with ⟨rfl, -, -⟩ | ⟨rfl, ⟨e, he, hek⟩, ht⟩
    · rw [hp']; simp
    · rw [hp']
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : keyGet pidx' key.1.val key.2.1.val key.2.2.val ≠ none :=
        (hiff _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
      rw [ht] at this
      have := H.get _ _ _ this
      rwa [hkey.1, hkey.2.1] at this
  refine ⟨hw', by omega, ?_, fun a b c hg => ?_, fun few m hm k hk => ?_, fun q hq => ?_,
    Lemma.Bytes.Inserted.slots_le hins hsa H.slots⟩
  · rw [hp']
    split
    · rw [List.length_append, List.length_singleton]; omega
    · omega
  · rcases (hiff a b c).mp hg with hg | ⟨h1, h2, -⟩
    · exact hsub (H.get a b c hg)
    · rw [← h1, ← h2, hkey.1, hkey.2.1]; exact hin
  · rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hsub (H.mem few m hm k hk)
    · rw [hx k hk]; exact hin
  · rw [hp'] at hq
    split at hq
    · rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact H.lt q hq
      · exact hpx
    · exact H.lt q hq

/-- The composite registry is empty until a kept key has multiple ranges.
Then it contains just the common vector of positions. -/
def KdMultiple (rl : List (Instance × List Value)) (K : List Nat)
    (shapes : List (alloc.vec.Vec Usize)) : Prop :=
  (shapes = [] ∧ (K = [] ∨ (kdIntervalsOf rl).length ≤ 1)) ∨
    (∃ entry, shapes = [entry] ∧ entry.val.map (·.val) = kdIntervalsOf rl ∧
      K ≠ [] ∧ 1 < (kdIntervalsOf rl).length)

/-! ## The first loop of `keyed_index` -/

/-- The index after the rows below `i`: the groups of the kept rows below `i` (`KdIdxInv`), the
first range of each group and the registry of single or composite positions. -/
def KdLoopInv (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (i : Nat) (kt : eval.table.KeyTable)
    (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (v1 : alloc.vec.Vec (Option Usize))
    (v2 : alloc.vec.Vec (Usize × Usize)) (shapes : alloc.vec.Vec (alloc.vec.Vec Usize)) (kt1 : eval.table.KeyTable)
    (spans : alloc.vec.Vec (Option Usize)) : Prop :=
  ∃ ks, KdIdxInv nodes heap rl (kdKeptUpto rl i) (kdGs v.val) ks (v1.val.map (·.map (·.val))) kt ∧
    spans.val.map (·.map (·.val)) = ks.map (kdSpanOf rl) ∧
    KdPlacesOk rl (kdKeptUpto rl i) (v2.val.map kdPv) kt1 i ∧
    KdMultiple rl (kdKeptUpto rl i) shapes.val

theorem kd_members_lt {gs : List (List Nat)} {K : List Nat} {n : Nat} (hp : gs.flatten.Perm K)
    (hK : ∀ m ∈ K, m < n) : ∀ l ∈ gs, ∀ m ∈ l, m < n :=
  fun l hl m hm => hK m (hp.subset (List.mem_flatten.mpr ⟨l, hl, hm⟩))

theorem kd_groups_le {gs : List (List Nat)} {K : List Nat} (hne : ∀ l ∈ gs, l ≠ [])
    (hp : gs.flatten.Perm K) : gs.length ≤ K.length := by
  have := kd_length_le_flatten hne
  rw [hp.length_eq] at this
  exact this

theorem kd_group_le {gs : List (List Nat)} {K : List Nat} (hp : gs.flatten.Perm K) (g : Nat) :
    (gs.getD g []).length ≤ K.length := by
  rw [← hp.length_eq]
  by_cases hg : g < gs.length
  · have := (List.sublist_flatten_of_mem (List.getElem_mem hg)).length_le
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg] using this
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : gs.length ≤ g)]

theorem kd_keptUpto_length (rl : List (Instance × List Value)) (i : Nat) :
    (kdKeptUpto rl i).length ≤ i := by
  unfold kdKeptUpto
  exact (List.length_filter_le _ _).trans (by simp)

theorem kd_gs_push (groups : alloc.vec.Vec (alloc.vec.Vec Usize)) (g : Usize)
    (hg : g.val < groups.val.length) (x : Usize) (v7 : alloc.vec.Vec Usize)
    (hv7 : v7.val = groups.val[g.val].val ++ [x]) :
    kdGs (groups.set g v7).val =
      (kdGs groups.val).set g.val ((kdGs groups.val).getD g.val [] ++ [x.val]) := by
  simp [kdGs, alloc.vec.Vec.set_val_eq, List.map_set, hv7, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hg]

/-- A kept row joins its group: the groups, chains and places of the rows below `i + 1`. -/
theorem kd_loopInv_join {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {i : Nat} {gs : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {fs : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl (kdKeptUpto rl i) gs ks nx fs) (hkk : KdKept rl i)
    {κ : Nat × Nat × Nat} (hk : KdRowKey nodes heap rl i κ)
    {gs1 : List (List Nat)} {ks' : List (Nat × Nat × Nat)} {nx' : List (Option Nat)}
    {fs' : eval.table.KeyTable} {g : Nat} (hC : KdChainOk ks' nx' fs' gs1.length)
    (hg : ks'[g]? = some κ)
    (hcase : (gs1 = gs ∧ ks' = ks ∧
        KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl (kdFirst gs g)) (kdKeyOf rl i)) ∨
      (gs1 = gs ++ [[]] ∧ ks' = ks ++ [κ] ∧ g = gs.length)) :
    KdIdxInv nodes heap rl (kdKeptUpto rl (i + 1)) (gs1.set g (gs1.getD g [] ++ [i])) ks' nx' fs' := by
  rw [kd_keptUpto_pos hkk]
  exact kd_idxInv_add H hkk hk hC hg hcase

/-! ## The second loop of `keyed_index`: the rows of a group with a range, by start -/

/-- The rows of `l` are in the order of the starts of their parts at `p`. -/
def KdSortedBy (rl : List (Instance × List Value)) (p : Nat) (l : List Nat) : Prop :=
  ∀ (x y : Nat) (hxy : x < y) (hy : y < l.length),
    Sc.cmp (kdSt rl p l[x]) (kdSt rl p l[y]) ≠ some .gt

/-- The members in the order `order`. -/
theorem kd_index_order_spec (members order : alloc.vec.Vec Usize)
    (ho : ∀ o ∈ order.val, o.val < members.val.length) :
    eval.keyed.sort_groups_loop0_loop0 members order (alloc.vec.Vec.new Usize) 0#usize
      ⦃ sorted => sorted.val = order.val.map (fun o => members.val.getD o.val 0#usize) ⦄ := by
  unfold eval.keyed.sort_groups_loop0_loop0
  have hmax := order.property
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Usize × Usize) => order.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ order.val.length ∧
      s.1.val = (order.val.take s.2.val).map (fun o => members.val.getD o.val 0#usize))
  · rintro ⟨sorted, m⟩ ⟨hm, hs⟩
    unfold eval.keyed.sort_groups_loop0_loop0.body
    simp only at hm hs ⊢
    by_cases hlt : m < alloc.vec.Vec.len order
    · simp only [hlt, ↓reduceIte]
      have hlt' : m.val < order.val.length := by scalar_tac
      have hol := ho _ (List.getElem_mem hlt')
      step as ⟨o, hov⟩
      have hol' : o.val < members.val.length := by rw [hov]; exact hol
      step as ⟨x, hx⟩
      have hsl : sorted.val.length < Usize.max := by
        rw [hs]; simp; omega
      step as ⟨sorted1, hsorted1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hsorted1, hs, hm1]
      simp only [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
        List.map_append, List.map_cons, List.map_nil]
      congr 2
      simp [hx, hov, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hol]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : m.val = order.val.length := by scalar_tac
      rw [hs, this, List.take_length]
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

/-- The rows of a group with the range at `p`, sorted by the positions `order` of their starts
`xs`: a permutation of the rows, in the order of their starts. -/
theorem kd_sort_props (rl : List (Instance × List Value)) (p : Nat)
    (members order sorted : alloc.vec.Vec Usize) (xs : List Value)
    (hxl : xs.length = members.val.length)
    (hxv' : ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
      scOf xs[j] = some (kdSt rl p members.val[j].val))
    (hperm : (order.val.map (·.val)).Perm (List.range xs.length))
    (hsorted : (order.val.map (·.val)).Pairwise (Merge.SB (Merge.notAfter false xs)))
    (ho : ∀ o ∈ order.val, o.val < members.val.length)
    (hs : sorted.val = order.val.map (fun o => members.val.getD o.val 0#usize)) :
    (sorted.val.map (·.val)).Perm (members.val.map (·.val)) ∧
      KdSortedBy rl p (sorted.val.map (·.val)) := by
  have hsv : sorted.val.map (·.val) =
      (order.val.map (·.val)).map (fun o => (members.val.map (·.val)).getD o 0) := by
    rw [hs]
    simp only [List.map_map]
    apply List.map_congr_left
    intro o hoo
    have := ho o hoo
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  refine ⟨?_, fun x y hxy hy => ?_⟩
  · have hm : (List.range members.val.length).map (fun o => (members.val.map (·.val)).getD o 0) =
        members.val.map (·.val) := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      have hn : n < members.val.length := by simpa using h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    have hp1 := hperm.map (fun o => (members.val.map (·.val)).getD o 0)
    rw [hxl, hm] at hp1
    rw [hsv]; exact hp1
  · have hy' : y < (order.val.map (·.val)).length := by
      have := congrArg List.length hsv; simp at this hy ⊢; omega
    have hx : x < (order.val.map (·.val)).length := by omega
    have hsb := List.pairwise_iff_getElem.mp hsorted x y hx hy' hxy
    have hna := hsb.1
    have hox : (order.val.map (·.val))[x] < xs.length :=
      List.mem_range.mp (hperm.subset (List.getElem_mem hx))
    have hoy : (order.val.map (·.val))[y] < xs.length :=
      List.mem_range.mp (hperm.subset (List.getElem_mem hy'))
    simp only [Merge.notAfter, Merge.goesAfter, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      Merge.keyAt_eq hox, Merge.keyAt_eq hoy] at hna
    have h1 := hxv' _ hox (by omega)
    have h2 := hxv' _ hoy (by omega)
    unfold opCmp at hna
    rw [h1, h2] at hna
    have ex : (sorted.val.map (·.val))[x] = members.val[(order.val.map (·.val))[x]].val := by
      simp only [hsv, List.getElem_map, List.getD_eq_getElem?_getD]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp at hox; omega)]
      simp
    have ey : (sorted.val.map (·.val))[y] = members.val[(order.val.map (·.val))[y]].val := by
      simp only [hsv, List.getElem_map, List.getD_eq_getElem?_getD]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp at hoy; omega)]
      simp
    rw [ex, ey]
    simpa using hna


/-- A row of a group with a range at `p` has a part at `p` that is a range, of the kind of the
group. -/
theorem kd_rowAt_of_key {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (rows : Slice eval.heap.Row) {rl : List (Instance × List Value)} {m p : Nat}
    {κ : Nat × Nat × Nat} (hk : KdRowKey nodes heap rl m κ) (hp : kdSpanOf rl κ = some p)
    (hm : m < rows.val.length) : KdRowAt rows rl p m ∧ scKind (kdSt rl p m) = κ.2.2 % 4 := by
  suffices ∃ v l hi, (kdKeyOf rl m)[p]? = some v ∧ kdShapeOf v = .span l hi ∧ κ.2.2 % 4 = scKind l by
    obtain ⟨v,l,hi,hv,hs,hc⟩ := this
    have hpart : kdPart rl p m = v := by simp [kdPart,List.getD_eq_getElem?_getD,hv]
    refine ⟨⟨hm,(List.getElem?_eq_some_iff.mp hv).1,by rw [hpart,hs]; simp⟩,?_⟩
    simp [kdSt,hpart,hs,kdStart,hc]
  rcases hk.2 with tag | ⟨_,_,p',q,ps,v,l,hi,he,hv,hs,hc⟩
  · simp only [kdSpanOf,Nat.not_le.mpr tag.small,ite_false] at hp
    rcases tag with ⟨hb,_,_⟩ | ⟨p',v,l,hi,hb,hv,hs,hc,_⟩
    · simp [hb] at hp
    · simp [hb] at hp
      subst p'
      exact ⟨v,l,hi,hv,hs,by rw [hc,Nat.mod_eq_of_lt (kd_scKind_lt l)]⟩
  · have h4 : 4 ≤ κ.2.2 := by omega
    simp [kdSpanOf,h4,he] at hp
    subst p'
    exact ⟨v,l,hi,hv,hs,by rw [hc,Nat.add_mod_right,Nat.mod_eq_of_lt (kd_scKind_lt l)]⟩

theorem kd_gs_set (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (g : Usize) (x : alloc.vec.Vec Usize)
    (g' : Nat) :
    (kdGs (v.set g x).val).getD g' [] =
      if g' = g.val ∧ g.val < v.val.length then x.val.map (·.val) else (kdGs v.val).getD g' [] := by
  unfold kdGs
  rw [alloc.vec.Vec.set_val_eq, List.map_set]
  by_cases h : g' = g.val ∧ g.val < v.val.length
  · obtain ⟨rfl, hl⟩ := h
    simp [List.getD_eq_getElem?_getD, hl]
  · simp only [h, ↓reduceIte]
    by_cases hg : g' = g.val
    · have hl : ¬ g.val < v.val.length := fun hl => h ⟨hg, hl⟩
      rw [List.set_eq_of_length_le (by simp; omega)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hg)]

theorem kd_gs_getD_eq {v w : alloc.vec.Vec (alloc.vec.Vec Usize)} {g : Nat}
    (h : v.val[g]? = w.val[g]?) : (kdGs v.val).getD g [] = (kdGs w.val).getD g [] := by
  simp [kdGs, List.getD_eq_getElem?_getD, h]

/-- For equal starts the original position decides the order. The
permutation is consequently fixed even when the host reuses capacity. -/
def KdOrdering (rl : List (Instance × List Value)) (span : Option Nat)
    (members sorted : List Nat) : Prop :=
  match span with
  | none => sorted = members
  | some p => ∃ order : List Nat, order.Perm (List.range members.length) ∧
      order.Pairwise (Merge.SB (fun i j =>
        !((kdSt rl p (members.getD i 0)).cmp (kdSt rl p (members.getD j 0)) == some .gt))) ∧
      sorted = order.map (fun i => members.getD i 0)

theorem KdOrdering.unique {rl span members a b}
    (left : KdOrdering rl span members a) (right : KdOrdering rl span members b) : a = b := by
  cases span with
  | none => exact Eq.trans left (Eq.symm right)
  | some p =>
    obtain ⟨l,pl,sl,rfl⟩ := left
    obtain ⟨r,pr,sr,rfl⟩ := right
    rw [Merge.sb_unique (pl.trans pr.symm) sl sr]

theorem kd_ordering (rl : List (Instance × List Value)) (p : Nat)
    (members order sorted : alloc.vec.Vec Usize) (xs : List Value)
    (hxl : xs.length = members.val.length)
    (hx : ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
      scOf xs[j] = some (kdSt rl p members.val[j].val))
    (hperm : (order.val.map (·.val)).Perm (List.range xs.length))
    (hsorted : (order.val.map (·.val)).Pairwise (Merge.SB (Merge.notAfter false xs)))
    (hs : sorted.val = order.val.map (fun o => members.val.getD o.val 0#usize)) :
    KdOrdering rl (some p) (members.val.map (·.val)) (sorted.val.map (·.val)) := by
  have scalar (i : Nat) (lt : i < xs.length) :
      scOf (Merge.keyAt xs i) = some (kdSt rl p ((members.val.map (·.val)).getD i 0)) := by
    have hm : i < members.val.length := by omega
    rw [Merge.keyAt_eq lt,hx i lt hm]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hm]
  refine ⟨order.val.map (·.val),by simpa [hxl] using hperm,?_,?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    have pair := List.pairwise_iff_getElem.mp hsorted i j hi hj lt
    have a := scalar _ (List.mem_range.mp (hperm.subset (List.getElem_mem hi)))
    have b := scalar _ (List.mem_range.mp (hperm.subset (List.getElem_mem hj)))
    simp only [Merge.SB,Merge.notAfter,Merge.goesAfter,opCmp,a,b,
      Bool.false_eq_true,ite_false] at pair
    exact pair
  · rw [hs,List.map_map,List.map_map]
    apply List.map_congr_left
    intro o ho
    have lt := List.mem_range.mp (hperm.subset (List.mem_map_of_mem (f := (·.val)) ho))
    rw [hxl] at lt
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]

theorem kd_groups_unique {rl : List (Instance × List Value)}
    {ks : List (Nat × Nat × Nat)} {v a b : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (hlen : ks.length = v.val.length) (ha : a.val.length = v.val.length)
    (hb : b.val.length = v.val.length)
    (sa : ∀ g (hg : g < ks.length), KdOrdering rl (kdSpanOf rl ks[g])
      ((kdGs v.val).getD g []) ((kdGs a.val).getD g []))
    (sb : ∀ g (hg : g < ks.length), KdOrdering rl (kdSpanOf rl ks[g])
      ((kdGs v.val).getD g []) ((kdGs b.val).getD g [])) : a = b := by
  apply alloc.vec.Vec.ext
  apply List.ext_getElem (ha.trans hb.symm)
  intro g hga hgb
  have eq := (sa g (by omega)).unique (sb g (by omega))
  simp only [kdGs,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem hga,List.getElem?_eq_getElem hgb,Option.map_some,Option.getD_some] at eq
  exact alloc.vec.Vec.ext _ _ (rr_ids_inj eq)

/-- Groups are sorted independently, with one shared allocation history.
The positions of the untouched suffix still refer to the original rows. -/
theorem kd_index_sort_loop_spec {M} {c : Merge.SortHost M}
    {prior : List Execution.Event} {state : M} (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (v0 : alloc.vec.Vec (alloc.vec.Vec Usize)) (spans : alloc.vec.Vec (Option Usize))
    (ks : List (Nat × Nat × Nat)) (hsp : spans.val.map (·.map (·.val)) = ks.map (kdSpanOf rl))
    (hkl : ks.length = v0.val.length)
    (hkey : ∀ (g : Nat) (hg : g < ks.length), ∀ m ∈ (kdGs v0.val).getD g [],
      KdRowKey nodes heap rl m ks[g])
    (hmem : ∀ l ∈ kdGs v0.val, ∀ m ∈ l, m < rows.val.length)
    (size : ∀ g, ((kdGs v0.val).getD g []).length ≤ rows.val.length)
    (live : c.Live (max rows.val.length vs.val.length) prior state) :
    eval.keyed.sort_groups c.limbs c.slots heap rows vs v0 spans state ⦃ r =>
      c.Post (max rows.val.length vs.val.length) prior (fun v =>
      v.val.length = v0.val.length ∧
      (∀ (g : Nat) (hg : g < ks.length), KdOrdering rl (kdSpanOf rl ks[g])
        ((kdGs v0.val).getD g []) ((kdGs v.val).getD g [])) ∧
      (∀ g, ((kdGs v.val).getD g []).Perm ((kdGs v0.val).getD g [])) ∧
      ∀ (g : Nat) (hg : g < ks.length) (p : Nat), kdSpanOf rl ks[g] = some p →
        KdSortedBy rl p ((kdGs v.val).getD g [])) r ⦄ := by
  have hspl : spans.val.length = ks.length := by simpa using congrArg List.length hsp
  unfold eval.keyed.sort_groups eval.keyed.sort_groups_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec Usize) × M × Usize) => v0.val.length - s.2.2.val)
    (inv := fun s => c.Live (max rows.val.length vs.val.length) prior s.2.1 ∧ s.2.2.val ≤ v0.val.length ∧ s.1.val.length = v0.val.length ∧
      (∀ g', s.2.2.val ≤ g' → s.1.val[g']? = v0.val[g']?) ∧
      ∀ g' < s.2.2.val,
        (∀ hg' : g' < ks.length, KdOrdering rl (kdSpanOf rl ks[g'])
          ((kdGs v0.val).getD g' []) ((kdGs s.1.val).getD g' [])) ∧
        ((kdGs s.1.val).getD g' []).Perm ((kdGs v0.val).getD g' []) ∧
        ∀ (hg : g' < ks.length) (p : Nat), kdSpanOf rl ks[g'] = some p →
          KdSortedBy rl p ((kdGs s.1.val).getD g' []))
  · rintro ⟨v, current, g⟩ ⟨active, hg, hvl, hrest, hdone⟩
    simp only at active hg hvl hrest hdone
    unfold eval.keyed.sort_groups_loop0.body
    by_cases hlt : g ≥ alloc.vec.Vec.len v
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : g.val = v0.val.length := by scalar_tac
      refine ⟨active,hvl,fun j hj => (hdone j (by omega)).1 hj,
        fun g' => ?_, fun g' hg' p hp => (hdone g' (by omega)).2.2 hg' p hp⟩
      by_cases hgg : g' < g.val
      · exact (hdone g' hgg).2.1
      · rw [kd_gs_getD_eq (hrest g' (by omega))]
    · simp only [hlt, ↓reduceIte]
      have hlt' : g.val < v.val.length := by scalar_tac
      have hgk : g.val < ks.length := by omega
      step as ⟨o, ho⟩
      have hom : o.map (·.val) = kdSpanOf rl ks[g.val] := by
        have := congrArg (·[g.val]?) hsp
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : g.val < spans.val.length),
          List.getElem?_eq_getElem hgk, Option.map_some, Option.some.injEq] at this
        rw [ho]; exact this
      have hvg : v.val[g.val]? = v0.val[g.val]? := hrest g.val (le_refl _)
      cases o with
      | none =>
        simp only
        step as ⟨g1, hg1⟩
        refine ⟨active,by omega, hvl, fun g' hg' => hrest g' (by omega), fun g' hg' => ?_, by omega⟩
        by_cases hgg : g' < g.val
        · exact hdone g' hgg
        · have : g' = g.val := by omega
          subst this
          rw [kd_gs_getD_eq hvg]
          refine ⟨fun _ => ?_,List.Perm.refl _, fun _ p hp => ?_⟩
          · rw [← hom]; rfl
          rw [← hom] at hp; cases hp
      | some p =>
        simp only
        have hp : kdSpanOf rl ks[g.val] = some p.val := by rw [← hom]; rfl
        step as ⟨members, hmembers⟩
        have hmv : members.val.map (·.val) = (kdGs v0.val).getD g.val [] := by
          rw [← kd_gs_getD_eq hvg]
          simp [kdGs, hmembers, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
        have hgl0 : g.val < (kdGs v0.val).length := by simp [kdGs]; omega
        have hmm : ∀ m ∈ members.val, m.val ∈ (kdGs v0.val).getD g.val [] := by
          intro m hm; rw [← hmv]; exact List.mem_map_of_mem hm
        have hlt0 : ∀ m ∈ members.val, m.val < rows.val.length := by
          intro m hm
          have h1 := hmm m hm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl0, Option.getD_some] at h1
          exact hmem _ (List.getElem_mem hgl0) _ h1
        have hra : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val ∧
            scKind (kdSt rl p.val m.val) = ks[g.val].2.2 % 4 :=
          fun m hm => kd_rowAt_of_key rows (hkey g.val hgk m.val (hmm m hm)) hp (hlt0 m hm)
        have short : members.val.length ≤ rows.val.length := by
          simpa only [← hmv,List.length_map] using size g.val
        obtain ⟨⟨decision,t⟩,call,post⟩ := spec_imp_exists (kd_range_order_spec
          heap rows vs rl hrows members.deref p (ks[g.val].2.2 % 4)
          (by rw [deref_val]; exact fun m hm => (hra m hm).1)
          (by rw [deref_val]; exact fun m hm => (hra m hm).2)
          (by rw [deref_val]; exact short.trans (le_max_left _ _)) active)
        simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        cases decision with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,Merge.SortHost.Post] using post
        | Ok pair =>
        obtain ⟨starts,order⟩ := pair
        obtain ⟨ready,xs,_,hxl,hxv',hperm,hsorted⟩ := post
        simp only [deref_val] at hxl hxv'
        have ho' : ∀ o ∈ order.val, o.val < members.val.length := by
          intro o hoo
          have := List.mem_range.mp (hperm.subset (List.mem_map_of_mem (f := (·.val)) hoo))
          omega
        have fits : order.len.val ≤ rows.val.length := by
          have := hperm.length_eq
          simp at this
          simp [this,hxl,short]
        obtain ⟨⟨decision,u⟩,reserve,granted⟩ := spec_imp_exists
          (Merge.SortHost.fresh ready order.len (fits.trans (le_max_left _ _)))
        simp only [reserve,uncurry,bind_ok]
        cases decision with
        | Err reason =>
          simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,Merge.SortHost.Post] using granted
        | Ok sorted =>
        obtain ⟨continued,rfl⟩ := granted
        simp only [bind_ok]
        step with kd_index_order_spec members order ho' as ⟨sorted, hs⟩
        obtain ⟨hP, hS⟩ := kd_sort_props rl p.val members order sorted xs hxl hxv' hperm hsorted
          ho' hs
        step with alloc.vec.Vec.index_mut_usize_spec v g hlt' as ⟨w, back, hv, hback⟩
        step as ⟨g1, hg1⟩
        rw [hback]
        refine ⟨continued,by omega, by simp [alloc.vec.Vec.set_val_eq, hvl], fun g' hg' => ?_,
          fun g' hg' => ?_, by omega⟩
        · have hne : g' ≠ g.val := by omega
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
          exact hrest g' (by omega)
        · rw [kd_gs_set]
          by_cases hgg : g' = g.val
          · subst hgg
            simp only [hlt', and_self, ↓reduceIte]
            refine ⟨fun _ => ?_,by rw [← hmv]; exact hP, fun _ p' hp' => ?_⟩
            · rw [hp,← hmv]
              exact kd_ordering rl p.val members order sorted xs hxl hxv' hperm hsorted hs
            rw [hp] at hp'
            cases hp'
            exact hS
          · simp only [hgg, false_and, ↓reduceIte]
            exact hdone g' (by omega)
  · exact ⟨live,by simp, rfl, fun g' _ => rfl, fun g' hg' => absurd hg' (by simp)⟩

/-! ## `keyed_index` -/

theorem kd_flatten_perm {gs gs' : List (List Nat)} (hl : gs'.length = gs.length)
    (hp : ∀ g, (gs'.getD g []).Perm (gs.getD g [])) : gs'.flatten.Perm gs.flatten := by
  induction gs generalizing gs' with
  | nil =>
    have : gs' = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this; exact List.Perm.refl _
  | cons l gs ih =>
    cases gs' with
    | nil => simp at hl
    | cons l' gs' =>
      simp only [List.flatten_cons]
      refine List.Perm.append (by simpa using hp 0) (ih (by simpa using hl) (fun g => ?_))
      simpa using hp (g + 1)

/-- Groups with the same rows in another order keep `KdIdxInv`. -/
theorem kd_idxInv_perm {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {K : List Nat} {gs gs' : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl K gs ks nx firsts) (hl : gs'.length = gs.length)
    (hp : ∀ g, (gs'.getD g []).Perm (gs.getD g [])) :
    KdIdxInv nodes heap rl K gs' ks nx firsts := by
  refine ⟨hl ▸ H.chain, fun l hl' => ?_, (kd_flatten_perm hl hp).trans H.perm,
    fun g hg m hm => H.key g hg m ((hp g).subset hm),
    fun g m hm m' hm' => H.same g m ((hp g).subset hm) m' ((hp g).subset hm')⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
  have hpj := hp j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := gs) (by omega : j < gs.length),
    Option.getD_some] at hpj
  intro h0
  rw [h0] at hpj
  exact H.ne _ (List.getElem_mem (show j < gs.length by omega)) (List.nil_perm.mp hpj)

/-- The index of `keyed_index`: the groups of the kept rows (`KdIdxInv`), the rows of a group
with a range in the order of the starts of their ranges, and the places of the ranges. -/
def KdIdx (nodes : List ir.program.Node) (heap : eval.heap.Heap) (n : Nat)
    (rl : List (Instance × List Value)) (L : eval.keyed.KeyedIndex) : Prop :=
  ∃ ks, KdIdxInv nodes heap rl (kdKeptUpto rl n) (kdGs L.groups.val) ks
      (L.next.val.map (·.map (·.val))) L.firsts ∧
    (∀ (g : Nat) (hg : g < ks.length) (p : Nat), kdSpanOf rl ks[g] = some p →
      KdSortedBy rl p ((kdGs L.groups.val).getD g [])) ∧
    (∃ registry, KdPlacesOk rl (kdKeptUpto rl n) (L.places.val.map kdPv) registry n) ∧
    KdMultiple rl (kdKeptUpto rl n) L.multiple.val

theorem kd_group_tag_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (key ranges : Slice Usize) (rl : List (Instance × List Value)) (i : Nat)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) (kdKeyOf rl i))
    (kept : KdKept rl i)
    (hr : ranges.val.map (·.val) =
      (List.range (kdKeyOf rl i).length).filter (kdSpanAt (kdKeyOf rl i)))
    (shape : RowsKeyParts rl) (shapes : alloc.vec.Vec (alloc.vec.Vec Usize))
    (registry : KdMultiple rl (kdKeptUpto rl i) shapes.val) :
    eval.keyed.group_tag heap key ranges shapes.deref ⦃ r =>
      KdRowKey nodes heap rl i (kdTv r.1) ∧ r.2.map (·.val) = kdSpanOf rl (kdTv r.1) ∧
      (if 1 < ranges.val.length then r.1.2.1.val = 1 else
      match r.2 with
      | none => ∀ k, kdSpanAt (kdKeyOf rl i) k = false
      | some p => p.val < (kdKeyOf rl i).length ∧
        ∀ k, kdSpanAt (kdKeyOf rl i) k = true → k = p.val) ⦄ := by
  set kv := kdKeyOf rl i
  have len : key.val.length = kv.length := by simpa using hk.length_eq
  unfold eval.keyed.group_tag
  step with kd_hash_points_spec heap key ranges (kdSpanAt kv) nodes kv hk (by rw [len]; exact hr)
    as ⟨h,hh⟩
  have hash := kd_hashIs_of hk hh
  have declared : ranges.val.map (·.val) = kdIntervalsOf rl := hr.trans (kd_positions shape kept)
  by_cases zero : ranges.val.length = 0
  · have no : (List.range kv.length).filter (kdSpanAt kv) = [] := by
      rw [← hr,List.length_eq_zero_iff.mp zero]; rfl
    have tag := kd_tag_nil no
    have all : ∀ k, kdSpanAt kv k = false := by
      rcases tag with ⟨_,_,all⟩ | ⟨_,_,_,_,bad,_⟩
      · exact all
      · omega
    have eq : ranges.length = 0 := zero
    simp [core.slice.Slice.is_empty,eq,kdTv,kdSpanOf, KdRowKey,all]
    exact ⟨hash,Or.inl tag⟩
  · by_cases one : ranges.val.length = 1
    case pos =>
      obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp one
      have single : (List.range kv.length).filter (kdSpanAt kv) = [p.val] := by
        rw [← hr,hp]; rfl
      have hpk : p.val < kv.length := by
        have mem : p.val ∈ (List.range kv.length).filter (kdSpanAt kv) := by rw [single]; simp
        exact List.mem_range.mp (List.mem_filter.mp mem).1
      have unique : ∀ k, kdSpanAt kv k = true → k = p.val := by
        intro k span
        have mem := List.mem_filter.mpr ⟨List.mem_range.mpr (kd_spanAt_lt span),span⟩
        rwa [single,List.mem_singleton] at mem
      have eq : ranges.length ≠ 0 := by change ranges.val.length ≠ 0; omega
      have one' : ranges.len = 1#usize := by apply UScalar.eq_of_val_eq; simp [one]
      simp only [core.slice.Slice.is_empty,eq,one',decide_false,
        Bool.false_eq_true,↓reduceIte,bind_ok]
      step as ⟨p0,hp0⟩
      have peq : p = p0 := by rw [hp0]; simp [hp]
      subst peq
      step as ⟨x,hx⟩
      have rep : ValueRep nodes heap x.val kv[p.val] := by
        obtain ⟨_,hv⟩ := kd_forall₂_getElem hk (j := p.val) (by simp; omega)
        simpa [hx] using hv
      obtain ⟨⟨kind,st⟩,get,w,s0,hw,hsc,hst,hkind⟩ := spec_imp_exists
        (kd_kind_and_start_spec heap x kv[p.val] nodes rep (kept.2 _ (List.getElem_mem hpk)))
      simp only [get,bind_ok,uncurry]
      dsimp only at hkind
      step as ⟨next,hnext⟩
      have tag := kd_tag_one single (List.getElem?_eq_getElem hpk) hst
      have kindBound := kd_scKind_lt s0
      rw [ite_eq_right (by omega : ¬ 1 < ranges.val.length)]
      refine ⟨?_,?_,hpk,unique⟩
      · simp only [kdTv,hnext,hkind]; exact ⟨hash,Or.inl tag⟩
      · simp [kdSpanOf,kdTv,hnext,hkind,Nat.not_le.mpr kindBound]


    have many : 1 < ranges.val.length := by omega
    obtain ⟨p,q,ps,hp⟩ : ∃ p q ps, ranges.val = p :: q :: ps := by
      cases h : ranges.val with
      | nil => simp [h] at many
      | cons p tail =>
        cases tail with
        | nil => simp [h] at many
        | cons q ps => exact ⟨p,q,ps,rfl⟩
    have mem : p.val ∈ kdPositions kv := by unfold kdPositions; rw [← hr,hp]; simp
    obtain ⟨inside,span⟩ := List.mem_filter.mp mem
    have hpk := List.mem_range.mp inside
    have eq : ranges.length ≠ 0 := zero
    have no : ranges.len ≠ 1#usize := by scalar_tac
    simp only [core.slice.Slice.is_empty,eq,no,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok]
    step as ⟨p0,hp0⟩
    have peq : p = p0 := by rw [hp0]; simp [hp]
    subst peq
    step as ⟨x,hx⟩
    have rep : ValueRep nodes heap x.val kv[p.val] := by
      obtain ⟨_,hv⟩ := kd_forall₂_getElem hk (j := p.val) (by simp; omega)
      simpa [hx] using hv
    obtain ⟨⟨kind,st⟩,get,w,s0,hw,hsc,hst,hkind⟩ := spec_imp_exists
      (kd_kind_and_start_spec heap x kv[p.val] nodes rep (kept.2 _ (List.getElem_mem hpk)))
    have loopZero : eval.keyed.group_tag_loop ranges shapes.deref 0#usize = ok 0#usize := by
      unfold eval.keyed.group_tag_loop
      rw [loop.eq_def]
      simp only [eval.keyed.group_tag_loop.body]
      rcases registry with ⟨empty,-⟩ | ⟨entry,single,positions,-⟩
      · have stop : ¬ 0#usize < shapes.deref.len := by simp [empty]
        simp [stop]
      · have ready : 0#usize < shapes.deref.len := by simp [single]
        have inside : (0#usize).val < shapes.deref.val.length := by simp [single]
        obtain ⟨v,index,hv⟩ := spec_imp_exists (Slice.index_usize_spec shapes.deref 0#usize inside)
        have ve : v = entry := by simp [hv,single]
        rw [ve] at index
        obtain ⟨b,call,iff⟩ := spec_imp_exists (Tt_same_ids entry.deref ranges)
        have yes := iff.mpr (by rw [deref_val]; exact rr_ids_inj (positions.trans declared.symm))
        simp only [ready,ite_true,index,bind_ok,call,yes]
    simp only [get,loopZero,bind_ok,uncurry]
    dsimp only at hkind
    have bound := kd_scKind_lt s0
    step as ⟨slot,hslot⟩
    step as ⟨tag,htag⟩
    simp only [many,ite_true,kdTv,hslot,htag,hkind]
    have decl : kdIntervalsOf rl = p.val :: q.val :: ps.map (·.val) := by rw [← declared,hp]; rfl
    simp only [kdSpanAt,List.getElem?_eq_getElem hpk] at span
    obtain ⟨l,r,hs⟩ : ∃ l r, kdShapeOf kv[p.val] = .span l r := by
      cases h : kdShapeOf kv[p.val] <;> simp [h,kdIsSpan] at span ⊢
    rw [hs] at hst
    simp only [kdStart,Option.some.injEq] at hst
    subst l
    refine ⟨⟨hash,Or.inr ⟨by simp,kd_positions shape kept,p.val,q.val,ps.map (·.val),
      kv[p.val],s0,r,decl,List.getElem?_eq_getElem hpk,hs,rfl⟩⟩,?_,by simp⟩
    simp [kdSpanOf,decl]

/-- The first loop of `keyed_index`: the groups of the kept rows. -/
theorem kd_index_rows_spec {M} {c : Merge.LookupHost M}
    {prior : List Execution.Event} {state : M} (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (shape : RowsKeyParts rl) (hroom : rows.val.length + 2 ≤ Usize.max)
    (kt : eval.table.KeyTable) (hkt0 : kt.entries.val = []) (hwkt : WfKeyTable kt)
    (hks : kt.slots.val.length = 16) (start : eval.table.KeyTable.new = ok kt)
    (live : Merge.Active c.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.build_keyed_index_loop c.buffer c.sort.limbs c.sort.slots c.groups c.links c.places
      heap rows vs state kt (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) kt (alloc.vec.Vec.new _) 0#usize ⦃ r =>
        c.toKeyHost.Post (max rows.val.length vs.val.length) prior (fun L => KdIdx nodes heap rows.val.length rl L.1 ∧
          eval.keyed.build_keyed_index Merge.LookupHost.direct.buffer
            Merge.LookupHost.direct.sort.limbs Merge.LookupHost.direct.sort.slots
            Merge.LookupHost.direct.groups Merge.LookupHost.direct.links Merge.LookupHost.direct.places
            heap rows vs () = ok (.Ok L,())) r ⦄ := by
  have capacity := max_le rows.property vs.property
  let replay := fun firsts groups links places shapes registry spans i =>
    eval.keyed.build_keyed_index_loop Merge.LookupHost.direct.buffer
      Merge.LookupHost.direct.sort.limbs Merge.LookupHost.direct.sort.slots
      Merge.LookupHost.direct.groups Merge.LookupHost.direct.links Merge.LookupHost.direct.places
      heap rows vs () firsts groups links places shapes registry spans i
  have hn := kd_rowsRep_length hrows
  unfold eval.keyed.build_keyed_index_loop
  apply loop.spec_decr_nat
    (measure := fun (s : M × eval.table.KeyTable × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      eval.table.KeyTable ×
      alloc.vec.Vec (Option Usize) × Usize) => rows.val.length - s.2.2.2.2.2.2.2.2.val)
    (inv := fun s => Merge.Active c.sort (max rows.val.length vs.val.length) prior s.1 ∧
      eval.keyed.build_keyed_index Merge.LookupHost.direct.buffer
        Merge.LookupHost.direct.sort.limbs Merge.LookupHost.direct.sort.slots
        Merge.LookupHost.direct.groups Merge.LookupHost.direct.links Merge.LookupHost.direct.places
        heap rows vs () =
        replay s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.2 ∧
      s.2.2.2.2.2.2.2.2.val ≤ rows.val.length ∧
      KdLoopInv nodes heap rl s.2.2.2.2.2.2.2.2.val s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
        s.2.2.2.2.2.2.1 s.2.2.2.2.2.2.2.1)
  · rintro ⟨current,fs, groups, next, places, shapes, pidx, spans, i⟩ ⟨active,run,hi, ks, H, hsp, HP, HM⟩
    simp only at hi H hsp HP HM ⊢
    unfold eval.keyed.build_keyed_index_loop.body
    simp only [replay,eval.keyed.build_keyed_index_loop] at run
    rw [loop.eq_def] at run
    by_cases finished : i ≥ Slice.len rows
    · simp only [finished, ↓reduceIte]
      have eq : i.val = rows.val.length := by scalar_tac
      rw [eq] at H HP HM
      have hkl : ks.length = groups.val.length := by
        have := H.chain.len_ks; simpa [kdGs] using this
      have hKn : ∀ m ∈ kdKeptUpto rl rows.val.length, m < rows.val.length :=
        fun m hm => (kd_keptUpto_mem.mp hm).1
      obtain ⟨xs,cost,paid⟩ := active
      obtain ⟨⟨r,t⟩,call,post⟩ := spec_imp_exists (kd_index_sort_loop_spec heap rows vs rl
        hrows groups spans ks hsp hkl
        (fun g hg m hm => by have := H.key g hg m hm; simpa [kdGs] using this)
        (kd_members_lt H.perm hKn)
        (fun g => (kd_group_le H.perm g).trans (kd_keptUpto_length rl _))
        (Merge.SortHost.begin_call (c := c.sort) paid))
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases r with
      | Err reason =>
        obtain ⟨ys,bill,fail⟩ := post
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Merge.KeyHost.Post]
        exact ⟨_,cost.append (.sort bill),by rwa [← List.append_assoc]⟩
      | Ok v3 =>
        obtain ⟨⟨ys,bill,there⟩,hl3,uniqueOrder,hp3,hs3⟩ := post
        have hl3' : (kdGs v3.val).length = (kdGs groups.val).length := by simp [kdGs, hl3]
        simp only [bind_ok,spec_ok]
        refine ⟨⟨_,cost.append (.sort bill),by rwa [← List.append_assoc]⟩,
          ⟨ks,kd_idxInv_perm H hl3' hp3,hs3,⟨pidx,HP⟩,HM⟩,?_⟩
        obtain ⟨other,sorted,size,order,-⟩ := Merge.SortHost.result
          (kd_index_sort_loop_spec heap rows vs rl hrows groups spans ks hsp hkl
            (fun g hg m hm => by have := H.key g hg m hm; simpa [kdGs] using this)
            (kd_members_lt H.perm hKn)
            (fun g => (kd_group_le H.perm g).trans (kd_keptUpto_length rl _))
            (Merge.SortHost.begin_call (c := Merge.SortHost.direct) (prior := []) (s := ()) trivial))
        have same := kd_groups_unique hkl hl3 size uniqueOrder order
        subst other
        simp only [eval.keyed.build_keyed_index_loop.body,finished,ite_true,Merge.LookupHost.direct,
          Merge.GroupHost.direct,Merge.KeyHost.direct,sorted,uncurry,bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch] at run
        exact run
    · simp only [finished, ↓reduceIte]
      have hlt : i < Slice.len rows := by scalar_tac
      have hlt' : i.val < rows.val.length := by scalar_tac
      have hKi : ∀ m ∈ kdKeptUpto rl i.val, m < rows.val.length := by
        intro m hm; have := (kd_keptUpto_mem.mp hm).1; omega
      have hKl := kd_keptUpto_length rl i.val
      have hGl : (kdGs groups.val).length = groups.val.length := by simp [kdGs]
      have hgle := kd_groups_le H.ne H.perm
      have hkl := H.chain.len_ks
      have hnl : next.val.length = groups.val.length := by
        have := H.chain.len_next; simp only [List.length_map] at this; rw [this, hGl]
      have hspl : spans.val.length = ks.length := by
        simpa using congrArg List.length hsp
      obtain ⟨r,rowCall,hr⟩ := spec_imp_exists (Slice.index_usize_spec rows i hlt')
      obtain ⟨key,keyCall,hkey⟩ := spec_imp_exists (kd_key_of_rep rows vs rl hrows i.val hlt')
      set kv := kdKeyOf rl i.val with hkv
      have hlk : kv.length = key.val.length := by simpa using hkey.length_eq.symm
      have width := kd_key_width hrows _ hlt'
      rw [List.length_map] at width
      have small : ((List.range kv.length).filter (kdSpanAt kv)).length ≤
          max rows.val.length vs.val.length := by
        exact (List.length_filter_le _ _).trans (by rw [List.length_range]; exact width.trans (le_max_right _ _))
      simp only [rowCall,hr,keyCall,bind_ok]
      obtain ⟨⟨shaped,t⟩,call,post⟩ := spec_imp_exists (kd_index_shapes_spec
        (host := c.toKeyHost) heap key kv hkey small
        (by omega) active)
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      cases shaped with
      | Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,Merge.KeyHost.Post]
        exact post
      | Ok pair =>
        obtain ⟨ok1,ranges⟩ := pair
        obtain ⟨ready,hok,hrs⟩ := post
        simp only [bind_ok]
        simp only at hok hrs
        obtain ⟨⟨allowed,other⟩,directShape,otherOk,otherFields⟩ := Merge.KeyHost.result
          (kd_index_shapes_spec (host := Merge.KeyHost.direct) heap key kv hkey
            small capacity
            (Merge.KeyHost.begin_call (c := Merge.KeyHost.direct) (prior := []) (s := ()) trivial))
        simp only at otherOk otherFields
        have eq : ok1 = allowed := by simp [Bool.eq_iff_iff,hok,otherOk]
        subst allowed
        simp only [eval.keyed.build_keyed_index_loop.body,finished,ite_false,rowCall,hr,
          keyCall,Merge.LookupHost.direct,Merge.GroupHost.direct,directShape,uncurry,
          bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at run
        obtain ⟨i2,inc,hi2⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        simp at hi2
        cases ok1 with
        | false =>
          have hnk : ¬ KdKept rl i.val := fun h => by
            have := hok.mpr h.2; cases this
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [inc,bind_ok,spec_ok]
          simp only [Bool.false_eq_true,ite_false,inc,bind_ok] at run
          refine ⟨⟨ready,run,by omega, ⟨ks, ?_, hsp, ?_, ?_⟩⟩,by omega⟩
          · rw [hi2, kd_keptUpto_neg hnk]; exact H
          · rw [hi2, kd_keptUpto_neg hnk]; exact kd_placesOk_succ HP
          · rw [hi2,kd_keptUpto_neg hnk]; exact HM
        | true =>
          have hkk : KdKept rl i.val := ⟨by omega, hok.mp rfl⟩
          have hrs' := hrs rfl
          have same : other = ranges :=
            alloc.vec.Vec.ext _ _ (rr_ids_inj ((otherFields rfl).trans hrs'.symm))
          subst other
          have decl : ranges.val.map (·.val) = kdIntervalsOf rl := hrs'.trans (kd_positions shape hkk)
          have count : ranges.val.length = (kdIntervalsOf rl).length := by simpa using congrArg List.length decl
          simp only [↓reduceIte]
          obtain ⟨⟨tag,span⟩,tagged,hrk,spEq,spanRule⟩ := spec_imp_exists
            (kd_group_tag_spec heap key ranges.deref rl i.val hkey hkk
              (by simpa using hrs') shape shapes HM)
          simp only [deref_val] at hrk spEq spanRule
          obtain ⟨⟨found,u⟩,search,result⟩ := spec_imp_exists (kd_group_of_spec
            (c := c.toGroupHost) heap ⟨fs,groups,next,places,shapes⟩ rows vs rl hrows
            tag i key hkey (kdSpanAt kv) ranges.deref (by simpa using hrs') ks
            H.chain H.ne (kd_members_lt H.perm hKi) (by simp only; omega) (by simp only; omega) capacity ready)
          simp only [tagged,search,uncurry,bind_ok]
          cases found with
          | Err reason =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from,Merge.KeyHost.Post]
            exact result
          | Ok gi =>
            obtain ⟨inserted,directGroup,hpl,hpi,ks',hC,hg,hcase⟩ := result
            obtain ⟨g, index⟩ := gi
            simp only at hpl hpi hC hg hcase ⊢
            have hgl : g.val < index.groups.val.length := by
              have h1 := (List.getElem?_eq_some_iff.mp hg).1
              have h2 := hC.len_ks
              simp only [kdGs, List.length_map] at h2
              omega
            have hgK : ((kdGs index.groups.val).getD g.val []).length ≤ i.val := by
              rcases hcase with ⟨he, -, -⟩ | ⟨he, -, -⟩
              · rw [he]; have := kd_group_le H.perm g.val; omega
              · rw [he]
                by_cases hgg : g.val < (kdGs groups.val).length
                · rw [List.getD_append _ _ _ _ hgg]; have := kd_group_le H.perm g.val; omega
                · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (kdGs groups.val).length ≤ g.val)]
            obtain ⟨⟨v6,back⟩,atGroup,hv6,hback⟩ := spec_imp_exists
              (alloc.vec.Vec.index_mut_usize_spec index.groups g hgl)
            rw [← alloc.vec.Vec.index_mut_slice_index] at atGroup
            simp only [atGroup,uncurry,bind_ok]
            have hv6l : v6.val.length < max rows.val.length vs.val.length := by
              have : ((kdGs index.groups.val).getD g.val []).length = v6.val.length := by
                simp [kdGs, hv6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
              omega
            obtain ⟨v7,push,hv7⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v6 i (by omega))
            obtain ⟨toState,⟨write,stored⟩ | ⟨reason,write,stop⟩⟩ := c.store inserted hv6l (by omega) push
            case inr =>
              simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from,Merge.KeyHost.Post]
              exact stop
            simp only [write,uncurry,bind_ok]
            simp only [Merge.GroupHost.direct,Merge.KeyHost.direct] at directGroup
            simp only [ite_true,tagged,directGroup,uncurry,bind_ok,
              atGroup,
              Merge.KeyHost.direct,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push] at run
            have hgs := kd_gs_push index.groups g hgl i v7 (by rw [hv7, hv6])
            have joined := kd_loopInv_join H hkk hrk hC hg hcase
            have joined' : KdIdxInv nodes heap rl (kdKeptUpto rl (i.val + 1))
                (kdGs (back v7).val) ks' (index.next.val.map (·.map (·.val))) index.firsts := by
              rw [hback,hgs]; exact joined
            have hroomp : pidx.entries.val.length + 2 ≤ Usize.max := by
              have := HP.room; omega
            have hwp : WfKeyTable pidx := HP.wf
            have hplen : index.places.val.length < max rows.val.length vs.val.length := by
              rw [hpl]; have := HP.len; simp at this; omega
            cases hcase
            case' inl prev =>
              obtain ⟨he,hks',hsame⟩ := prev
              have hne : g ≠ spans.len := by
                intro hc
                have h1 := (List.getElem?_eq_some_iff.mp hg).1
                have : g.val = spans.val.length := by rw [hc]; simp
                rw [hks'] at h1
                omega
              simp only [hne, ↓reduceIte]
              have hsp2 : spans.val.map (·.map (·.val)) = ks'.map (kdSpanOf rl) := by rw [hks']; exact hsp
              have linked := stored
              simp only [hne,ite_false] at run
            case' inr fresh =>
              obtain ⟨he,hks',hgn⟩ := fresh
              have heq : g = spans.len := by apply UScalar.eq_of_val_eq; simp; omega
              simp only [ite_eq_left heq]
              obtain ⟨spans2,push,hspans2⟩ := spec_imp_exists
                (alloc.vec.Vec.push_spec spans span (by omega))
              obtain ⟨toState,⟨write,linked⟩ | ⟨reason,write,stop⟩⟩ := c.link stored (by omega) (by omega) push
              case inr =>
                simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from,Merge.KeyHost.Post]
                exact stop
              simp only [write,uncurry,bind_ok]
              simp only [ite_eq_left heq,
                push,uncurry,bind_ok] at run
              have hsp2 : spans2.val.map (·.map (·.val)) = ks'.map (kdSpanOf rl) := by
                rw [hspans2,hks']; simp [hsp,spEq]
            all_goals
              by_cases many : ranges.len > 1#usize
              case pos =>
                have many' : 1 < ranges.val.length := by scalar_tac
                rw [ite_eq_left many'] at spanRule
                simp only [many,ite_true] at run ⊢
                have placesOk : KdPlacesOk rl (kdKeptUpto rl i2.val) (index.places.val.map kdPv) pidx i2.val := by
                  rw [hi2,hpl]
                  have succ := kd_placesOk_succ HP
                  exact ⟨succ.wf,succ.room,succ.len,succ.get,fun few => by omega,succ.lt,succ.slots⟩
                have nonempty : kdKeptUpto rl i2.val ≠ [] := by rw [hi2,kd_keptUpto_pos hkk]; simp
                rcases HM with ⟨empty,-⟩ | ⟨entry,single,positions,-⟩
                · have empty' : index.multiple.val = [] := by rw [hpi,empty]
                  have need : tag.2.1 > index.multiple.len := by simp [spanRule,empty']
                  simp only [need,ite_true] at run ⊢
                  obtain ⟨fresh,pushed,contents⟩ := spec_imp_exists
                    (alloc.vec.Vec.push_spec index.multiple ranges (by rw [empty']; scalar_tac))
                  obtain ⟨nextState,⟨write,registered⟩ | ⟨reason,write,stop⟩⟩ :=
                    c.group linked (by rw [empty']; simp; omega) capacity pushed
                  case inr =>
                    simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from,Merge.KeyHost.Post]
                    exact stop
                  simp only [write,uncurry,bind_ok,inc,spec_ok]
                  simp only [pushed,uncurry,inc,bind_ok] at run
                  exact ⟨⟨registered,run,by omega,ks',by rw [hi2]; exact joined',hsp2,placesOk,
                    Or.inr ⟨ranges,by rw [contents,empty']; rfl,decl,nonempty,by omega⟩⟩,by omega⟩
                · have full : ¬ tag.2.1 > index.multiple.len := by simp [spanRule,hpi,single]
                  simp only [full,ite_false,inc,bind_ok] at run
                  simp only [full,ite_false,inc,bind_ok,spec_ok]
                  exact ⟨⟨linked,run,by omega,ks',by rw [hi2]; exact joined',hsp2,placesOk,
                    Or.inr ⟨entry,by rw [hpi,single],positions,nonempty,by omega⟩⟩,by omega⟩
              have few : ¬ 1 < ranges.val.length := by scalar_tac
              have sameShapes : KdMultiple rl (kdKeptUpto rl i2.val) index.multiple.val := by
                rcases HM with ⟨empty,-⟩ | ⟨_,_,_,_,bad⟩
                · exact Or.inl ⟨by rw [hpi,empty],Or.inr (by omega)⟩
                · omega
              rw [ite_eq_right few] at spanRule
              simp only [many,ite_false] at run ⊢
              cases span with
              | none =>
                simp only [inc,bind_ok,spec_ok]
                simp only [inc,bind_ok] at run
                refine ⟨⟨linked,run,by omega,⟨ks',?_,hsp2,?_,sameShapes⟩⟩,by omega⟩
                · rw [hi2]; exact joined'
                · rw [hi2,kd_keptUpto_pos hkk,hpl]
                  exact kd_placesOk_plain HP spanRule
              | some p =>
                obtain ⟨hpk,hx⟩ := spanRule
                have hkey3 : (Slice.len key,p,0#usize).1.val = kv.length ∧
                    (Slice.len key,p,0#usize).2.1.val = p.val ∧
                    (Slice.len key,p,0#usize).2.2.val = 0 := by simp [hlk]
                obtain ⟨⟨added,pidx2⟩,insert,hins,hw2,hsa2⟩ := spec_imp_exists
                  (Lemma.Bytes.insert_slots_spec pidx (Slice.len key,p,0#usize)
                    0#usize hwp (fun _ => by omega))
                obtain ⟨toState,⟨write,marked⟩ | ⟨reason,write,stop⟩⟩ := c.mark linked (by have := HP.room; omega) insert
                case inr =>
                  simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from,Merge.KeyHost.Post]
                  exact stop
                simp only [write,uncurry,bind_ok]
                simp only at hins hw2 hsa2
                simp only [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,
                  insert,uncurry,bind_ok] at run
                cases added with
                | true =>
                  simp only [↓reduceIte]
                  obtain ⟨places2,push,hplaces2⟩ := spec_imp_exists
                    (alloc.vec.Vec.push_spec index.places (Slice.len key,p) (by omega))
                  obtain ⟨toState,⟨write,placed⟩ | ⟨reason,write,stop⟩⟩ := c.place marked hplen (by omega) push
                  case inr =>
                    simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from,Merge.KeyHost.Post]
                    exact stop
                  simp only [write,uncurry,bind_ok]
                  simp only [inc,bind_ok,spec_ok]
                  simp only [ite_true,
                    push,uncurry,inc,bind_ok] at run
                  refine ⟨⟨placed,run,by omega,⟨ks',?_,hsp2,?_,sameShapes⟩⟩,by omega⟩
                  · rw [hi2]; exact joined'
                  · rw [hi2,kd_keptUpto_pos hkk]
                    refine kd_placesOk_span (hpl ▸ HP) hx hpk hkey3 hins hsa2 hw2 ?_
                    simp [hplaces2,kdPv]; exact hlk.symm
                | false =>
                  simp only [Bool.false_eq_true,↓reduceIte]
                  simp only [inc,bind_ok,spec_ok]
                  simp only [Bool.false_eq_true,ite_false,inc,bind_ok] at run
                  refine ⟨⟨marked,run,by omega,⟨ks',?_,hsp2,?_,sameShapes⟩⟩,by omega⟩
                  · rw [hi2]; exact joined'
                  · rw [hi2,kd_keptUpto_pos hkk]
                    refine kd_placesOk_span (hpl ▸ HP) hx hpk hkey3 hins hsa2 hw2 ?_
                    simp [hpl]
  · refine ⟨live,?_,by simp, [], ?_, by simp [alloc.vec.Vec.new], ?_, Or.inl ⟨rfl,Or.inl rfl⟩⟩
    · simp only [replay,eval.keyed.build_keyed_index,Merge.LookupHost.direct,Merge.GroupHost.direct,Merge.KeyHost.direct,
        plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,start,
        uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    · simpa [kdKeptUpto, kdGs, alloc.vec.Vec.new] using
        kd_idxInv_init nodes heap rl kt hkt0 hwkt (by omega)
    · refine ⟨hwkt, by simp [hkt0], by simp [alloc.vec.Vec.new], fun a b c h => ?_, by simp [kdKeptUpto],
        by simp [alloc.vec.Vec.new], by rw [hks, hkt0]; simp⟩
      simp [keyGet, hkt0] at h


theorem kd_keyed_index_checked {M} {c : Merge.LookupHost M}
    {prior : List Execution.Event} {state : M} (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (shape : RowsKeyParts rl) (hroom : rows.val.length + 2 ≤ Usize.max)
    (live : Merge.Active c.sort (max rows.val.length vs.val.length) prior state) :
    eval.keyed.try_keyed_index c.buffer c.sort.limbs c.sort.slots c.groups c.links c.places
      heap rows vs state ⦃ r => c.toKeyHost.Post (max rows.val.length vs.val.length) prior
      (fun L => KdIdx nodes heap rows.val.length rl L ∧ eval.keyed.keyed_index heap rows vs = ok L) r ⦄ := by
  obtain ⟨kt,get,hkt0,hwkt,hks⟩ := spec_imp_exists Lemma.Bytes.table_new_slots_spec
  unfold eval.keyed.try_keyed_index eval.keyed.build_keyed_index
  obtain ⟨toState,⟨write,ready⟩ | ⟨reason,write,stop⟩⟩ := c.start live get
  case inr =>
    simp [write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,Merge.KeyHost.Post]
    exact stop
  simp only [write,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨toState,⟨write,started⟩ | ⟨reason,write,stop⟩⟩ := c.start ready get
  case inr =>
    simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,Merge.KeyHost.Post]
    exact stop
  simp only [write,uncurry,bind_ok]
  obtain ⟨⟨res,s⟩,call,post⟩ := spec_imp_exists (kd_index_rows_spec
    (c := c) heap rows vs rl hrows shape hroom kt hkt0 hwkt hks get started)
  simp only [call,uncurry,bind_ok]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,Merge.KeyHost.Post] using post
  | Ok pair =>
    obtain ⟨L,registry⟩ := pair
    obtain ⟨active,valid,built⟩ := post
    simp only [bind_ok,spec_ok]
    refine ⟨active,valid,?_⟩
    simp only [Merge.LookupHost.direct,Merge.GroupHost.direct,Merge.KeyHost.direct,
      Merge.SortHost.direct] at built
    simp only [eval.keyed.keyed_index,eval.keyed.try_keyed_index,built,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]

/-- `keyed_index` of the rows of a table with a common key type. -/
theorem kd_keyed_index_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (shape : RowsKeyParts rl) (hroom : rows.val.length + 2 ≤ Usize.max) :
    eval.keyed.keyed_index heap rows vs ⦃ L => KdIdx nodes heap rows.val.length rl L ⦄ := by
  unfold eval.keyed.keyed_index
  obtain ⟨idx,built,valid⟩ := Merge.KeyHost.result (kd_keyed_index_checked
    (c := Merge.LookupHost.direct) heap rows vs rl hrows shape hroom
    (Merge.KeyHost.begin_call (prior := []) (s := ()) (c := Merge.KeyHost.direct) trivial))
  simp only [Merge.LookupHost.direct,Merge.GroupHost.direct,Merge.KeyHost.direct,
    Merge.SortHost.direct] at built
  simp only [built,bind_ok,uncurry,plan.types.copied,spec_ok]
  exact valid.1

/-- The index of `keyed_index` of `n` rows is sized by the rows: its groups partition the kept
rows below `n` (`KdIdxInv.perm`), each group non-empty, the chains have a link per group, the
first groups of the keys at most one entry per group (`KdChainOk.room`), and the places of the
ranges at most one per row (`KdPlacesOk`). -/
theorem KdIdx.sized {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {n : Nat} {rl : List (Instance × List Value)} {L : eval.keyed.KeyedIndex}
    (h : KdIdx nodes heap n rl L) {rows : List eval.heap.Row} {values : List Nat}
    (shape : RowsKeyParts rl) (hr : RowsRep nodes heap values rows rl) : KeyedIndexSized L n values.length := by
  obtain ⟨ks, H, -, ⟨_,HP⟩,HM⟩ := h
  have hK := kd_keptUpto_length rl n
  have hGl : (kdGs L.groups.val).length = L.groups.val.length := by simp [kdGs]
  have hgle := kd_groups_le H.ne H.perm
  have hnl : L.next.val.length = L.groups.val.length := by
    have := H.chain.len_next
    simp only [List.length_map] at this
    rw [this, hGl]
  have hfr := H.chain.room
  have hpl : L.places.val.length ≤ n := by
    have := HP.len
    simpa using this
  have multiple : L.multiple.val.length ≤ min 1 n ∧
      (L.multiple.val.map (fun positions => positions.val.length)).sum ≤ values.length := by
    rcases HM with ⟨empty,-⟩ | ⟨entry,single,positions,ne,_⟩
    · simp [empty]
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨lt,kept⟩ := kd_keptUpto_mem.mp hm
    have width := kd_key_width hr m (by rw [kd_rowsRep_length hr]; exact kept.1)
    have length := congrArg List.length (positions.trans (kd_positions shape kept).symm)
    rw [List.length_map] at length
    have bound := (List.length_filter_le (kdSpanAt (kdKeyOf rl m)) (List.range (kdKeyOf rl m).length))
    simp only [List.length_range] at bound
    simp [single,length,kdPositions]; omega
  refine ⟨by omega, fun g hg => ?_, by omega, hpl, by omega, H.chain.slots,multiple⟩
  have hm : g.val.map (·.val) ∈ kdGs L.groups.val := List.mem_map_of_mem hg
  have hsub := (List.sublist_flatten_of_mem hm).length_le
  rw [H.perm.length_eq, List.length_map] at hsub
  omega

end Lemma.Proofs
