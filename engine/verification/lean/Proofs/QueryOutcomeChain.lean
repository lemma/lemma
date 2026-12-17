module

public import Proofs.QueryOutcomeNest

/-! **Depth by chains**.

How deep a value nests (`Thunk.DepthLE`, `Value.DepthLE`, `Instance.DepthLE`, `Frame.DepthLE`) is the
length of one chain of nested pending thunks in it: a pending thunk, then a pending thunk in its frame
(in the arguments of its instance, or in a binder at a position other than `0`, through ready values,
instances and tables), and so on (`ChainT`, `ChainV`, `ChainI`, `ChainF`, with the places of the
pending thunks, the outermost first). A value nests at most `n` deep exactly when every chain in it
has at most `n` places (`depthT_iff_chains` and the others): the width of a value (how many thunks it
holds side by side) does not count, only the length of one chain.

The places of a chain are distinct: the frame of each is smaller than the frame of the one before
(`chainT_pairwise`, `chainT_nodup`). Each place of a chain is a pending thunk at the top of the frame
of the place before it (`chainF_cons`, `TopF`).

`ChainCounts` is `Makes` (`Proofs/QueryOutcomeDepth.lean`) with every part stated by its chains, and
`ChainRoom` is `NestRoom` with `ChainCounts`: they are exactly as strong (`makes_iff_chainCounts`,
`nestRoom_iff_chainRoom`). So `NestRoom` is: at a reached place, every chain in what a step over
outcomes of the world takes from its frame or makes has at most `World.depthLimit` places. -/

@[expose] public section

namespace Lemma.Ir

open Classical QueryDepth OutcomeDepth

namespace OutcomeChain

/-! ## Chains -/

mutual

/-- **A chain of nested pending thunks in a thunk**, with their places, the outermost first: a
chain in its value, or its own place followed by a chain in its frame. -/
inductive ChainT : Thunk → List Place → Prop where
  | ready {v : Value} {cs : List Place} (h : ChainV v cs) : ChainT (.ready v) cs
  | pending {e : Expr} {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
      ChainT (.pending e Φ) (⟨Φ, e⟩ :: cs)

/-- **A chain in a value**: in a bound of a range, an element of a list, an instance, or a row or a
key value of a table. -/
inductive ChainV : Value → List Place → Prop where
  | lo {a b : Value} {cs : List Place} (h : ChainV a cs) : ChainV (.range a b) cs
  | hi {a b : Value} {cs : List Place} (h : ChainV b cs) : ChainV (.range a b) cs
  | list {ts : List Thunk} {t : Thunk} {cs : List Place} (ht : t ∈ ts) (h : ChainT t cs) :
      ChainV (.list ts) cs
  | inst {i : Instance} {cs : List Place} (h : ChainI i cs) : ChainV (.inst i) cs
  | row {rows : List (Instance × List Value)} {r : Instance × List Value} {cs : List Place}
      (hr : r ∈ rows) (h : ChainI r.1 cs) : ChainV (.keyed rows) cs
  | key {rows : List (Instance × List Value)} {r : Instance × List Value} {x : Value}
      {cs : List Place} (hr : r ∈ rows) (hx : x ∈ r.2) (h : ChainV x cs) : ChainV (.keyed rows) cs

/-- **A chain in an instance**: in one of its arguments. -/
inductive ChainI : Instance → List Place → Prop where
  | arg {d : Nat} {p : Key} {args : List (Nat × Thunk)} {a : Nat × Thunk} {cs : List Place}
      (ha : a ∈ args) (h : ChainT a.2 cs) : ChainI (.mk d p args) cs

/-- **A chain in a frame**: none, or a chain in its instance, or in the thunk of a binder at a
position other than `0` (`Frame.DepthLE` does not count a binder at the position `0`). -/
inductive ChainF : Frame → List Place → Prop where
  | nil {Φ : Frame} : ChainF Φ []
  | inst {Φ : Frame} {cs : List Place} (h : ChainI Φ.instance cs) : ChainF Φ cs
  | bind {Φ : Frame} {b : (Thunk × Nat) × Expr} {cs : List Place} (hb : b ∈ Φ.bound)
      (hj : b.1.2 ≠ 0) (h : ChainT b.1.1 cs) : ChainF Φ cs

end

/-- Every chain in a thunk has at most `n` places. -/
def ChainsT (n : Nat) (t : Thunk) : Prop := ∀ cs, ChainT t cs → cs.length ≤ n

/-- Every chain in a value has at most `n` places. -/
def ChainsV (n : Nat) (v : Value) : Prop := ∀ cs, ChainV v cs → cs.length ≤ n

/-- Every chain in an instance has at most `n` places. -/
def ChainsI (n : Nat) (i : Instance) : Prop := ∀ cs, ChainI i cs → cs.length ≤ n

/-- Every chain in a frame has at most `n` places. -/
def ChainsF (n : Nat) (Φ : Frame) : Prop := ∀ cs, ChainF Φ cs → cs.length ≤ n

/-! ## A value nests as deep as its longest chain -/

theorem sizeOf_range_lo (a b : Value) : sizeOf a < sizeOf (Value.range a b) := by
  simp only [Value.range.sizeOf_spec]; omega

theorem sizeOf_range_hi (a b : Value) : sizeOf b < sizeOf (Value.range a b) := by
  simp only [Value.range.sizeOf_spec]; omega

theorem sizeOf_list_mem {ts : List Thunk} {t : Thunk} (ht : t ∈ ts) :
    sizeOf t < sizeOf (Value.list ts) := by
  have := List.sizeOf_lt_of_mem ht
  simp only [Value.list.sizeOf_spec]; omega

theorem sizeOf_inst_val (i : Instance) : sizeOf i < sizeOf (Value.inst i) := by
  simp only [Value.inst.sizeOf_spec]; omega

theorem sizeOf_row_mem {rows : List (Instance × List Value)} {r : Instance × List Value}
    (hr : r ∈ rows) : sizeOf r.1 < sizeOf (Value.keyed rows) := by
  have := List.sizeOf_lt_of_mem hr
  obtain ⟨j, ks⟩ := r
  simp only [Prod.mk.sizeOf_spec] at this
  simp only [Value.keyed.sizeOf_spec]; omega

theorem sizeOf_key_mem {rows : List (Instance × List Value)} {r : Instance × List Value}
    {x : Value} (hr : r ∈ rows) (hx : x ∈ r.2) : sizeOf x < sizeOf (Value.keyed rows) := by
  have h1 := List.sizeOf_lt_of_mem hr
  have h2 := List.sizeOf_lt_of_mem hx
  obtain ⟨j, ks⟩ := r
  simp only [Prod.mk.sizeOf_spec] at h1 h2
  simp only [Value.keyed.sizeOf_spec]; omega

theorem sizeOf_ready (v : Value) : sizeOf v < sizeOf (Thunk.ready v) := by
  simp only [Thunk.ready.sizeOf_spec]; omega

theorem sizeOf_pending_frame (e : Expr) (Φ : Frame) : sizeOf Φ < sizeOf (Thunk.pending e Φ) := by
  simp only [Thunk.pending.sizeOf_spec]; omega

mutual

/-- A thunk whose chains have at most `n` places nests at most `n` deep. -/
theorem depthT_of_chains (t : Thunk) (n : Nat) (h : ChainsT n t) : Thunk.DepthLE n t :=
  match t with
  | .ready v => .ready (depthV_of_chains v n fun cs hc => h cs (.ready hc))
  | .pending e Φ => by
    have h1 := h _ (.pending (e := e) ChainF.nil)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h1; omega⟩
    exact .pending (depthF_of_chains Φ m fun cs hc => by
      have := h _ (.pending (e := e) hc)
      simp at this
      omega)
termination_by sizeOf t
decreasing_by
  · exact sizeOf_ready v
  · exact sizeOf_pending_frame e Φ

theorem depthV_of_chains (v : Value) (n : Nat) (h : ChainsV n v) : Value.DepthLE n v :=
  match v with
  | .bool _ => .bool
  | .num _ => .num
  | .amt _ _ => .amt
  | .radical _ _ => .radical
  | .text _ => .text
  | .range a b => .range (depthV_of_chains a n fun cs hc => h cs (.lo hc))
      (depthV_of_chains b n fun cs hc => h cs (.hi hc))
  | .list ts => .list fun t ht => depthT_of_chains t n fun cs hc => h cs (.list ht hc)
  | .inst i => .inst (depthI_of_chains i n fun cs hc => h cs (.inst hc))
  | .keyed rows => .keyed (fun r hr => depthI_of_chains r.1 n fun cs hc => h cs (.row hr hc))
      (fun r hr x hx => depthV_of_chains x n fun cs hc => h cs (.key hr hx hc))
termination_by sizeOf v
decreasing_by
  · exact sizeOf_range_lo a b
  · exact sizeOf_range_hi a b
  · exact sizeOf_list_mem ht
  · exact sizeOf_inst_val i
  · exact sizeOf_row_mem hr
  · exact sizeOf_key_mem hr hx

theorem depthI_of_chains (i : Instance) (n : Nat) (h : ChainsI n i) : Instance.DepthLE n i :=
  match i with
  | .mk d p args => .mk fun a ha => depthT_of_chains a.2 n fun cs hc => h cs (.arg ha hc)
termination_by sizeOf i
decreasing_by exact sizeOf_arg_lt ha

theorem depthF_of_chains (Φ : Frame) (n : Nat) (h : ChainsF n Φ) : Frame.DepthLE n Φ :=
  match Φ with
  | .mk i bs ow => .mk (depthI_of_chains i n fun cs hc => h cs (.inst hc))
      (fun b hb hj => depthT_of_chains b.1.1 n fun cs hc => h cs (.bind hb hj hc))
termination_by sizeOf Φ
decreasing_by
  · exact sizeOf_inst_lt (.mk i bs ow)
  · exact sizeOf_bound_lt (Φ := .mk i bs ow) hb

end

mutual

/-- A chain in a thunk that nests at most `n` deep has at most `n` places. -/
theorem chainT_le {t : Thunk} {cs : List Place} (h : ChainT t cs) :
    ∀ {n : Nat}, Thunk.DepthLE n t → cs.length ≤ n :=
  match h with
  | .ready h => fun hd => by
    cases hd with
    | ready hd => exact chainV_le h hd
  | .pending h => fun hd => by
    cases hd with
    | pending hd =>
      have := chainF_le h hd
      simp only [List.length_cons]
      omega
termination_by structural h

theorem chainV_le {v : Value} {cs : List Place} (h : ChainV v cs) :
    ∀ {n : Nat}, Value.DepthLE n v → cs.length ≤ n :=
  match h with
  | .lo h => fun hd => by
    cases hd with
    | range ha _ => exact chainV_le h ha
  | .hi h => fun hd => by
    cases hd with
    | range _ hb => exact chainV_le h hb
  | .list ht h => fun hd => by
    cases hd with
    | list hd => exact chainT_le h (hd _ ht)
  | .inst h => fun hd => by
    cases hd with
    | inst hd => exact chainI_le h hd
  | .row hr h => fun hd => by
    cases hd with
    | keyed hi _ => exact chainI_le h (hi _ hr)
  | .key hr hx h => fun hd => by
    cases hd with
    | keyed _ hv => exact chainV_le h (hv _ hr _ hx)
termination_by structural h

theorem chainI_le {i : Instance} {cs : List Place} (h : ChainI i cs) :
    ∀ {n : Nat}, Instance.DepthLE n i → cs.length ≤ n :=
  match h with
  | .arg ha h => fun hd => by
    cases hd with
    | mk hd => exact chainT_le h (hd _ ha)
termination_by structural h

theorem chainF_le {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    ∀ {n : Nat}, Frame.DepthLE n Φ → cs.length ≤ n :=
  match h with
  | .nil => fun _ => Nat.zero_le _
  | .inst h => fun hd => chainI_le h (frame_inv hd).1
  | .bind hb hj h => fun hd => chainT_le h ((frame_inv hd).2 _ hb hj)
termination_by structural h

end

/-- **A thunk nests at most `n` deep exactly when every chain in it has at most `n` places.** -/
theorem depthT_iff_chains {n : Nat} {t : Thunk} : Thunk.DepthLE n t ↔ ChainsT n t :=
  ⟨fun hd _ hc => chainT_le hc hd, depthT_of_chains t n⟩

/-- **A value nests at most `n` deep exactly when every chain in it has at most `n` places.** -/
theorem depthV_iff_chains {n : Nat} {v : Value} : Value.DepthLE n v ↔ ChainsV n v :=
  ⟨fun hd _ hc => chainV_le hc hd, depthV_of_chains v n⟩

/-- **An instance nests at most `n` deep exactly when every chain in it has at most `n`
places.** -/
theorem depthI_iff_chains {n : Nat} {i : Instance} : Instance.DepthLE n i ↔ ChainsI n i :=
  ⟨fun hd _ hc => chainI_le hc hd, depthI_of_chains i n⟩

/-- **A frame nests at most `n` deep exactly when every chain in it has at most `n` places.** -/
theorem depthF_iff_chains {n : Nat} {Φ : Frame} : Frame.DepthLE n Φ ↔ ChainsF n Φ :=
  ⟨fun hd _ hc => chainF_le hc hd, depthF_of_chains Φ n⟩

/-! ## The places of a chain -/

mutual

/-- The frames of the places of a chain in a thunk are smaller than the thunk, and each is smaller
than the frame of the place before it. -/
theorem chainT_desc {t : Thunk} {cs : List Place} (h : ChainT t cs) :
    (∀ π ∈ cs, sizeOf π.frame < sizeOf t) ∧ cs.Pairwise (fun a b => sizeOf b.frame < sizeOf a.frame) :=
  match h with
  | .ready h => by
    obtain ⟨h1, h2⟩ := chainV_desc h
    exact ⟨fun π hπ => by have := h1 π hπ; simp only [Thunk.ready.sizeOf_spec]; omega, h2⟩
  | @ChainT.pending e Φ cs h => by
    obtain ⟨h1, h2⟩ := chainF_desc h
    refine ⟨fun π hπ => ?_, List.pairwise_cons.mpr ⟨fun b hb => h1 b hb, h2⟩⟩
    have := sizeOf_pending_frame e Φ
    rcases List.mem_cons.mp hπ with rfl | hπ
    · exact this
    · have := h1 π hπ
      omega
termination_by structural h

theorem chainV_desc {v : Value} {cs : List Place} (h : ChainV v cs) :
    (∀ π ∈ cs, sizeOf π.frame < sizeOf v) ∧ cs.Pairwise (fun a b => sizeOf b.frame < sizeOf a.frame) :=
  match h with
  | @ChainV.lo a b _ h => by
    obtain ⟨h1, h2⟩ := chainV_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_range_lo a b), h2⟩
  | @ChainV.hi a b _ h => by
    obtain ⟨h1, h2⟩ := chainV_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_range_hi a b), h2⟩
  | .list ht h => by
    obtain ⟨h1, h2⟩ := chainT_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_list_mem ht), h2⟩
  | @ChainV.inst i _ h => by
    obtain ⟨h1, h2⟩ := chainI_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_inst_val i), h2⟩
  | .row hr h => by
    obtain ⟨h1, h2⟩ := chainI_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_row_mem hr), h2⟩
  | .key hr hx h => by
    obtain ⟨h1, h2⟩ := chainV_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_key_mem hr hx), h2⟩
termination_by structural h

theorem chainI_desc {i : Instance} {cs : List Place} (h : ChainI i cs) :
    (∀ π ∈ cs, sizeOf π.frame < sizeOf i) ∧ cs.Pairwise (fun a b => sizeOf b.frame < sizeOf a.frame) :=
  match h with
  | .arg ha h => by
    obtain ⟨h1, h2⟩ := chainT_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_arg_lt ha), h2⟩
termination_by structural h

theorem chainF_desc {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) :
    (∀ π ∈ cs, sizeOf π.frame < sizeOf Φ) ∧ cs.Pairwise (fun a b => sizeOf b.frame < sizeOf a.frame) :=
  match h with
  | .nil => ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | @ChainF.inst Φ _ h => by
    obtain ⟨h1, h2⟩ := chainI_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_inst_lt Φ), h2⟩
  | .bind hb _ h => by
    obtain ⟨h1, h2⟩ := chainT_desc h
    exact ⟨fun π hπ => (h1 π hπ).trans (sizeOf_bound_lt hb), h2⟩
termination_by structural h

end

theorem nodup_of_desc {cs : List Place}
    (h : cs.Pairwise (fun a b => sizeOf b.frame < sizeOf a.frame)) : cs.Nodup :=
  h.imp fun hab he => by subst he; omega

/-- **The places of a chain are distinct.** -/
theorem chainT_nodup {t : Thunk} {cs : List Place} (h : ChainT t cs) : cs.Nodup :=
  nodup_of_desc (chainT_desc h).2

theorem chainV_nodup {v : Value} {cs : List Place} (h : ChainV v cs) : cs.Nodup :=
  nodup_of_desc (chainV_desc h).2

theorem chainF_nodup {Φ : Frame} {cs : List Place} (h : ChainF Φ cs) : cs.Nodup :=
  nodup_of_desc (chainF_desc h).2

/-- A place at the top of a frame: a chain of one place in it. -/
def TopF (ρ : Place) (Φ : Frame) : Prop := ChainF Φ [ρ]

mutual

/-- A chain in a thunk is its first place, at the top of the thunk, then a chain in the frame of
that place. -/
theorem chainT_cons' {t : Thunk} {cs' : List Place} (h : ChainT t cs') :
    ∀ {ρ : Place} {cs : List Place}, cs' = ρ :: cs → ChainT t [ρ] ∧ ChainF ρ.frame cs :=
  match h with
  | .ready h => fun he => let ⟨h1, h2⟩ := chainV_cons' h he; ⟨.ready h1, h2⟩
  | .pending h => fun he => by
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨.pending .nil, h⟩
termination_by structural h

theorem chainV_cons' {v : Value} {cs' : List Place} (h : ChainV v cs') :
    ∀ {ρ : Place} {cs : List Place}, cs' = ρ :: cs → ChainV v [ρ] ∧ ChainF ρ.frame cs :=
  match h with
  | .lo h => fun he => let ⟨h1, h2⟩ := chainV_cons' h he; ⟨.lo h1, h2⟩
  | .hi h => fun he => let ⟨h1, h2⟩ := chainV_cons' h he; ⟨.hi h1, h2⟩
  | .list ht h => fun he => let ⟨h1, h2⟩ := chainT_cons' h he; ⟨.list ht h1, h2⟩
  | .inst h => fun he => let ⟨h1, h2⟩ := chainI_cons' h he; ⟨.inst h1, h2⟩
  | .row hr h => fun he => let ⟨h1, h2⟩ := chainI_cons' h he; ⟨.row hr h1, h2⟩
  | .key hr hx h => fun he => let ⟨h1, h2⟩ := chainV_cons' h he; ⟨.key hr hx h1, h2⟩
termination_by structural h

theorem chainI_cons' {i : Instance} {cs' : List Place} (h : ChainI i cs') :
    ∀ {ρ : Place} {cs : List Place}, cs' = ρ :: cs → ChainI i [ρ] ∧ ChainF ρ.frame cs :=
  match h with
  | .arg ha h => fun he => let ⟨h1, h2⟩ := chainT_cons' h he; ⟨.arg ha h1, h2⟩
termination_by structural h

end

theorem chainF_cons' {Φ : Frame} {cs' : List Place} (h : ChainF Φ cs') :
    ∀ {ρ : Place} {cs : List Place}, cs' = ρ :: cs → ChainF Φ [ρ] ∧ ChainF ρ.frame cs :=
  match h with
  | .nil => fun he => by simp at he
  | .inst h => fun he => let ⟨h1, h2⟩ := chainI_cons' h he; ⟨.inst h1, h2⟩
  | .bind hb hj h => fun he => let ⟨h1, h2⟩ := chainT_cons' h he; ⟨.bind hb hj h1, h2⟩

/-- A chain in a frame is a place at the top of the frame (`TopF`), then a chain in its frame. -/
theorem chainF_cons {Φ : Frame} {ρ : Place} {cs : List Place} (h : ChainF Φ (ρ :: cs)) :
    TopF ρ Φ ∧ ChainF ρ.frame cs :=
  chainF_cons' h rfl

/-- A chain in a thunk is its first place, at the top of the thunk, then a chain in its frame. -/
theorem chainT_cons {t : Thunk} {ρ : Place} {cs : List Place} (h : ChainT t (ρ :: cs)) :
    ChainT t [ρ] ∧ ChainF ρ.frame cs :=
  chainT_cons' h rfl

/-! ## `NestRoom` by chains -/

/-- **`Makes` stated by chains**: every chain in what the rule of `π` takes from its frame, or makes,
has at most `n` places. -/
def ChainCounts (n : Nat) (M : Memo) (π : Place) : Prop :=
  match π.expr with
  | .self => ChainsI n π.frame.instance
  | .binder k => ∀ v, π.frame.binders[k]? = some (.ready v) → ChainsV n v
  | .given l _ => ∀ v, π.frame.instance.argument l = some (.ready v) → ChainsV n v
  | .apply _ _ args => ∀ a ∈ args, ChainsT n (.pending a.2 π.frame)
  | .list es _ => ∀ e ∈ es, ChainsT n (.pending e π.frame)
  | .map l b => ∀ (v : Value) (ts : List Thunk), M ⟨π.frame, l⟩ = some (.val v) →
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        ChainsT n (.pending b (π.frame.extend (.map l b) t (j + 1)))
  | _ => True

/-- **`Makes` is exactly `ChainCounts`.** -/
theorem makes_iff_chainCounts {n : Nat} {M : Memo} {π : Place} :
    Makes n M π ↔ ChainCounts n M π := by
  obtain ⟨Φ, e⟩ := π
  cases e with
  | self => exact depthI_iff_chains
  | binder k => exact forall_congr' fun v => imp_congr_right fun _ => depthV_iff_chains
  | given l fb => exact forall_congr' fun v => imp_congr_right fun _ => depthV_iff_chains
  | apply f k args => exact forall_congr' fun a => imp_congr_right fun _ => depthT_iff_chains
  | list es ty => exact forall_congr' fun x => imp_congr_right fun _ => depthT_iff_chains
  | map l b =>
    exact forall_congr' fun v => forall_congr' fun ts => imp_congr_right fun _ =>
      imp_congr_right fun _ => forall_congr' fun j => forall_congr' fun t =>
        imp_congr_right fun _ => depthT_iff_chains
  | _ => exact Iff.rfl

end OutcomeChain

namespace OutcomeReach

open OutcomeChain Demand QueryDepthW.Family

variable {w : World} {A : Annotations}

/-- **`NestRoom` by chains**: at a reached place that is no unknown element and no list operator
whose list may change, for a step of its rule over outcomes of the world, every chain in what the
rule takes from its frame or makes has at most `World.depthLimit` places. -/
def ChainRoom (w : World) (A : Annotations) : Prop :=
  ∀ (π : Place) (M : Memo) (rs : List Place) (o : Outcome), Reached w A π → ¬ π.IsElement →
    (∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) →
    Step w.ctx M π rs o → Valid w M rs → ChainCounts w.depthLimit M π

/-- **`NestRoom` is exactly `ChainRoom`.** -/
theorem nestRoom_iff_chainRoom : NestRoom w A ↔ ChainRoom w A :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ =>
      imp_congr_right fun _ => imp_congr_right fun _ => makes_iff_chainCounts

theorem worldDepth_of_chainRoom (h : ChainRoom w A) : WorldDepth w A :=
  worldDepth_of_nestRoom (nestRoom_iff_chainRoom.mpr h)

end OutcomeReach

end Lemma.Ir
