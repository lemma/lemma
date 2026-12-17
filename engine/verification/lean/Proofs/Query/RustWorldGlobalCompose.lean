module
public import Proofs.QueryRenameOwn
public import Proofs.QueryRenameOpen

/-! Toward the completeness of `World::global_reads_of`: two renamings in turn
act as one on the places whose keys they agree on (`rP_comp_on`), and so the swap of a root `J`
for the first root `F'` of its class, followed by the swap of `F'` for `C ++ rel`, acts on the
places below `J = F ++ rel` as the swap of `F` for `C` (`swap_compose_below`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

section

variable {f g h : Key → Key} {K : Key → Prop}

mutual

theorem rV_comp_on (hk : ∀ k, K k → g (f k) = h k) : ∀ v, oV K v → rV g (rV f v) = rV h v
  | .bool _, _ => rfl
  | .num _, _ => rfl
  | .radical _ _, _ => rfl
  | .amt _ _, _ => rfl
  | .text _, _ => rfl
  | .range a b, ho => by simp only [rV, rV_comp_on hk a ho.1, rV_comp_on hk b ho.2]
  | .list ts, ho => by simp only [rV, rTs_comp_on hk ts ho]
  | .inst i, ho => by simp only [rV, rI_comp_on hk i ho]
  | .keyed rows, ho => by simp only [rV, rRows_comp_on hk rows ho.1]

theorem rT_comp_on (hk : ∀ k, K k → g (f k) = h k) : ∀ t, oT K t → rT g (rT f t) = rT h t
  | .ready v, ho => by simp only [rT, rV_comp_on hk v ho]
  | .pending e Φ, ho => by simp only [rT, rF_comp_on hk Φ ho]

theorem rI_comp_on (hk : ∀ k, K k → g (f k) = h k) : ∀ i, oI K i → rI g (rI f i) = rI h i
  | .mk d p args, ho => by simp only [rI, hk p ho.1, rArgs_comp_on hk args ho.2]

theorem rF_comp_on (hk : ∀ k, K k → g (f k) = h k) : ∀ Φ, oF K Φ → rF g (rF f Φ) = rF h Φ
  | .mk i bs ow, ho => by simp only [rF, rI_comp_on hk i ho.1, rBs_comp_on hk bs ho.2]

theorem rTs_comp_on (hk : ∀ k, K k → g (f k) = h k) :
    ∀ ts, oTs K ts → rTs g (rTs f ts) = rTs h ts
  | [], _ => rfl
  | t :: ts, ho => by simp only [rTs, rT_comp_on hk t ho.1, rTs_comp_on hk ts ho.2]

theorem rArgs_comp_on (hk : ∀ k, K k → g (f k) = h k) :
    ∀ xs, oArgs K xs → rArgs g (rArgs f xs) = rArgs h xs
  | [], _ => rfl
  | a :: xs, ho => by simp only [rArgs, rT_comp_on hk a.2 ho.1, rArgs_comp_on hk xs ho.2]

theorem rBs_comp_on (hk : ∀ k, K k → g (f k) = h k) :
    ∀ bs, oBs K bs → rBs g (rBs f bs) = rBs h bs
  | [], _ => rfl
  | b :: bs, ho => by simp only [rBs, rT_comp_on hk b.1.1 ho.1, rBs_comp_on hk bs ho.2]

theorem rRows_comp_on (hk : ∀ k, K k → g (f k) = h k) :
    ∀ rows, oRows K rows → rRows g (rRows f rows) = rRows h rows
  | [], _ => rfl
  | r :: rs, ho => by
    simp only [rRows, rI_comp_on hk r.1 ho.1.1, rVs_comp_on hk r.2 ho.1.2, rRows_comp_on hk rs ho.2]

theorem rVs_comp_on (hk : ∀ k, K k → g (f k) = h k) :
    ∀ vs, oVs K vs → rVs g (rVs f vs) = rVs h vs
  | [], _ => rfl
  | v :: vs, ho => by simp only [rVs, rV_comp_on hk v ho.1, rVs_comp_on hk vs ho.2]

end

/-- **Two renamings in turn act on a place as one that agrees with them on its keys.** -/
theorem rP_comp_on (hk : ∀ k, K k → g (f k) = h k) {π : Place} (ho : oP K π) :
    rP g (rP f π) = rP h π := by
  simp [rP, rF_comp_on hk π.frame ho]

end

/-- On a key below `F ++ rel`, the swap of `F ++ rel` for `F'` and then of `F'` for `C ++ rel` is
the swap of `F` for `C`. -/
theorem swap_compose_key (F C F' rel x : Key) :
    swapK F' (C ++ rel) (swapK (F ++ rel) F' (F ++ rel ++ x)) = swapK F C (F ++ rel ++ x) := by
  rw [swap_below, swap_below, List.append_assoc F rel x, swap_below, List.append_assoc]

/-- **Two composed swaps act as one below a root**: on a place whose keys are below `F ++ rel`,
the swap of `F ++ rel` for `F'` and then of `F'` for `C ++ rel` is the swap of `F` for `C`. -/
theorem swap_compose_below (F C F' rel : Key) {π : Place} (ho : oP (fun k => F ++ rel <+: k) π) :
    rP (swapK F' (C ++ rel)) (rP (swapK (F ++ rel) F') π) = rP (swapK F C) π := by
  refine rP_comp_on (fun k hk => ?_) ho
  obtain ⟨x, rfl⟩ := hk
  exact swap_compose_key F C F' rel x

end Ren

end Lemma.Ir
