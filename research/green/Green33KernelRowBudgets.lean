import Green33KernelSingletons
import Green33BaerQuadraticRetention
open Finset Green33SlideFloor Green33SlideProfile Green33LayerSlides
open scoped Pointwise
namespace Green33KernelLaw
/-- Distinct-label slots counted once per unordered pair. -/
theorem slot_total {m : ℕ+} (b : ZMod m → ℝ) :
    2 * (∑ c : ZMod m, ∑ i : ZMod m, if i ∈ lowerLabels c then b i * b (c-i) else 0) +
      ∑ i, (b i)^2 = (∑ i, b i)^2 := by
  classical
  let f (i j : ZMod m) := if i.val < j.val then b i*b j else 0
  have row : (∑ c : ZMod m, ∑ i : ZMod m, if i ∈ lowerLabels c then b i*b (c-i) else 0) =
      ∑ i, ∑ j, f i j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simpa [f,lowerLabels] using (Equiv.subRight i).sum_comp (f i)
  have flip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  have cells (i j : ZMod m) : f i j + f j i + (if j=i then (b i)^2 else 0) = b i*b j := by
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · have ne : j ≠ i := fun h => lt.ne (congrArg ZMod.val h.symm)
      simp [f,lt,lt_asymm lt,ne]
    · obtain rfl := ZMod.val_injective _ eq
      simp [f,pow_two]
    · have ne : j ≠ i := fun h => gt.ne (congrArg ZMod.val h)
      simp [f,gt,lt_asymm gt,ne,mul_comm]
  have total := congrArg (fun z : ZMod m → ZMod m → ℝ => ∑ i, ∑ j, z i j)
    (funext fun i => funext fun j => cells i j)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum,← sum_mul] at total
  rw [row,← flip]
  linarith [total,flip,sq (∑ i,b i)]
#print axioms slot_total


variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

omit [Fintype H] [DecidableEq H] in
theorem singles_slot_total (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B) :
    2*(∑ c : ZMod m, ((singlesRow π B c).card : ℝ)) + B.card = (B.card : ℝ)^2 := by
  classical
  let b (i : ZMod m) : ℝ := (layer π B i).card
  have card (i : ZMod m) : (layer π B i).card ≤ 1 := by
    apply card_le_one_iff_subsingleton.mpr
    intro a ha v hv
    exact one (mem_filter.mp ha).1 (mem_filter.mp hv).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hv).2.symm)
  have val (i : ZMod m) : b i = if (layer π B i).Nonempty then 1 else 0 := by
    by_cases h : (layer π B i).Nonempty
    · rw [if_pos h]
      have eq : (layer π B i).card = 1 := by have := card_pos.mpr h; have := card i; omega
      simp [b,eq]
    · simp [b,not_nonempty_iff_eq_empty.mp h]
  have totalN : ∑ i : ZMod m, (layer π B i).card = B.card := by
    simpa [layer] using sum_card_fiberwise_eq_card_filter B (univ : Finset (ZMod m)) π
  have total : ∑ i, b i = B.card := by dsimp only [b]; exact_mod_cast totalN
  have diag : ∑ i, (b i)^2 = B.card := by
    rw [← total]
    apply sum_congr rfl
    intro i _
    rw [val]; split <;> norm_num
  have entry (c i : ZMod m) :
      (if i ∈ lowerLabels c then b i*b (c-i) else 0) = if i ∈ singlesRow π B c then 1 else 0 := by
    rw [val,val]
    by_cases a : (layer π B i).Nonempty <;> by_cases d : (layer π B (c-i)).Nonempty <;> simp [singlesRow,a,d]
  have count (c : ZMod m) : (∑ i, if i ∈ lowerLabels c then b i*b (c-i) else 0) = (singlesRow π B c).card := by
    simp_rw [entry]
    simp
  have eq := slot_total b
  simp_rw [count] at eq
  rwa [diag,total] at eq
#print axioms singles_slot_total

omit [Fintype H] in
/-- Only unordered pairs outside the distinct pairs of B can
supply a point absent from its distinct-label sumset. -/
theorem missing_pair_budget (π : H →+ ZMod m) (T B : Finset H)
    (sub : B ⊆ T) (one : Set.InjOn π B) :
    (T+T).card + B.card.choose 2 ≤ (crossSet π B).card + (T.card+1).choose 2 := by
  classical
  have inc : B+B ⊆ crossSet π B ∪ B.image (fun a => a+a) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    by_cases eq : π a = π b
    · obtain rfl := one ha hb eq
      exact mem_union_right _ (mem_image_of_mem _ ha)
    · apply mem_union_left
      exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,eq⟩,rfl⟩
  have cnt : (B+B).card ≤ (crossSet π B).card + B.card :=
    ((card_le_card inc).trans (card_union_le ..)).trans (Nat.add_le_add_left card_image_le _)
  have h := Green33BaerQuadratic.retained_pair_budget T B sub
  have tri : (B.card+1).choose 2 = B.card + B.card.choose 2 :=
    (Nat.choose_succ_succ B.card 1).trans (by simp)
  omega
#print axioms missing_pair_budget

end Green33KernelLaw
