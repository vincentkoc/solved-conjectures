import Green51PrivateMatchings

/-! # A lower bound for every sum of two tags -/

open Finset
namespace Green51MatchingFrequency

/-- Each of two symmetric distributions supplies at least one fifteenth of all pairs at every sum. -/
theorem convolution_floor (a b u v l : ℕ) (ac : a + 3 * u=15 * l) (bc : b + 3 * v=15 * l)
    (lu : l ≤ u) (lv : l ≤ v) :
    15 * l * l ≤ a * b + 3 * u * v ∧ 15 * l * l ≤ a * v + b * u + 2 * u * v := by
  by_cases ha : l ≤ a
  · have A := Nat.mul_le_mul_right b ha
    have U := Nat.mul_le_mul_right v lu
    have V := Nat.mul_le_mul_right v ha
    have B := Nat.mul_le_mul_right b lu
    constructor <;> nlinarith only [A, U, V, B, congrArg (fun n : ℕ => l * n) bc]
  by_cases hb : l ≤ b
  · have B := Nat.mul_le_mul_right a hb
    have V := Nat.mul_le_mul_right u lv
    have U := Nat.mul_le_mul_right u hb
    have A := Nat.mul_le_mul_right a lv
    constructor <;> nlinarith only [A, U, V, B, congrArg (fun n : ℕ => l * n) ac]
  have hu : 4 * l ≤ u := by omega
  have hv : 4 * l ≤ v := by omega
  have uv := Nat.mul_le_mul hu hv
  constructor <;> nlinarith only [uv, Nat.zero_le (a * b), Nat.zero_le (a * v), Nat.zero_le (b * u)]
end Green51MatchingFrequency

open Finset Green51SixBlocks
namespace Green51MatchingFrequency

def hist {α : Type*} [Fintype α] (f : α → Tag) (t : Tag) : ℕ :=
  (univ.filter (fun x => f x=t)).card

theorem four_sum (f : Tag → ℕ) : ∑ s, f s = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Nat.add_assoc]

theorem hist_total {α : Type*} [Fintype α] (f : α → Tag) (a u : ℕ)
    (zero : hist f 0=a) (rest : ∀ t, t ≠ 0 → hist f t=u) : a + 3 * u=Fintype.card α := by
  have bound := card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := (univ : Finset Tag))
    (f := f) (fun x _ => mem_univ _)
  change (univ : Finset α).card = ∑ t, hist f t at bound
  rw [four_sum, card_univ] at bound
  change hist f (0, 0)=a at zero
  rw [zero, rest (0, 1) (by decide), rest (1, 0) (by decide), rest (1, 1) (by decide)] at bound
  omega

def countPairs {α β : Type*} [Fintype α] [Fintype β] (f : α → Tag) (g : β → Tag) (t : Tag) : ℕ :=
  (univ.filter fun p : α × β => f p.1 + g p.2 = t).card

theorem pair_convolution {α β : Type*} [Fintype α] [Fintype β] (f : α → Tag) (g : β → Tag) (t : Tag) :
    (∑ s, hist f s * hist g (t - s)) = countPairs f g t := by
  classical
  let box (s : Tag) := (univ.filter fun a : α => f a=s) ×ˢ (univ.filter fun b : β => g b=t - s)
  have dis : (↑(univ : Finset Tag) : Set Tag).PairwiseDisjoint box := by
    intro a _ b _ ne
    apply disjoint_left.mpr
    intro z ha hb
    exact ne (((mem_filter.mp (mem_product.mp ha).1).2).symm.trans (mem_filter.mp (mem_product.mp hb).1).2)
  have inc : univ.biUnion box ⊆ univ.filter (fun p : α × β => f p.1 + g p.2=t) := by
    intro p hp
    obtain ⟨s, _, hs⟩ := mem_biUnion.mp hp
    obtain ⟨h, k⟩ := mem_product.mp hs
    apply mem_filter.mpr
    exact ⟨mem_univ _, by rw [(mem_filter.mp h).2, (mem_filter.mp k).2]; abel⟩
  have back : univ.filter (fun p : α × β => f p.1 + g p.2=t) ⊆ univ.biUnion box := by
    intro p hp
    have eq := (mem_filter.mp hp).2
    apply mem_biUnion.mpr
    refine ⟨f p.1, mem_univ _, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    rw [← eq]
    abel
  have eql := congrArg Finset.card (Subset.antisymm inc back)
  rw [card_biUnion dis] at eql
  simpa only [countPairs, box, card_product, hist] using eql

private def mass (a u : ℕ) (t : Tag) := if t=0 then a else u

private theorem weight_table (a b u v : ℕ) (t : Tag) :
    (∑ s, mass a u s * mass b v (t - s)) =
      if t=0 then a * b + 3 * u * v else a * v + b * u + 2 * u * v := by
  rw [four_sum]
  obtain ⟨i, j⟩ := t
  fin_cases i <;> fin_cases j <;> norm_num [mass, Prod.sub_def] <;> ring

theorem pair_hist_floor {α β : Type*} [Fintype α] [Fintype β]
    (f : α → Tag) (g : β → Tag) (l u v : ℕ) (fu : ∀ t, t ≠ 0 → hist f t=u)
    (gv : ∀ t, t ≠ 0 → hist g t=v) (fa : Fintype.card α=15 * l) (gb : Fintype.card β=15 * l)
    (lu : l ≤ u) (lv : l ≤ v) (t : Tag) : 15 * l * l ≤ countPairs f g t := by
  let a := hist f 0
  let b := hist g 0
  have h := convolution_floor a b u v l ((hist_total f a u rfl fu).trans fa)
    ((hist_total g b v rfl gv).trans gb) lu lv
  have F (s : Tag) : hist f s=mass a u s := by by_cases hs : s=0 <;> simp [mass, hs, a, fu]
  have G (s : Tag) : hist g s=mass b v s := by by_cases hs : s=0 <;> simp [mass, hs, b, gv]
  have c := (pair_convolution f g t).le
  simp only [F, G, weight_table] at c
  split at c
  · exact h.1.trans c
  · exact h.2.trans c
end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.convolution_floor
#print axioms Green51MatchingFrequency.hist
#print axioms Green51MatchingFrequency.four_sum
#print axioms Green51MatchingFrequency.hist_total
#print axioms Green51MatchingFrequency.countPairs
#print axioms Green51MatchingFrequency.pair_convolution
#print axioms Green51MatchingFrequency.pair_hist_floor
