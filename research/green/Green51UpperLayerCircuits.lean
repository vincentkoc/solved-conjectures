import Green51UpperLayerDirections

/-! # Shortest odd circuits in every upper Hamming layer family -/

open Finset Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51TopLayers

/-- Partition the coordinates into consecutive rounds visiting the `g` blocks. -/
def bucket {n g : ℕ} (i : Fin g) : Finset (Fin n) := univ.filter fun j => j.val % g = i.val

theorem bucket_bound {n g d : ℕ} (pos : 0 < g) (fits : n ≤ d * g) (i : Fin g) :
    (bucket (n:=n) i).card ≤ d := by
  let slot (j : Fin n) : Fin d := ⟨j.val / g, (Nat.div_lt_iff_lt_mul pos).mpr (j.isLt.trans_le fits)⟩
  have inj : (↑(bucket (n:=n) i) : Set (Fin n)).InjOn slot := by
    intro x hx y hy eq
    have mx : x.val % g = i.val := (mem_filter.mp hx).2
    have my : y.val % g = i.val := (mem_filter.mp hy).2
    have same : x.val / g = y.val / g := congrArg Fin.val eq
    apply Fin.ext
    calc
      _ = x.val % g + g * (x.val / g) := (Nat.mod_add_div _ _).symm
      _ = y.val % g + g * (y.val / g) := by rw [mx, my, same]
      _ = _ := Nat.mod_add_div _ _
  simpa using card_le_card_of_injOn slot (t:=univ) (fun _ _ => mem_univ _) inj

theorem bucket_injective {n g : ℕ} (room : g ≤ n + 1) :
    Function.Injective (fun i : Fin g => off (bucket (n:=n) i)) := by
  intro i j eq
  have sets : bucket (n:=n) i = bucket (n:=n) j := by simpa using congrArg zeros eq
  have check (a b : Fin g) (lt : a.val < n) (h : bucket (n:=n) a = bucket (n:=n) b) : a = b := by
    let k : Fin n := ⟨a.val, lt⟩
    have mem : k ∈ bucket a := by simp [k, bucket, Nat.mod_eq_of_lt a.isLt]
    rw [h] at mem
    apply Fin.ext
    simpa [k, bucket, Nat.mod_eq_of_lt a.isLt] using mem
  by_cases hi : i.val < n
  · exact check i j hi sets
  by_cases hj : j.val < n
  · exact (check j i hj sets.symm).symm
  exact Fin.ext (by omega)

theorem bucket_sum {n g : ℕ} (pos : 0 < g) (odd : Odd g) :
    (∑ i : Fin g, off (bucket (n:=n) i)) = 0 := by
  funext j
  let k : Fin g := ⟨j.val % g, Nat.mod_lt _ pos⟩
  have value (i : Fin g) : off (bucket i) j = if i = k then 0 else 1 := by
    by_cases h : i=k
    · subst i; simp [off, bucket, k]
    · have ne : j.val % g ≠ i.val := fun eq => h (Fin.ext eq.symm)
      simp [off, bucket, h, ne]
  rw [Finset.sum_apply]
  simp_rw [value]
  rw [← add_sum_erase _ _ (mem_univ k)]
  simp only [if_pos rfl, zero_add, Pi.zero_apply]
  have one (i : Fin g) (hi : i ∈ univ.erase k) : (if i = k then 0 else 1 : F) = 1 :=
    if_neg (ne_of_mem_erase hi)
  rw [sum_eq_card_nsmul one, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
  simp only [ite_true, zero_add, nsmul_eq_mul, mul_one]
  rw [ZMod.natCast_eq_zero_iff]
  obtain ⟨t, ht⟩ := odd
  exact ⟨t, by omega⟩

/-- The bucket complements attain the least admissible odd length. -/
theorem circuit {n d g : ℕ} (pos : 0 < g) (odd : Odd g) (room : g ≤ n + 1)
    (fits : n ≤ d * g) (least : ∀ s, Odd s → n ≤ d * s → g ≤ s) :
    ∃ C, Green51GirthFrame.ShortestOddCircuit (topLayers n d) C ∧ C.card = g := by
  let word (i : Fin g) := off (bucket (n:=n) i)
  let C := univ.image word
  have inj : Function.Injective word := bucket_injective room
  have count : C.card=g := by simp [C, card_image_of_injective _ inj]
  refine ⟨C, ⟨?_, count ▸ odd, ?_, ?_⟩, count⟩
  · rintro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _, by simpa [word] using bucket_bound pos fits i⟩
  · simpa only [C, sum_image inj.injOn] using bucket_sum (n:=n) pos odd
  · intro R sub o z
    rw [count]
    exact least _ o (odd_rank_bound R sub o z)

/-- In every rank the odd girth is the least odd integer whose `d`-fold multiple reaches the rank. -/
theorem all_ranks (n d : ℕ) (hd : 0 < d) :
    ∃ C, Green51GirthFrame.ShortestOddCircuit (topLayers n d) C ∧
      ∀ s, Odd s → (C.card ≤ s ↔ n ≤ d * s) := by
  classical
  have test : n ≤ d * (2 * (n / 2) + 1) := by
    have low : 2 * (n / 2) + 1 ≤ d * (2 * (n / 2) + 1) := by
      simpa using Nat.mul_le_mul_right (2 * (n / 2) + 1) hd
    omega
  have ex : ∃ k, n ≤ d * (2 * k + 1) := ⟨n / 2, test⟩
  let k := Nat.find ex
  have fits : n ≤ d * (2 * k + 1) := Nat.find_spec ex
  have small : k ≤ n / 2 := Nat.find_min' ex test
  have least (s) (odd : Odd s) (cover : n ≤ d * s) : 2 * k + 1 ≤ s := by
    obtain ⟨m, rfl⟩ := odd
    have km : k ≤ m := Nat.find_min' ex cover
    omega
  obtain ⟨C, spec, num⟩ := circuit (by omega) ⟨k, rfl⟩ (by omega) fits least
  refine ⟨C, spec, fun s o => ?_⟩
  rw [num]
  exact ⟨fun le => fits.trans (Nat.mul_le_mul_left d le), least s o⟩

/-- The first rank at which the upper layers can have odd girth `2t + 3` realizes that girth. -/
theorem first_rank (d t : ℕ) (hd : 0 < d) :
    ∃ C, Green51GirthFrame.ShortestOddCircuit (topLayers (d * (2 * t + 1) + 1) d) C ∧
      C.card = 2 * t + 3 := by
  have low : 2 * t + 1 ≤ d * (2 * t + 1) := by simpa using Nat.mul_le_mul_right (2 * t + 1) hd
  apply circuit (by omega) ⟨t + 1, by omega⟩ (by omega) (by nlinarith)
  intro s hs fits
  by_contra! less
  obtain ⟨a, ha⟩ := hs
  have sm : s ≤ 2 * t + 1 := by omega
  have impossible := Nat.mul_le_mul_left d sm
  omega

end Green51TopLayers

#print axioms Green51TopLayers.bucket
#print axioms Green51TopLayers.bucket_bound
#print axioms Green51TopLayers.bucket_injective
#print axioms Green51TopLayers.bucket_sum
#print axioms Green51TopLayers.circuit
#print axioms Green51TopLayers.all_ranks
#print axioms Green51TopLayers.first_rank
