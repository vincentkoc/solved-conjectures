import GoormaghtighLengthRanges

/-! # An effective count for odd-length repunit collisions -/

namespace Goormaghtigh.OddLength
open Finset

open Classical in
noncomputable def oddValues (X : ℕ) : Finset ℕ := (Icc 1 X).filter OddCollision

open Classical in
noncomputable def primeValues (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n ↦ n.Prime ∧ IsGoormaghtighNumber n

private def rows (n : ℕ) (length cap : ℕ → ℕ) : Finset ℕ :=
  (range n).biUnion fun j ↦ (Icc 1 (cap j)).image fun x ↦ repunit x (2*length j+1)

private theorem rows_size (n : ℕ) (length cap : ℕ → ℕ) :
    (rows n length cap).card ≤ ∑ j ∈ range n, cap j := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (by simp)

private theorem in_row {N j n x : ℕ} {len cap : ℕ → ℕ} (hj : j < n)
    (hx : 0 < x) (h : x ≤ cap j) (eq : repunit x (2*len j+1)=N) : N ∈ rows n len cap :=
  mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨x,mem_Icc.mpr ⟨hx,h⟩,eq⟩⟩

private theorem sum_four (m : ℕ) : (∑ k ∈ range (m+1),4^k) ≤ 2*4^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [sum_range_succ,pow_succ];omega

private theorem mid_sum (m : ℕ) : (∑ i ∈ range m,2^(m+i)) ≤ 4^m := by
  have geom (n : ℕ) : (∑ i ∈ range n,2^i) < 2^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ];omega
  simp_rw [pow_add]
  rw [←mul_sum,show (4:ℕ)^m=2^m*2^m by rw [←mul_pow];rfl]
  exact Nat.mul_le_mul_left _ (geom m).le

private theorem square_le_exp (m : ℕ) : m^2≤2*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m<3
    · interval_cases m <;> decide
    rw [pow_succ (2:ℕ)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
    nlinarith only [ih,Nat.zero_le (j^2),Nat.zero_le j]

/-- At every cutoff up to 2^(4m²), at most 8·4^m distinct values have two odd lengths. -/
theorem finite_count {X m : ℕ} (cap : X≤2^(4*m^2)) : (oddValues X).card≤8*4^m := by
  classical
  let A := rows (m+1) id (fun j ↦ 4^j)
  let B := rows m (fun i ↦ 2*m-i) (fun i ↦ 2^(m+i))
  let C := rows (2*m^2+1) id (fun _ ↦ 2^m)
  have cover : oddValues X ⊆ (A∪B)∪C := by
    intro N hn
    obtain ⟨i,o⟩ := mem_filter.mp hn
    obtain ⟨x,y,k,l,hx,xy,hl,lt,ex,ey⟩ := ordered_witness o
    obtain ⟨kc,xb,mid,large⟩ := length_ranges hx xy lt ex ey ((mem_Icc.mp i).2.trans cap)
    have xp : 0 < x := by omega
    by_cases h : k ≤ m
    · apply mem_union_left _; apply mem_union_left _
      exact in_row (j:=k) (by omega) xp xb ex
    by_cases h' : k≤2*m
    · apply mem_union_left _; apply mem_union_right _
      apply in_row (j:=2*m-k) (by omega) xp (mid (by omega) h')
      simpa only [show 2*m-(2*m-k)=k by omega] using ex
    apply mem_union_right _
    exact in_row (j:=k) (by omega) xp (large (by omega)) ex
  have ca : A.card≤2*4^m := (rows_size ..).trans (sum_four m)
  have cb : B.card≤4^m := (rows_size ..).trans (mid_sum m)
  have cc : C.card≤5*4^m := by
    have h : C.card≤(2*m^2+1)*2^m := by simpa [C] using rows_size (2*m^2+1) id (fun _ ↦ 2^m)
    apply h.trans
    rw [show (4:ℕ)^m=2^m*2^m by rw [←mul_pow];rfl]
    have pos : 1≤2^m := Nat.one_le_pow _ _ (by decide)
    have c : 2*m^2+1≤5*2^m := by have := square_le_exp m;omega
    exact (Nat.mul_le_mul_right _ c).trans_eq (by ring)
  have union := (card_le_card cover).trans (card_union_le _ _)
  have ab := card_union_le A B
  omega

theorem prime_subset (X : ℕ) : primeValues X ⊆ oddValues X := by
  classical
  intro n hn
  obtain ⟨hi,p,o⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,prime_in_odd p o⟩

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.finite_count
#print axioms Goormaghtigh.OddLength.prime_subset
