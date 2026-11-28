import Erdos722FullLatinDesigns

/-! # The exceptional fraction tends to zero along the binary dimensions -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem cubic_blocks (d : ℕ) (hd : 1≤d) :
    let n := 2^d
    24*blockNumber n+3*n^2=n^3+2*n := by
  let n := 2^d
  have count := triple_incidence_count (cubeRule d).isBlockDesign
  rw [base_block_count (cubeRule d).isBlockDesign] at count
  have size : Fintype.card (Cube d)=n := by simp [Cube,n]
  rw [size] at count
  change blockNumber n*4=n.choose 3 at count
  have num := Nat.descFactorial_eq_factorial_mul_choose n 3
  change n.descFactorial 3=6*n.choose 3 at num
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.mul_one] at num
  have pos : 2≤n := Nat.pow_le_pow_right (by decide : 0<2) hd
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le pos
  change 24*blockNumber n+3*n^2=n^3+2*n
  rw [eq] at count num ⊢
  simp only [show 2+j-2=j by omega,show 2+j-1=j+1 by omega] at num
  nlinarith only [count,num]

theorem cubic_loss_lower {d : ℕ} (hd : 4≤d) : 3*2^d≤blockLoss d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  let m := 2^(3+k)
  have num : 2^(4+k)=2*m := by dsimp [m]; rw [show 4+k=(3+k)+1 by omega,pow_succ,mul_comm]
  have a := cubic_blocks (4+k) (by omega)
  have b := cubic_blocks (3+k) (by omega)
  change 24*blockNumber _+3*(2^(4+k))^2=(2^(4+k))^3+2*(2^(4+k)) at a
  rw [num] at a
  change 24*blockNumber m+3*m^2=m^3+2*m at b
  change 3*2^(4+k)≤blockNumber (2^(4+k))-blockNumber (2^(4+k)/2)
  rw [num,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have pos : 8≤m := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤3+k)
  obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le pos
  suffices h : 3*(2*m)+blockNumber m≤blockNumber (2*m) by omega
  rw [eq] at a b ⊢
  nlinarith only [a,b,Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3)]

/-- Beyond the first dimension the exceptional proportion is at most 2^{-2^d}. -/
theorem scaled_exception (d : ℕ) (hd : 4≤d) :
    2^(2^d)*(symmetricFillings d (by omega)).card ≤ 55296^(blockNumber (2^d)) := by
  let n := 2^d
  let E := (symmetricFillings d (by omega)).card
  let T := 55296^(blockNumber n)
  have bound := symmetric_count d (by omega)
  have grow : 4^n*2^n ≤ 3^blockLoss d := by
    calc
      _ = 2^(3*n) := by rw [show 4=2^2 by decide,← pow_mul,← pow_add];congr 1;omega
      _ ≤ 3^(3*n) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (cubic_loss_lower hd)
  have chain := (Nat.mul_le_mul_right E grow).trans (bound.trans (Nat.mul_le_mul_right T (Nat.sub_le _ _)))
  rw [Nat.mul_assoc] at chain
  exact Nat.le_of_mul_le_mul_left chain (by positivity)

/-- The proportions refer to distinct labelled systems, since their block sets
recover every local filling. The dimension starts at four. -/
theorem exceptional_density_zero :
    Tendsto (fun d : ℕ => ((symmetricFillings (d+4) (by omega)).card : ℝ)/
      (55296:ℝ)^(blockNumber (2^(d+4)))) atTop (𝓝 0) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
  · exact Filter.Eventually.of_forall fun d => by positivity
  · apply Filter.Eventually.of_forall
    intro d
    let E := (symmetricFillings (d+4) (by omega)).card
    have h := scaled_exception (d+4) (by omega)
    have ex : d≤2^(d+4) := (by omega : d≤d+4).trans (show d+4<2^(d+4) from Nat.lt_two_pow_self).le
    have le := (Nat.mul_le_mul_right E (Nat.pow_le_pow_right (by decide : 0<2) ex)).trans h
    rw [div_pow,one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast le

#print axioms exceptional_density_zero
#print axioms cubic_loss_lower
#print axioms scaled_exception
end
end Erdos722.PathTransport
