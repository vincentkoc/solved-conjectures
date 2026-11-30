import Green51UniformRootTargetTail
import Green51UniformSizeConditioning

/-! # Summing over flats and conditioning on the prescribed number of points -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats
namespace Green51UniformSliceFlatLaw
open scoped Classical Pointwise
local notation "F" => ZMod 2

noncomputable def flat_dim {n : ℕ} (B : Finset (Cube n)) : ℕ :=
  maxCosetDim F (Cube n) (↑(B+B):Set (Cube n))

noncomputable def large_codes (n m : ℕ) : Finset (Cube n→Cube m) :=
  univ.filter fun f => slice_cut n < flat_dim (marked 0 f)

noncomputable def large_inputs (n s : ℕ) : Finset (Finset (Cube n)) :=
  ((univ : Finset (Cube n)).powersetCard s).filter fun B => slice_cut n < flat_dim B

theorem codes_union (n m : ℕ) :
    large_codes n m ⊆ (Green51SidonThinning.targets (slice_cut n) univ).biUnion (hitting_codes (0:Cube m)) := by
  classical
  intro f hf
  simp only [mem_biUnion,hitting_codes,mem_filter,mem_univ,true_and]
  by_contra! miss
  have bound : flat_dim (marked (0:Cube m) f) ≤ slice_cut n := by
    apply Green51ExponentialDensityRate.dimension_of_direction_bound
    intro W a inside
    by_contra! dim
    obtain ⟨U,hU,hits⟩ := Green51SidonThinning.witness_target (subset_univ _) W a dim inside
    exact miss U hU hits
  exact (not_lt_of_ge bound) (mem_filter.mp hf).2

theorem global_scaled_tail {n m : ℕ} (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n) :
    (2:ℝ)^(n*(slice_cut n/8)+2*n+m+3)*code_share (large_codes n m) ≤ 3 := by
  classical
  let T := Green51SidonThinning.targets (slice_cut n) (univ:Finset (Cube n))
  let d := n*(slice_cut n+1)
  let g := n*(slice_cut n+3+slice_cut n/8)+m+3
  let W := (Fintype.card (Cube m):ℝ)^Fintype.card (Cube n)
  have wp : 0<W := by dsimp [W];positivity
  have raw := (card_le_card (codes_union n m)).trans card_biUnion_le
  have union : code_share (large_codes n m) ≤ ∑ U ∈ T, code_share (hitting_codes (0:Cube m) U) := by
    unfold code_share
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ wp.le
    exact_mod_cast raw
  have s : (2:ℝ)^g*code_share (large_codes n m) ≤ T.card*3 := calc
    _ ≤ (2:ℝ)^g*∑ U∈T,code_share (hitting_codes (0:Cube m) U) := by gcongr
    _ = ∑ U∈T, (2:ℝ)^g*code_share (hitting_codes (0:Cube m) U) := mul_sum ..
    _ ≤ ∑ _U∈T, (3:ℝ) := sum_le_sum fun _ hU => marked_flat_tail large span lower hU
    _ = _ := by simp
  have count : (T.card:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast Green51SidonThinning.target_count (slice_cut n) (univ:Finset (Cube n))
  have geq : g=d+(n*(slice_cut n/8)+2*n+m+3) := by dsimp [g,d];ring
  rw [geq,pow_add,mul_assoc] at s
  apply le_of_mul_le_mul_left (a:=((2:ℝ)^d)) _ (by positivity)
  exact s.trans (mul_le_mul_of_nonneg_right count (by norm_num))

theorem fixed_slice_rare {n m s : ℕ} (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n)
    (size : 2^n=2^m*s) :
    ((large_inputs n s).card:ℝ)/((2^n).choose s:ℝ) ≤ ((2:ℝ)^(n*(slice_cut n/8)+m))⁻¹ := by
  classical
  have posm : 0< m := by omega
  have cV : Fintype.card (Cube n) = 2^n := by simp [Cube,Fintype.card_pi]
  have cY : Fintype.card (Cube m) = 2^m := by simp [Cube,Fintype.card_pi]
  have two : 2 ≤ Fintype.card (Cube m) := by rw [cY];exact Nat.le_self_pow (by omega : m≠0) 2
  have cond := uniform_conditioning (0:Cube m) s (fun B : Finset (Cube n) => slice_cut n < flat_dim B) two (by rwa [cV,cY])
  change (Fintype.card (Cube m))^(Fintype.card (Cube n))*(large_inputs n s).card ≤
    (Fintype.card (Cube n)+1)*(Fintype.card (Cube n)).choose s*(large_codes n m).card at cond
  have choosep : 0<(2^n).choose s := Nat.choose_pos (by
    have h := Nat.le_mul_of_pos_left s (pow_pos (by decide : 0<2) m);omega)
  have cond' : ((large_inputs n s).card:ℝ)/((2^n).choose s:ℝ) ≤ ((2:ℝ)^n+1)*code_share (large_codes n m) := by
    unfold code_share
    rw [←mul_div_assoc, div_le_div_iff₀ (by exact_mod_cast choosep) (by positivity)]
    rw [cV] at cond ⊢
    push_cast
    exact_mod_cast (show (large_inputs n s).card*Fintype.card (Cube m)^(2^n) ≤
      ((2^n+1)*(large_codes n m).card)*(2^n).choose s by nlinarith only [cond])
  have bound := global_scaled_tail large span lower
  have cp : 0 ≤ code_share (large_codes n m) := by unfold code_share;positivity
  apply cond'.trans
  rw [←one_div,le_div_iff₀ (by positivity)]
  have c : (2:ℝ)^n+1 ≤ 2*(2:ℝ)^n := by have h : (1:ℝ)≤2^n := one_le_pow₀ (by norm_num);linarith
  let d := n*(slice_cut n/8)+m
  have fac : ((2:ℝ)^n+1)*(2:ℝ)^d*3 ≤ 2^(n*(slice_cut n/8)+2*n+m+3) := calc
    _ ≤ (2*(2:ℝ)^n)*2^d*3 := by gcongr
    _ ≤ (2:ℝ)^(n+d+3) := by rw [pow_add (2:ℝ) (n+d) 3,pow_add (2:ℝ) n d]; nlinarith only [mul_nonneg (show 0≤(2:ℝ)^n by positivity) (show 0≤(2:ℝ)^d by positivity)]
    _ ≤ _ := exp_le (by dsimp [d];omega)
  change (((2:ℝ)^n+1)*code_share (large_codes n m))*(2:ℝ)^d ≤ 1
  have h := (mul_le_mul_of_nonneg_right fac cp).trans bound
  nlinarith only [h]

theorem fixed_slice_upper {n m s : ℕ} (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n)
    (size : 2^n=2^m*s) :
    ((large_inputs n s).card:ℝ)/((2^n).choose s:ℝ) ≤ ((2:ℝ)^m)⁻¹ := by
  apply (fixed_slice_rare large span lower size).trans
  exact inv_anti₀ (by positivity) (exp_le (by omega))

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.flat_dim
#print axioms Green51UniformSliceFlatLaw.large_codes
#print axioms Green51UniformSliceFlatLaw.large_inputs
#print axioms Green51UniformSliceFlatLaw.codes_union
#print axioms Green51UniformSliceFlatLaw.global_scaled_tail
#print axioms Green51UniformSliceFlatLaw.fixed_slice_upper
#print axioms Green51UniformSliceFlatLaw.fixed_slice_rare
