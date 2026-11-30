import Erdos478CosetExponentialStake

/-! Sharp truncated first-moment bounds for integer counts with first two
moments 1 and 2. Half-integer cutoffs retain the lattice improvement. -/
namespace Erdos478.TrimmedGaps
open Finset FrobeniusCounts
noncomputable section

def cap (s : ℕ) : ℝ := ((s:ℝ)+1)/2
def floorMean (s : ℕ) : ℝ := 1-1/(2*(s:ℝ))
def clipped (s x : ℕ) : ℝ := min (x:ℝ) (cap s)
def frontier (s : ℕ) (ρ : ℝ) := floorMean s-cap s*ρ

theorem clipped_nonneg (s x : ℕ) : 0≤clipped s x := le_min (Nat.cast_nonneg _) (by dsimp [cap];positivity)

theorem lattice_minorant {s : ℕ} (hs : 0<s) (x : ℕ) :
    (x:ℝ)-((x:ℝ)^2-x)/(2*(s:ℝ))≤clipped s x := by
  have sp : 0<(s:ℝ) := by exact_mod_cast hs
  apply le_min
  · have xx : 0≤(x:ℝ)^2-x := by
      cases x with
      | zero => norm_num
      | succ n => push_cast; nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
    exact sub_le_self _ (div_nonneg xx (by positivity))
  · have h : 0≤((x:ℝ)-s)*((x:ℝ)-(s+1)) := by
      by_cases lo : x≤s
      · have h' : (x:ℝ)≤s := by exact_mod_cast lo
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h' : (s:ℝ)+1≤x := by exact_mod_cast (show s+1≤x by omega)
        exact mul_nonneg (by linarith) (by linarith)
    dsimp [cap]
    field_simp
    nlinarith

theorem clipped_mean {I : Type*} [Fintype I] [Nonempty I] (X : I → ℕ)
    (one : uniform I (fun i => (X i:ℝ))=1) (two : uniform I (fun i => (X i:ℝ)^2)=2)
    {s : ℕ} (hs : 0<s) : floorMean s≤uniform I (fun i => clipped s (X i)) := by
  let c := (2*(s:ℝ))⁻¹
  have minor (i : I) : ((fun j => (X j:ℝ))-c • ((fun j => (X j:ℝ)^2)-(fun j => (X j:ℝ)))) i≤clipped s (X i) := by
    simpa only [c,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul] using lattice_minorant hs (X i)
  have h := uniform_mono minor
  rw [map_sub,map_smul,map_sub,one,two,smul_eq_mul] at h
  norm_num only [show (2:ℝ)-1=1 by norm_num,mul_one] at h
  simpa only [floorMean,c,one_div] using h

theorem quadratic_exp_neg {x : ℝ} (hx : 0≤x) : Real.exp (-x)≤1-x+x^2/2 := by
  have t := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at t
  have h : 1+x+x^2/2≤Real.exp x := by linarith
  have q : 0≤1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  calc
    _≤(1-x+x^2/2)*(1+x+x^2/2) := by nlinarith [sq_nonneg (x^2)]
    _≤_ := mul_le_mul_of_nonneg_left h q

theorem clipped_laplace {I : Type*} [Fintype I] [Nonempty I] (X : I → ℕ)
    (one : uniform I (fun i => (X i:ℝ))=1) (two : uniform I (fun i => (X i:ℝ)^2)=2)
    {s : ℕ} (hs : 0<s) {θ : ℝ} (ht : 0≤θ) :
    uniform I (fun i => Real.exp (-θ*clipped s (X i)))≤Real.exp (-θ*floorMean s+θ^2) := by
  let U := fun i => clipped s (X i)
  let Y := fun i => (X i:ℝ)^2
  have minor (i : I) : Real.exp (-θ*U i)≤((fun _ : I => (1:ℝ))-θ • U+(θ^2/2) • Y) i := by
    have cu : U i≤X i := min_le_left ..
    have non : 0≤U i := clipped_nonneg ..
    have bound := quadratic_exp_neg (mul_nonneg ht non)
    rw [neg_mul]
    apply bound.trans
    change 1-θ*U i+(θ*U i)^2/2≤1-θ*U i+(θ^2/2)*(X i:ℝ)^2
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) cu) (sq_nonneg θ)]
  have h := uniform_mono minor
  rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,uniform_one,two] at h
  apply h.trans
  apply le_trans _ (Real.add_one_le_exp _)
  have lower := mul_le_mul_of_nonneg_left (clipped_mean X one two hs) ht
  dsimp only [U] at *
  linarith

#print axioms lattice_minorant
#print axioms clipped_mean
#print axioms quadratic_exp_neg
#print axioms clipped_laplace
end
end Erdos478.TrimmedGaps
