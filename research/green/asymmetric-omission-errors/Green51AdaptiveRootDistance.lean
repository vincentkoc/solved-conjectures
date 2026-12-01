import Green51ApproximateRootBarrier

/-! # Distance from all short binary sumset roots at the square-root omission scale -/

open scoped Pointwise

open Finset Real Filter Green53BasisHoles
open scoped Classical Pointwise BigOperators symmDiff Topology

namespace Green51MaskApproximation

theorem table_decay (C : ℕ) :
    ∃ γ κ : ℝ,0 < γ ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,∀ d e f : ℕ,
      (d : ℝ) ≤ C*(sqrt 2)^n → ((n : ℝ)+1)*e ≤ γ*(sqrt 2)^n → (f : ℝ) ≤ (sqrt 2)^n →
      (table n d e (d+f) : ℝ)/(((2^n-1).choose d : ℕ) : ℝ) ≤
        exp (-κ*(sqrt 2)^n) := by
  let M : ℝ := C+1
  let a := exp (-(M^2))
  let η := a/(8*M^3)
  let σ := η*a/8
  let γ := min 1 (σ/8)
  have mp : 1 ≤ M := by dsimp [M];linarith only [Nat.cast_nonneg (α := ℝ) C]
  have mpos : 0 < M := by linarith
  have ap : 0 < a := exp_pos _
  have a1 : a ≤ 1 := by simpa only [exp_zero] using (exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg M)))
  have ep : 0 < η := div_pos ap (by positivity)
  have sp : 0 < σ := by dsimp [σ];positivity
  have gp : 0 < γ := lt_min (by norm_num) (by positivity)
  have sm : 8*η*M^3 ≤ a := by dsimp [η];field_simp <;> norm_num
  have cap : η*M ≤ 1 := by
    have big : M ≤ 8*M^3 := by nlinarith only [mp,one_le_pow₀ mp (n := 2),
      mul_le_mul_of_nonneg_left (one_le_pow₀ mp (n := 2)) mpos.le]
    calc _ = a*M/(8*M^3) := by dsimp [η];ring
         _ ≤ 1 := (div_le_one (by positivity)).mpr ((mul_le_mul_of_nonneg_right a1 mpos.le).trans
           (by simpa only [one_mul] using big))
  refine ⟨γ,σ/2,gp,by positivity,?_⟩
  filter_upwards [linear_slack (4*(M+1)) ap,linear_slack 16 sp] with n big tiny
  intro d e f hd he hf
  let q := (sqrt 2)^n
  let N := Fintype.card (Cube n)
  have order : N=2^n := by simp [N,Green53BasisHoles.Cube]
  have qone : 1 ≤ q := one_le_pow₀ (Real.one_lt_sqrt_two.le : 1 ≤ sqrt 2)
  have qpos : 0 < q := by linarith
  have nn : (N : ℝ)=(2 : ℝ)^n := by exact_mod_cast order
  have sq : q^2=(N : ℝ) := by
    rw [nn];dsimp [q];rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  have en : (e : ℝ) ≤ q := by
    have eqn : (e : ℝ) ≤ ((n : ℝ)+1)*e := by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) e)]
    exact eqn.trans (he.trans ((mul_le_mul_of_nonneg_right (min_le_left ..) qpos.le).trans_eq (one_mul _)))
  have total : ((d+e : ℕ) : ℝ) ≤ M*q := by dsimp [M];push_cast;nlinarith only [hd,en]
  have room : 4*(M+1) ≤ a*q := by
    apply le_trans _ big
    nlinarith only [mul_nonneg (show 0 ≤ 4*(M+1) by positivity) (Nat.cast_nonneg (α := ℝ) n)]
  have hroom : ((d+f : ℕ) : ℝ) ≤ M*q := by dsimp [M]; push_cast; nlinarith only [hd,hf]
  have h := finite_barrier (n := n) qone mp ep sq.le total hroom sm cap room
  change _ ≤ ((d+e+1 : ℕ) : ℝ)*(e+1 : ℕ)*(2*exp (-σ*q))*(N : ℝ)^(2*e+1) at h
  rw [←order]
  apply h.trans
  have budget : ((d+e+1 : ℕ) : ℝ) ≤ N := by
    have r := mul_le_mul_of_nonneg_right room qpos.le
    have aN := mul_le_mul_of_nonneg_right a1 (show 0 ≤ (N : ℝ) by positivity)
    rw [one_mul] at aN
    have eq : a*q*q=a*N := by rw [←sq];ring
    rw [eq] at r
    push_cast at total ⊢
    nlinarith only [total,r,aN,qone,mul_nonneg mpos.le qpos.le]
  have ee : ((e+1 : ℕ) : ℝ) ≤ N := (Nat.cast_le.mpr (by omega : e+1 ≤ d+e+1)).trans budget
  have factor : ((d+e+1 : ℕ) : ℝ)*(e+1 : ℕ)*(N : ℝ)^(2*e+1)*2 ≤ exp (1+(n : ℝ)*(2*e+3)) := by
    calc _ ≤ ((N : ℝ)*N)*(N : ℝ)^(2*e+1)*2 := by gcongr
         _ = 2*(N : ℝ)^(2*e+3) := by rw [show 2*e+3=(2*e+1)+2 by omega,pow_add];ring
         _ ≤ exp 1*(exp 1)^(n*(2*e+3)) := by
           rw [nn,pow_mul]
           have two : (2 : ℝ) ≤ exp 1 := by simpa only [one_add_one_eq_two] using add_one_le_exp (1 : ℝ)
           exact mul_le_mul two (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) two n) _) (by positivity) (exp_pos _).le
         _ = _ := by rw [←Real.exp_nat_mul,←exp_add];push_cast;ring_nf
  have ne : (n : ℝ)*e ≤ γ*q := by
    exact (mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) ≤ n+1) (Nat.cast_nonneg e)).trans he
  have allowance : γ*q ≤ (σ/8)*q := mul_le_mul_of_nonneg_right (min_le_right ..) qpos.le
  change 16*((n : ℝ)+1) ≤ σ*q at tiny
  have expo : 1+(n : ℝ)*(2*e+3)-σ*q ≤ -(σ/2)*q := by
    nlinarith only [ne,allowance,tiny,Nat.cast_nonneg (α := ℝ) n]
  calc _ = (((d+e+1 : ℕ) : ℝ)*(e+1 : ℕ)*(N : ℝ)^(2*e+1)*2)*exp (-σ*q) := by ring
       _ ≤ exp (1+(n : ℝ)*(2*e+3))*exp (-σ*q) := mul_le_mul_of_nonneg_right factor (exp_pos _).le
       _ = exp (1+(n : ℝ)*(2*e+3)-σ*q) := by rw [←exp_add];congr 1;ring
       _ ≤ _ := exp_le_exp.mpr expo

theorem sparse_edit_probability (C : ℕ) :
    ∃ γ κ : ℝ,0 < γ ∧ 0 < κ ∧ ∀ᶠ n : ℕ in atTop,∀ d e : ℕ,
      (d : ℝ) ≤ C*(sqrt 2)^n → ((n : ℝ)+1)*e ≤ γ*(sqrt 2)^n →
      ((close_masks n d (d+e) e).card : ℝ)/(((2^n-1).choose d : ℕ) : ℝ) ≤
        exp (-κ*(sqrt 2)^n) := by
  obtain ⟨γ,κ,gpos,kpos,all⟩ := table_decay C
  refine ⟨min γ 1,κ,lt_min gpos (by norm_num),kpos,?_⟩
  filter_upwards [all] with n hn
  intro d e hd he
  let q := (sqrt 2)^n
  have qp : 0 ≤ q := by dsimp [q];positivity
  have fit : (e : ℝ) ≤ q := by
    calc _ ≤ ((n : ℝ)+1)*e := by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) e)]
         _ ≤ _ := he
         _ ≤ 1*q := mul_le_mul_of_nonneg_right (min_le_right ..) qp
         _ = q := one_mul _
  have h := hn d e e hd (he.trans (mul_le_mul_of_nonneg_right (min_le_left ..) qp)) fit
  apply le_trans _ h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_close n d (d+e) e)) (by positivity)

end Green51MaskApproximation

#print axioms Green51MaskApproximation.table_decay
#print axioms Green51MaskApproximation.sparse_edit_probability
