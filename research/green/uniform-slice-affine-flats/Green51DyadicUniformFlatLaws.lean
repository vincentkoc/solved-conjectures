import Green51UniformSliceFlatFloor
import Green51DyadicFlatErrorScale

/-! # A joint bound in the even and odd dimensions of the uniform slice model -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles
namespace Green51UniformSliceFlatLaw
open scoped Classical Pointwise

noncomputable def flat_failures (n s : ℕ) := large_inputs n s ∪ low_inputs n s
noncomputable def failure_fraction (n s : ℕ) : ℝ := ((flat_failures n s).card:ℝ)/((2^n).choose s:ℝ)

theorem dyadic_floor (j : ℕ) : ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ᶠ k : ℕ in atTop,
    ((low_inputs (2*k+j) (2^(k+j))).card:ℝ)/((2^(2*k+j)).choose (2^(k+j)):ℝ) ≤
      C*exp (-a*(2:ℝ)^k) := by
  have gd : Tendsto (fun k : ℕ => 2*k+j) atTop atTop :=
    tendsto_atTop_mono (fun k => show k≤2*k+j by omega) tendsto_id
  have gs : Tendsto (fun k : ℕ => 2^(k+j)) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.pow_le_pow_right (by decide : 0<2) (by omega : k≤k+j))
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<2))
  have room (k : ℕ) : 2^(k+j) ≤ 2^(2*k+j) := Nat.pow_le_pow_right (by decide) (by omega)
  let lam : ℝ := 2^j/2
  have pos : 1/2 ≤ lam := by dsimp [lam];gcongr;exact one_le_pow₀ (by norm_num)
  have zero (k : ℕ) : ((2^(k+j):ℕ):ℝ)^2/(2*(2:ℝ)^(2*k+j))=lam := by
    dsimp [lam];push_cast;rw [pow_add,pow_add,show 2*k=k*2 by omega,pow_mul];field_simp <;> ring
  obtain ⟨a,C,ap,cp,tail⟩ := floor_rate _ _ gd gs (Eventually.of_forall room) pos (tendsto_const_nhds.congr fun k => (zero k).symm)
  refine ⟨a,C,ap,cp,?_⟩
  filter_upwards [tail] with k h
  have ratio : ((2:ℝ)^(2*k+j))/((2^(k+j):ℕ):ℝ) = 2^k := by
    push_cast;rw [show 2*k+j=k+(k+j) by omega,pow_add (2:ℝ) k (k+j),mul_div_cancel_right₀ _ (by positivity)]
  rw [ratio] at h
  exact h

theorem dyadic_joint (j : ℕ) (bit : j ≤ 1) : ∀ᶠ k : ℕ in atTop,
    failure_fraction (2*k+j) (2^(k+j)) ≤
      2*((2:ℝ)^((2*k+j)*(slice_cut (2*k+j)/8)+k))⁻¹ := by
  obtain ⟨a,C,ap,cp,tail⟩ := dyadic_floor j
  filter_upwards [tail,exponential_vs_quadratic ap cp,eventually_ge_atTop (2^40)] with k low expk kh
  let n := 2*k+j
  let s := 2^(k+j)
  let d := n*(slice_cut n/8)+k
  have scale : (2:ℝ)^(2*k+j)>0 := by positivity
  have mass : 2^n=2^k*s := by dsimp [n,s];rw [←pow_add];congr 1;omega
  have high := fixed_slice_rare (n:=n) (m:=k) (s:=s) (by dsimp [n];omega) (by dsimp [n];omega) (by dsimp [n];omega) mass
  have low' : ((low_inputs n s).card:ℝ)/((2^n).choose s:ℝ) ≤ ((2:ℝ)^d)⁻¹ :=
    (low.trans expk).trans (inv_anti₀ (by positivity) (Green51RectangularGraphFlats.exp_le (flat_exponent_budget (by omega) bit)))
  have size := card_union_le (large_inputs n s) (low_inputs n s)
  change failure_fraction n s ≤ 2*((2:ℝ)^d)⁻¹
  unfold failure_fraction flat_failures
  calc _ ≤ (((large_inputs n s).card:ℝ)+(low_inputs n s).card)/((2^n).choose s:ℝ) :=
           div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)
       _ = _ := add_div ..
       _ ≤ _ := by linarith only [high,low']

end Green51UniformSliceFlatLaw

#print axioms Green51UniformSliceFlatLaw.flat_failures
#print axioms Green51UniformSliceFlatLaw.failure_fraction
#print axioms Green51UniformSliceFlatLaw.dyadic_floor
#print axioms Green51UniformSliceFlatLaw.dyadic_joint
