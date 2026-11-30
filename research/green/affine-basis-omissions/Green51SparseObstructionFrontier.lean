import Green51AllRankShellBudgets
import Green51SubquadraticSumsetComplement

/-! # The missing-direction budget at the codimension-two transition -/

open scoped Pointwise

open Finset Filter Real Module Green53ParityThreshold Green51TopLayers Green50Sharp Green51Hyperplane
open scoped Classical Topology Pointwise
namespace Green51ShellCompletions

theorem fixed_density {c : ℝ} (lower : 1 / √(2 * π) < c) :
    ∀ᶠ n : ℕ in atTop,∃ A : Finset (𝔽₂ n),1 / 2 - c / √(n : ℝ) ≤ (A.dens : ℝ) ∧
      A + A = Green50Sharp.ball n (n - 2) := by
  let a : ℝ := 1 / √(2 * π)
  let η := (c - a) / 3
  have ep : 0 < η := by dsimp [η,a];linarith
  have small := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  have rise : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (9 : ℕ),rise.eventually_ge_atTop ((a / η)^2 + 1),
      small.eventually_lt_const (by linarith : 0 < η/3)] with n big far tail
  obtain ⟨A,full,near⟩ := all_ranks n big
  refine ⟨A,le_trans ?_ near,full⟩
  let k := n / 2
  have dim : n ≤ 2*k+1 := by dsimp [k];omega
  have dr : (n : ℝ) ≤ 2*(k : ℝ)+1 := by exact_mod_cast dim
  have comp := even_layer_strict k
  change √(2*(k : ℝ)) * halfLayer k < a at comp
  have hpos := (halfLayer_pos k).le
  have sq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2*k)
  have rt := Real.sqrt_nonneg (2*(k : ℝ))
  have ns := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)
  change (a / η)^2 + 1 ≤ n at far
  have large : a / η ≤ √(2*(k : ℝ)) := by nlinarith [sq_nonneg (√(2*(k : ℝ)) - a/η)]
  have hle : halfLayer k ≤ η := by
    by_contra! h
    have b := (div_le_iff₀ ep).mp large
    nlinarith [mul_le_mul_of_nonneg_left h.le rt]
  have shifted : √(n : ℝ) ≤ √(2*(k : ℝ))+1 := by
    nlinarith [Real.sqrt_nonneg (n : ℝ),sq_nonneg (√(n : ℝ) - (√(2*(k : ℝ))+1))]
  have layer := mul_le_mul_of_nonneg_right shifted hpos
  have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have nr : √(n : ℝ) ≤ n := by
    have one : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr one),sq_nonneg (√(n:ℝ) - n)]
  have err : √(n : ℝ) * (3*n/2^n) ≤ 3*((n:ℝ)^2/2^n) := by
    apply (le_trans (mul_le_mul_of_nonneg_right nr (by positivity)))
    exact le_of_eq (by ring)
  change (n : ℝ)^2/2^n < η/3 at tail
  have loss : halfLayer k + 3*n/2^n ≤ c/√(n : ℝ) := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    rw [add_mul,mul_comm (halfLayer k),mul_comm (3*(n:ℝ)/2^n)]
    have lbound : √(n:ℝ)*halfLayer k ≤ a + η := by nlinarith only [layer,comp,hle]
    have ebound : √(n:ℝ)*(3*n/2^n) ≤ η := err.trans (by linarith)
    dsimp only [η] at lbound ebound ep
    linarith
  change 1/2-c/√(n:ℝ) ≤ 1/2-halfLayer k - 3*n/2^n
  linarith

theorem sparse_frontier {c : ℝ} (lower : 1 / √(2 * π) < c) (upper : 2*π*c^2 < 2) :
    ∃ K : ℕ,0 < K ∧ ∀ᶠ n : ℕ in atTop,∀ M : ℕ,n+1 ≤ M → M*K < n^2 →
      IsLeast {d : ℕ | ∃ A : Finset (𝔽₂ n),1/2-c/√(n : ℝ) ≤ (A.dens : ℝ) ∧
        (A+A)ᶜ.card ≤ M ∧ maxCosetDim F (𝔽₂ n) ↑(A+A) = d} (n-2) := by
  have cp : 0 < c := lt_trans (by positivity) lower
  obtain ⟨K,pos,law⟩ := Green51SparseDirections.fixed_k 2 (by decide) cp upper
  refine ⟨K^2,by positivity,?_⟩
  filter_upwards [fixed_density lower,law,eventually_ge_atTop (2 : ℕ)] with n ex low big
  intro M enough budget
  constructor
  · obtain ⟨A,dense,full⟩ := ex
    exact ⟨A,dense,by rwa [full,shell_count _ big],by rw [full,Green51TopLayers.ball_dimension,min_eq_right (Nat.sub_le ..)]⟩
  · rintro d ⟨A,dense,card,rfl⟩
    rcases low A dense with ⟨f,sub⟩ | many
    · have eq := f.finrank_range_add_finrank_ker
      have r : finrank F f.range ≤ 2 := (Submodule.finrank_le f.range).trans_eq (by simp)
      rw [show finrank F (𝔽₂ n) = n by simp [𝔽₂,𝔽]] at eq
      apply (show n-2 ≤ finrank F f.ker by omega).trans
      apply le_csSup
      · refine ⟨n,?_⟩
        rintro _ ⟨P,_,rfl⟩
        simpa [𝔽₂,𝔽] using Submodule.finrank_le P.direction
      · exact ⟨f.ker.toAffineSubspace,fun x hx => sub x hx,by rw [Submodule.toAffineSubspace_direction]⟩
    · exact False.elim (budget.not_ge (many.trans (Nat.mul_le_mul_right _ card)))

end Green51ShellCompletions

#print axioms Green51ShellCompletions.fixed_density
#print axioms Green51ShellCompletions.sparse_frontier
