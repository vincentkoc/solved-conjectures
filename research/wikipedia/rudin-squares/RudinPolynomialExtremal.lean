import RudinModulusEstimates
import RudinCanonicalWindows

/-! Real square-root scale for the count at all primitive differences other than 24. -/
noncomputable section
open Real
namespace RudinsConjecture.ResidueBounds

theorem original_gap_upper (N q a : ℕ) (hq : 0<q) (ha : a.Coprime q) (exc : q≠24) :
    (Q N q a : ℝ) ≤ (3/2:ℝ)*√N+2*(roots q a).card := by
  let R : ℝ := (roots q a).card
  let S : ℝ := (q*N).sqrt
  have nr : 0≤R := Nat.cast_nonneg _
  have Qpos : (0:ℝ)<q := by exact_mod_cast hq
  have q1 : (1:ℝ)≤q := by exact_mod_cast hq
  have sq : (√(q:ℝ))^2=q := Real.sq_sqrt Qpos.le
  have gap : 15*R^2 ≤ 32*(q:ℝ) := by dsimp [R]; exact_mod_cast coefficient_gap q a hq ha exc
  have ratio : R ≤ (3/2:ℝ)*√q := by
    by_contra! big
    have gt := mul_self_lt_mul_self (by positivity : 0≤(3/2:ℝ)*√q) big
    nlinarith only [gt,gap,sq,Qpos]
  have sqrt_bound : S ≤ √q*√N := by
    rw [←Real.sqrt_mul Qpos.le]
    apply Real.le_sqrt_of_sq_le
    dsimp [S]; exact_mod_cast Nat.sqrt_le' (q*N)
  have floor : (((((q*N).sqrt+1)/q:ℕ):ℝ)) ≤ (S+1)/(q:ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (Nat.cast_div_le : (((((q*N).sqrt+1)/q:ℕ):ℝ)) ≤ (((q*N).sqrt+1:ℕ):ℝ)/(q:ℝ))
  have count : (Q N q a : ℝ) ≤ (((((q*N).sqrt+1)/q:ℕ):ℝ)+1)*R := by
    dsimp [R]; exact_mod_cast original_upper N a hq
  have bound := count.trans (mul_le_mul_of_nonneg_right (add_le_add_left floor 1) nr)
  change _ ≤ (3/2:ℝ)*√N+2*R
  apply bound.trans
  have mixed := mul_le_mul sqrt_bound ratio nr (by positivity)
  have scaled : S*R ≤ (3/2:ℝ)*√N*q := by
    calc
      S*R ≤ (√q*√N)*((3/2:ℝ)*√q) := mixed
      _ = (3/2:ℝ)*√N*q := by linear_combination (3/2:ℝ)*√N*sq
  have term : ((S+1)/(q:ℝ)+1)*R = (S*R+R+q*R)/q := by field_simp
  rw [term]
  apply (div_le_iff₀ Qpos).mpr
  nlinarith only [scaled,mul_le_mul_of_nonneg_right q1 nr]

#print axioms RudinsConjecture.ResidueBounds.original_gap_upper
end RudinsConjecture.ResidueBounds
end

/-! Controlling the endpoint term uniformly when the common difference grows with the cutoff. -/
noncomputable section
namespace RudinsConjecture.ResidueBounds

theorem polynomial_range_fourth (A : ℕ) :
    ∃ C : ℕ, ∀ N q a : ℕ, 0<N → 0<q → q≤N^A → a.Coprime q →
      (roots q a).card^4 ≤ C*N := by
  obtain ⟨D,hD⟩ := roots_subpower (4*(A+1))
  refine ⟨D+1,?_⟩
  intro N q a hN hq range cop
  have le := (hD q a hq cop).trans (Nat.mul_le_mul_left D range)
  have bd : D≤(D+1)^(A+1) := (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
  have bp : N^A ≤ N^(A+1) := Nat.pow_le_pow_right hN (by omega)
  have power := le.trans (Nat.mul_le_mul bd bp)
  rw [pow_mul,←mul_pow] at power
  exact (Nat.pow_le_pow_iff_left (by omega : A+1≠0)).mp power

theorem small_boundary (C k R : ℕ) (hk : 1572864*C+32 ≤ k)
    (b : R^4 ≤ 6*C*(k+1)^2) : 16*R+16 ≤ k := by
  by_contra! bad
  have hlarge : k < 32*R := by omega
  have up : k+1 ≤ 2*k := by omega
  have t := Nat.pow_lt_pow_left hlarge (by decide : 4 ≠ 0)
  have tw := Nat.mul_le_mul_left (6*C) (Nat.pow_le_pow_left up 2)
  have kk : k^4 < (25165824*C)*k^2 := by nlinarith only [t,b,tw]
  have down : k^2 < 25165824*C := by
    have mult : k^2*k^2 < (25165824*C)*k^2 := by simpa only [←pow_add] using kk
    exact Nat.lt_of_mul_lt_mul_right mult
  have large : 16 ≤ k := by omega
  have square := Nat.mul_le_mul large hk
  nlinarith only [square,down]

#print axioms RudinsConjecture.ResidueBounds.polynomial_range_fourth
#print axioms RudinsConjecture.ResidueBounds.small_boundary
end RudinsConjecture.ResidueBounds
end

/-! Any primitive progression of polynomially bounded difference other than 24
eventually contains strictly fewer squares than the original progression 24n+1. -/
noncomputable section
open Real Filter
namespace RudinsConjecture.ResidueBounds

theorem strict_polynomial_competitors (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, 0 < q → a.Coprime q → q ≤ N^A → q≠24 →
      Q N q a < Q N 24 1 := by
  obtain ⟨C,hC⟩ := polynomial_range_fourth A
  let K := 1572864*C+32
  filter_upwards [eventually_ge_atTop (6*K^2)] with N hN
  intro q a hq cop bound exc
  let k := (N/6).sqrt
  have large : K ≤ k := Nat.le_sqrt.mpr (by
    apply (Nat.le_div_iff_mul_le (by decide : 0<6)).mpr
    simpa only [sq,Nat.mul_comm 6] using hN)
  have low : 6*k^2 ≤ N := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0<6)).mp (Nat.sqrt_le' (N/6))
    simpa only [Nat.mul_comm 6,k] using h
  have high : N < 6*(k+1)^2 := by
    have := Nat.lt_succ_sqrt' (N/6)
    change N/6 < (k+1)^2 at this
    omega
  have posN : 0<N := by
    have pos : 0<K := by dsimp [K];omega
    exact (Nat.mul_pos (by decide : 0<6) (pow_pos pos 2)).trans_le hN
  let R := (roots q a).card
  have fourth : R^4 ≤ 6*C*(k+1)^2 := by
    apply (hC N q a posN hq bound cop).trans
    nlinarith only [Nat.mul_le_mul_left C high.le]
  have sm := small_boundary C k R large fourth
  have base := canonical_four N k low
  have up := original_gap_upper N q a hq cop exc
  have height : √(N:ℝ) ≤ (5/2:ℝ)*((k:ℝ)+1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hi : (N:ℝ) < 6*((k:ℝ)+1)^2 := by exact_mod_cast high
    nlinarith only [hi,sq_nonneg ((k:ℝ)+1)]
  have sm' : 16*(R:ℝ)+16 ≤ k := by exact_mod_cast sm
  have k32 : (32:ℝ) ≤ k := by exact_mod_cast (show 32 ≤ k by dsimp [K] at large;omega)
  have upper : (Q N q a:ℝ) < 4*k := by
    change (Q N q a:ℝ) ≤ _+2*(R:ℝ) at up
    linarith only [up,height,sm',k32]
  exact (show Q N q a < 4*k by exact_mod_cast upper).trans_le base

#print axioms RudinsConjecture.ResidueBounds.strict_polynomial_competitors
end RudinsConjecture.ResidueBounds
end

/-! The strong Rudin conjecture for polynomially bounded differences,
and the difference required of any exceptional maximizing progression. -/
noncomputable section
open Filter
namespace RudinsConjecture.ResidueBounds

theorem polynomial_maximum (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ q a : ℕ, IsNontrivial q a → q ≤ N^A →
      Q N q a ≤ Q N 24 1 ∧ (Q N 24 1 ≤ Q N q a → q=24) := by
  filter_upwards [strict_polynomial_competitors A] with N h
  intro q a good range
  by_cases equal : q=24
  · subst q
    exact ⟨difference_twentyfour N a good.2.2.1.symm,fun _ => rfl⟩
  · have lt := h q a good.1 good.2.2.1.symm range equal
    exact ⟨lt.le,fun ge => False.elim (lt.not_ge ge)⟩

private def scores (N : ℕ) : Set ℕ := {m | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a=m}

private theorem bounded_scores (N : ℕ) : BddAbove (scores N) := by
  refine ⟨N,?_⟩
  rintro _ ⟨q,a,_,rfl⟩
  have sub : {i : ℕ | i<N ∧ IsSquare (q*i+a)} ⊆ (Finset.range N : Set ℕ) :=
    fun _ h => Finset.mem_range.mpr h.1
  simpa only [Set.ncard_coe_finset,Finset.card_range] using Set.ncard_le_ncard sub (Finset.range N).finite_toSet

theorem maximizing_difference (A : ℕ) :
    ∀ᶠ N : ℕ in atTop, Q N 24 1 ≠ Qmax N →
      (∃ q a : ℕ, IsNontrivial q a ∧ Q N q a=Qmax N) ∧
      ∀ q a : ℕ, IsNontrivial q a → Q N q a=Qmax N → N^A < q := by
  filter_upwards [polynomial_maximum A] with N opt
  have base : Q N 24 1 ∈ scores N := ⟨24,1,isNontrivial_24_1,rfl⟩
  have bd := bounded_scores N
  have best : Q N 24 1 ≤ Qmax N := le_csSup bd base
  intro mismatch
  refine ⟨Nat.sSup_mem ⟨_,base⟩ bd,?_⟩
  intro q a good eqn
  by_contra! small
  exact mismatch (best.antisymm (eqn ▸ (opt q a good small).1))

-- Compare the source quantifiers and its unbounded supremum directly.
#check (@RudinsConjecture.rudins_conjecture_strong :
  ∀ N : ℕ, 6 ≤ N → Q N 24 1=Qmax N)

#print axioms RudinsConjecture.ResidueBounds.polynomial_maximum
#print axioms RudinsConjecture.ResidueBounds.maximizing_difference
end RudinsConjecture.ResidueBounds
end
