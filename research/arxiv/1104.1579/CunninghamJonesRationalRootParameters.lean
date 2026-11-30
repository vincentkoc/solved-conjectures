import CunninghamJonesRootPacking

/-! A uniform count of all parameter-degree exceptions to the rational-root classification. -/
namespace CunninghamChain.JonesRootLifts
open Finset Filter Real Polynomial
open scoped Topology Classical

noncomputable def exceptionalParameters (T : ℕ) := (pairs T).image Prod.fst

theorem classified {t T : ℕ} (ht : 3≤t) (odd : Odd t) (le : t≤T)
    (outside : t∉exceptionalParameters T) {j : ℕ} (hj : 2≤j) (x : ℚ) :
    ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)).IsRoot x ↔
      x= -2 ∧ j=t := by
  by_cases eq : j=t
  · exact jones_rational_root_iff t j ht odd (by omega) (by nlinarith only [eq,Nat.zero_le (j*j)]) x
  · constructor
    · intro root
      exact (outside (mem_image.mpr ⟨(t,j),mem_pairs.mpr ⟨le,⟨ht,odd,hj,eq,⟨x,root⟩⟩⟩,rfl⟩)).elim
    · exact fun h => (eq h.2).elim

theorem count_real (T : ℕ) : ((pairs T).card:ℝ) ≤
    3*((8*(bits T:ℝ)*T)^(1/3:ℝ)+2) := by
  let A : ℝ := 8*(bits T:ℝ)*T
  let c := A^(1/3:ℝ)
  have pos : 0≤A := by dsimp [A];positivity
  have cube : c^3=A := by
    dsimp [c]
    rw [←Real.rpow_natCast,←Real.rpow_mul pos]
    norm_num
  have ceil := Nat.le_ceil c
  have realBound : A≤(⌈c⌉₊:ℝ)^3 := cube ▸ pow_le_pow_left₀ (Real.rpow_nonneg pos _) ceil 3
  dsimp only [A] at realBound
  have integral : 8*bits T*T≤⌈c⌉₊^3 := by exact_mod_cast realBound
  have count : ((pairs T).card:ℝ)≤3*((⌈c⌉₊:ℝ)+1) := by exact_mod_cast pair_count integral
  have upper := Nat.ceil_lt_add_one (Real.rpow_nonneg pos (1/3:ℝ))
  change ((pairs T).card:ℝ)≤3*(c+2)
  linarith only [upper,count]

theorem normalized_bound {T : ℕ} (positive : 0<T) : ((pairs T).card:ℝ)/T ≤
    24*(T:ℝ)^(-(1/3):ℝ) := by
  have one : (1:ℝ)≤T := by exact_mod_cast positive
  have tp : (0:ℝ)<T := by exact_mod_cast positive
  have bit : bits T≤25*T := by
    have z := Nat.log_le_self 2 (scale T)
    dsimp [bits,scale] at *
    omega
  have b : (8:ℝ)*bits T*T≤(6:ℝ)^3*(T:ℝ)^2 := by
    have bit' : (bits T:ℝ)≤25*T := by exact_mod_cast bit
    nlinarith only [mul_le_mul_of_nonneg_right bit' tp.le,sq_nonneg (T:ℝ)]
  have large := Real.rpow_le_rpow (by positivity) b (by norm_num : (0:ℝ)≤1/3)
  have cubert : ((6:ℝ)^3)^(1/3:ℝ)=6 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤6)]
    norm_num
  rw [Real.mul_rpow (by norm_num : 0≤(6:ℝ)^3) (by positivity : 0≤(T:ℝ)^2),cubert,←Real.rpow_natCast (T:ℝ) 2,
    ←Real.rpow_mul tp.le] at large
  norm_num at large
  have ones : 1≤(T:ℝ)^(2/3:ℝ) := Real.one_le_rpow one (by norm_num)
  have bound := count_real T
  have eq : (T:ℝ)^(-(1/3):ℝ)*T=(T:ℝ)^(2/3:ℝ) := by
    conv_lhs => right;rw [←Real.rpow_one (T:ℝ)]
    rw [←Real.rpow_add tp];norm_num
  rw [div_le_iff₀ tp,mul_assoc,eq]
  linarith only [bound,large,ones]

theorem exceptional_density_zero :
    Tendsto (fun T : ℕ => ((exceptionalParameters T).card:ℝ)/T) atTop (𝓝 0) := by
  have decay := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  have target : Tendsto (fun T : ℕ => 24*(T:ℝ)^(-(1/3):ℝ)) atTop (𝓝 0) := by
    simpa using decay.const_mul 24
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ target
  filter_upwards [eventually_ge_atTop 1] with T ht
  have card : ((exceptionalParameters T).card:ℝ)≤(pairs T).card := by
    exact_mod_cast (Finset.card_image_le : (exceptionalParameters T).card≤(pairs T).card)
  exact (div_le_div_of_nonneg_right card (Nat.cast_nonneg T)).trans (normalized_bound ht)

#print axioms classified
#print axioms count_real
#print axioms exceptional_density_zero
end CunninghamChain.JonesRootLifts
