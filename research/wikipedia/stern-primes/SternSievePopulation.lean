import SternSieveBlocks

/-! # An explicit count of surviving square parameters on a prescribed scale -/

open Finset CunninghamChain.BrunBlocks
namespace SternPrime.QuadraticSieve

theorem sieve_mem {q N J t : ℕ} : t ∈ sifted q N J ↔ t<N ∧
    ∀ p : ℕ, p.Prime → 4<p → p≤level 4 J → (t:ZMod p) ∉ roots q p := by
  classical
  simp only [sifted,mem_filter,mem_range,card_eq_zero]
  constructor
  · rintro ⟨ht,clear⟩
    refine ⟨ht,fun p hp hlo hhi mem => ?_⟩
    obtain ⟨i,hi⟩ := band_cover hp hlo hhi
    have hh : p ∈ hits (band 4 i.val) (roots q) t := mem_filter.mpr ⟨hi,mem⟩
    rw [clear i] at hh; exact notMem_empty p hh
  · rintro ⟨ht,clear⟩
    refine ⟨ht,fun i => filter_eq_empty_iff.mpr ?_⟩
    intro p hp
    obtain ⟨pr,lo,hi⟩ := mem_band.mp hp
    have lb : 4 ≤ level 4 i.val := (level_mono (H:=4) (by decide)) (Nat.zero_le i.val)
    exact clear p pr (lb.trans_lt lo)
      (hi.trans ((level_mono (H:=4) (by decide)) (Nat.succ_le_of_lt i.isLt)))

theorem mass_floor (q J : ℕ) :
    (1:ℝ)/(2^J:ℝ)^72 ≤ ∏ i : Fin J, localMass q i := by
  have h := Real.exp_le_exp.mpr (by norm_num : (16:ℝ)≤24*2)
  have exp := h.trans (sufficient_depth 2)
  have inv := one_div_le_one_div_of_le (Real.exp_pos _) exp
  rw [one_div (Real.exp _),← Real.exp_neg] at inv
  have each (i : Fin J) : (1:ℝ)/2^72 ≤ localMass q i := inv.trans (band_inputs q i.val 0).2.2.2
  have b := prod_le_prod (s:=(univ:Finset (Fin J))) (fun i _ => (by positivity : (0:ℝ)≤1/2^72))
    (fun i _ => each i)
  simpa only [prod_const,card_univ,Fintype.card_fin,div_pow,one_pow,← pow_mul,
    Nat.mul_comm 72 J] using b

theorem scale_bounds (J : ℕ) : 2^J ≤ level 4 J ∧ J+1 ≤ level 4 J ∧ 4≤level 4 J := by
  have b : 2^J ≤ level 4 J := (Nat.lt_two_pow_self (n:=2^J)).le.trans (Nat.pow_le_pow_left (by decide : 2≤4) _)
  exact ⟨b,Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n:=J)).trans_le b),
    (level_mono (H:=4) (by decide)) (Nat.zero_le J)⟩

theorem error_budget (N J : ℕ) (hN : (level 4 J)^1024 ≤ N) :
    4*(2^J)^72*((J+1)*(level 4 J)^604+1) ≤ N := by
  let Z := level 4 J
  obtain ⟨hj,hj',hz⟩ := scale_bounds J
  have zpos : 1 ≤ Z := by change 1≤level 4 J; omega
  have err : (J+1)*Z^604 + 1 ≤ 2*Z^605 := by
    have c := Nat.mul_le_mul_right (Z^604) hj'
    change (J+1)*Z^604 ≤ Z*Z^604 at c
    have one := Nat.one_le_pow 605 Z zpos
    rw [show Z^605=Z*Z^604 by ring] at one ⊢
    omega
  have a := Nat.pow_le_pow_left hj 72
  have t := Nat.mul_le_mul (Nat.mul_le_mul_left 4 a) err
  have eight : 8≤Z^2 := (by norm_num : 8≤4^2).trans (Nat.pow_le_pow_left hz 2)
  have c := Nat.mul_le_mul_right (Z^677) eight
  calc
    _ ≤ (4*Z^72)*(2*Z^605) := t
    _ = 8*Z^677 := by ring
    _ ≤ Z^679 := by convert c using 1 <;> ring
    _ ≤ Z^1024 := Nat.pow_le_pow_right zpos (by decide)
    _ ≤ N := hN

theorem coarse_count (q N J : ℕ) (hN : (level 4 J)^1024 ≤ N) :
    (N:ℝ) ≤ 4*(2^J:ℝ)^72*((sifted q N J).card-1:ℝ) := by
  let Z := level 4 J
  let A : ℝ := (2^J:ℝ)^72
  have ar : 0<A := by dsimp [A]; positivity
  have absorb := error_budget N J hN
  have b := finite_sieve q N J
  have m := mass_floor q J
  have h : (N:ℝ)*(1/A/2) ≤ (sifted q N J).card + ((J:ℝ)+1)*(Z:ℝ)^604 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m (by norm_num)) (Nat.cast_nonneg N)).trans b
  have scaled := mul_le_mul_of_nonneg_left h (by positivity : 0≤2*A)
  have eq : 2*A*((N:ℝ)*(1/A/2))=N := by field_simp
  rw [eq] at scaled
  have e : 4*A*(((J:ℝ)+1)*(Z:ℝ)^604+1) ≤ N := by dsimp only [A]; exact_mod_cast absorb
  change (N:ℝ) ≤ 4*A*((sifted q N J).card-1:ℝ)
  linarith only [scaled,e]

theorem mass_count (q N J : ℕ) (hN : (level 4 J)^1024 ≤ N) :
    (N:ℝ)*(∏ i : Fin J, localMass q i) ≤ 4*((sifted q N J).card-1:ℝ) := by
  let A : ℝ := (2^J:ℝ)^72
  let E : ℝ := ((J:ℝ)+1)*(level 4 J:ℝ)^604
  have ar : 0<4*A := by dsimp [A]; positivity
  have budget : 4*A*(E+1) ≤ N := by
    dsimp only [A,E]
    exact_mod_cast error_budget N J hN
  have coarse := coarse_count q N J hN
  have e : E+1 ≤ (sifted q N J).card-1 := (le_of_mul_le_mul_left (budget.trans coarse) ar)
  have b := finite_sieve q N J
  change (N:ℝ)*((∏ i : Fin J, localMass q i)/2) ≤ (sifted q N J).card + E at b
  linarith only [b,e]

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.sieve_mem
#print axioms SternPrime.QuadraticSieve.mass_floor
#print axioms SternPrime.QuadraticSieve.scale_bounds
#print axioms SternPrime.QuadraticSieve.coarse_count

#print axioms SternPrime.QuadraticSieve.error_budget
#print axioms SternPrime.QuadraticSieve.mass_count
