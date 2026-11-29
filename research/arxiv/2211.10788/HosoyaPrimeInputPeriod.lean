import HosoyaPrimeInputModuli

/-! A common period contains at most (d+1)deg f joint residues whenever
the coefficients of f do not all vanish at the divisor prime. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Polynomial IndexDivisors

private theorem eval_dvd_iff (f : ℤ[X]) (p n : ℕ) :
    (p:ℤ)∣f.eval (n:ℤ) ↔ (f.map (Int.castRingHom (ZMod p))).eval (n:ZMod p)=0 := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,eval_map]
  change (Int.castRingHom (ZMod p)) (f.eval (n:ℤ)) = 0 ↔ _
  rw [←eval₂_at_apply]
  simp

theorem period_count (f : ℤ[X]) {q : ℕ} (qp : q.Prime) (away : q≠5)
    (nonzero : f.map (Int.castRingHom (ZMod q))≠0) (r d : ℕ) (dp : 0<d) :
    ((jointHits f r d q (modulus q)).card:ℝ) ≤ f.natDegree*((d:ℝ)+1) := by
  classical
  let _ : NeZero q := ⟨qp.ne_zero⟩
  let R := range (f.natDegree+1)
  let g : ℤ[X] := ∑ i∈R,monomial i (f.coeff i % (q:ℤ))
  have coeff (n : ℕ) : g.coeff n=f.coeff n % (q:ℤ) := by
    by_cases mem : n∈R
    · simp [g,coeff_monomial,mem,eq_comm]
    · have z := coeff_eq_zero_of_natDegree_lt (p:=f) (by simpa [R] using mem : f.natDegree<n)
      simp [g,coeff_monomial,mem,z,eq_comm]
  have same : g.map (Int.castRingHom (ZMod q))=f.map (Int.castRingHom (ZMod q)) := by
    ext n
    simp only [coeff_map,coeff,Int.coe_castRingHom]
    exact_mod_cast (ZMod.intCast_mod (f.coeff n) q)
  have gn : g≠0 := by intro zero;apply nonzero;rw [←same,zero,Polynomial.map_zero]
  have deg : g.natDegree≤f.natDegree := natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
    simp [coeff,coeff_eq_zero_of_natDegree_lt hn]
  have lead : g.leadingCoeff.natAbs<q := by
    rw [leadingCoeff,coeff]
    have h := Int.emod_nonneg (f.coeff g.natDegree) (by exact_mod_cast qp.ne_zero : (q:ℤ)≠0)
    exact_mod_cast (show (((f.coeff g.natDegree % (q:ℤ)).natAbs:ℕ):ℤ)<q by
      rw [Int.natCast_natAbs,abs_of_nonneg h];exact Int.emod_lt_of_pos _ (by exact_mod_cast qp.pos))
  have hits : jointHits f r d q (modulus q)=jointHits g r d q (modulus q) := by
    ext n
    simp only [jointHits,mem_filter,eval_dvd_iff,same]
  have weight : (modulus q:ℝ)*rankWeight q=1 := by
    have rp : 0<returnRank q := (returnRank_spec qp).1
    simp only [modulus,rankWeight,Nat.cast_mul]
    field_simp [show (q:ℝ)≠0 by exact_mod_cast qp.ne_zero,show (returnRank q:ℝ)≠0 by positivity]
  rw [hits]
  have h := joint_hits_bound gn qp away lead r d (modulus q) dp
  rw [mul_assoc,weight,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast deg) (by positivity))

#print axioms period_count
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
