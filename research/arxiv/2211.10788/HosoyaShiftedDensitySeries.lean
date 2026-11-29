import HosoyaShiftedLocalResidues
import HosoyaShiftedPrimeBands

/-! A summable majorant for all shifts of the local prime densities. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Filter Topology Polynomial PolynomialEscape PolynomialEscape.PrimeInputs
noncomputable section

def densityBound (d q : ℕ) : ℝ :=
  if q.Prime then (if q=5 then (modulus q:ℝ) else (d:ℝ)+1)/(modulus q).totient else 0

theorem local_nonneg (c r d q : ℕ) : 0≤localDensity c r d q := by
  unfold localDensity
  split <;> positivity

theorem bound_nonneg (d q : ℕ) : 0≤densityBound d q := by
  unfold densityBound
  split
  · split <;> positivity
  · rfl

theorem local_le_bound (c r d q : ℕ) (dp : 0<d) :
    localDensity c r d q≤densityBound d q := by
  unfold localDensity densityBound
  split <;> rename_i qp
  · let A := hitResidues c r d q
    have sub := card_le_card (filter_subset (fun a => a.Coprime (modulus q)) A)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (Nat.cast_le.mpr sub).trans
    split
    · exact_mod_cast (show A.card≤ modulus q from (card_le_card (filter_subset ..)).trans_eq (card_range _))
    · rename_i away
      let _ : Fact q.Prime := ⟨qp⟩
      let f := shiftPolynomial c
      have eq : A=jointHits f (r+d*c) d q (modulus q) := by
        ext n
        simp only [A,hitResidues,mem_filter,hit,jointHits,f,shiftPolynomial,eval_add,eval_X,eval_C,
          ←Nat.cast_add,Int.natCast_dvd_natCast,show r+d*(n+c)=(r+d*c)+d*n by ring]
      rw [eq]
      have cnt := period_count f qp away (by
        simpa only [f,shiftPolynomial,Polynomial.map_add,map_X,map_C] using
          (X_add_C_ne_zero ((Int.castRingHom (ZMod q)) (c:ℤ)))) (r+d*c) d dp
      simpa only [f,shiftPolynomial,natDegree_X_add_C,Nat.cast_one,one_mul] using cnt
  · exact le_rfl

theorem summable_bound (d : ℕ) : Summable (densityBound d) := by
  obtain ⟨K,hK,high⟩ := (reciprocal_totient_tail.and (eventually_ge_atTop 6)).exists
  let N := K^2
  have big : 5<N := by dsimp [N];nlinarith
  apply summable_of_sum_le (c:=(∑ q∈range N,densityBound d q)+((d:ℝ)+1)*rankTail K) (bound_nonneg d)
  intro S
  let A := S.filter fun q => N≤q ∧ q.Prime
  have sp (q : ℕ) (h : q∈A) : q.Prime ∧ K^2≤q := ⟨(mem_filter.mp h).2.2,(mem_filter.mp h).2.1⟩
  have loc (q : ℕ) (h : q∈A) : densityBound d q=((d:ℝ)+1)*(1/((modulus q).totient:ℝ)) := by
    simp [densityBound,(sp q h).1,show q≠5 by have := (sp q h).2;omega,div_eq_mul_inv]
  calc
    _ = (∑ q∈S.filter (·<N),densityBound d q)+∑ q∈S.filter (fun q => ¬q<N),densityBound d q :=
      (sum_filter_add_sum_filter_not ..).symm
    _ ≤ (∑ q∈range N,densityBound d q)+∑ q∈A,densityBound d q := by
      apply add_le_add
      · exact sum_le_sum_of_subset_of_nonneg (fun q h => mem_range.mpr (mem_filter.mp h).2) (fun q _ _ => bound_nonneg d q)
      · apply le_of_eq
        apply sum_subset_zero_on_sdiff (fun q h => mem_filter.mpr ⟨(mem_filter.mp h).1,by have := (sp q h).2;omega⟩) _ (fun _ _ => rfl) |>.symm
        intro q h
        obtain ⟨mem,non⟩ := mem_sdiff.mp h
        have np : ¬q.Prime := fun pr => non (mem_filter.mpr ⟨(mem_filter.mp mem).1,by have := (mem_filter.mp mem).2;omega,pr⟩)
        simp [densityBound,np]
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [sum_congr rfl loc,←mul_sum]
      exact mul_le_mul_of_nonneg_left (hK A sp) (by positivity)

theorem summable_local (c r d : ℕ) (dp : 0<d) : Summable (localDensity c r d) :=
  (summable_bound d).of_nonneg_of_le (local_nonneg c r d) (local_le_bound c r d · dp)

def meanDensity (c r d : ℕ) : ℝ := ∑' q,localDensity c r d q

theorem model_tail (c r d B : ℕ) (dp : 0<d) :
    |meanDensity c r d-∑ q∈range B,localDensity c r d q| ≤
      (∑' q,densityBound d q)-∑ q∈range B,densityBound d q := by
  have series :=  summable_local c r d dp
  have major := summable_bound d
  rw [meanDensity,←series.sum_add_tsum_nat_add B,←major.sum_add_tsum_nat_add B,
    add_sub_cancel_left,add_sub_cancel_left,abs_of_nonneg (tsum_nonneg fun _ => local_nonneg ..)]
  exact ((summable_nat_add_iff B).mpr series).tsum_le_tsum (fun k => local_le_bound c r d (k+B) dp)
    ((summable_nat_add_iff B).mpr major)

#print axioms summable_local
#print axioms model_tail
end
end Arxiv.«2211.10788».ShiftedPrimeTails
