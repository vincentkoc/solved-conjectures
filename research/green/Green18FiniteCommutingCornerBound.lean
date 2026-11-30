import Green18GridPrimeSieve
import Green18DispersedEvaluations
import Green18LiteralCornerCount

/-! # A finite naive-corner estimate using the commuting probability -/

namespace Green18FiniteCommutingCornerBound

open Finset Fintype Green18CentralizerAverages Green18FiniteIndicatorMeans
open Green18PositiveCornerAverage Green18TranslatedCornerFibres Green18LiteralCornerCount
open Green18CommutingGridMaps Green18PrimitiveMapFibre Green18GridPrimeSieve

theorem finite (l : ℕ) {η : ℝ} (hη : 0<η) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) {z : ℝ} (hz : 0≤z) (hz' : z+1/2^l ≤ coefficient η * (mass A-η)) :
    (commProb G : ℝ)^((l+2).choose 2) * z * (card G:ℝ)^3 ≤
      (Green18.numNaiveCorners A:ℝ) + A.card := by
  classical
  let D := Grid (card G) (l+2)
  let X := Maps G (l+2)
  let : Finite X := Finite.of_injective (fun f : X => (f : D → Additive G)) DFunLike.coe_injective
  let : Fintype X := Fintype.ofFinite X
  let bad := exceptional (card G) (l+1)
  let n : ℝ := card G
  let κ : ℝ := (commProb G : ℝ)^((l+2).choose 2)
  have npos : 0<n := by dsimp [n]; positivity
  have size : (card D:ℝ)=n^(l+2) := by
    simp [D,Grid,n]
  have sparse : (bad.card:ℝ)/(card D:ℝ) ≤ 1/2^l := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,size]
    exact uniform l
  have lo : (card X:ℝ) * z ≤ n^(l+1) * ∑ g, frequency A g := by
    have hh := Green18DispersedEvaluations.aggregate
      (fun (f : X) (d : D) => (f d).toMul) (frequency A) (frequency_bounds A) bad ((card G)^(l+1))
      (fun f => transfer f A hη) (by
        intro d hd g
        have hp : Primitive d := by simpa [bad,exceptional] using hd
        exact fibre_le hp (Additive.ofMul g))
    push_cast at hh
    apply le_trans _ hh
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have maps : κ*n^(l+2) ≤ card X := by
    have h := Green18CommutingTupleDensity.lower (l+2) G
    have h' := (le_div_iff₀ (pow_pos npos _)).mp h
    apply h'.trans
    exact_mod_cast (Nat.card_le_card_of_injective _ (encode_injective (G := G) (r := l+2))).trans_eq
      (Nat.card_eq_fintype_card (α := X))
  have hh := (mul_le_mul_of_nonneg_right maps hz).trans lo
  have norm : κ*z*n ≤ ∑ g, frequency A g := by
    apply le_of_mul_le_mul_left (a := n^(l+1)) _ (pow_pos npos _)
    convert hh using 1
    ring
  rw [← frequency_eq A]
  exact (show κ*z*n^3 = (κ*z*n)*n^2 by ring).le.trans
    (mul_le_mul_of_nonneg_right norm (sq_nonneg _))

end Green18FiniteCommutingCornerBound

#print axioms Green18FiniteCommutingCornerBound.finite
