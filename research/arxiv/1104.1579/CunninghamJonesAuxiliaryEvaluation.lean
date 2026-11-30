import CunninghamJonesIntegralSeparation
import CunninghamJonesSimpleRootLists
import CunninghamJonesInteriorCircle

/-! Evaluation bound for monic integral polynomials with simple roots in an annulus. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial Finset
open scoped Polynomial

theorem auxiliary_row_evaluation {A : ℤ[X]} (ha : A.Monic) {d k : ℕ} (hk : 0 < k)
    {z : Fin d → ℂ} (inj : Function.Injective z)
    (roots : (A.map (Int.castRingHom ℂ)).roots = univ.val.map z)
    {R : Fin d → ℝ} (r : ∀ i, 1 ≤ R i) (lo : ∀ i, 1 ≤ ‖z i‖) (up : ∀ i, ‖z i‖ ≤ R i) :
    ((A.eval (-2)).natAbs : ℝ)^k ≤
      2^((k+1)*d)*4^(k*k)*((d+k).factorial:ℝ)*(∏ i,R i)^(d+k) := by
  classical
  obtain ⟨u,ui,ur,un,ue⟩ := auxiliary_roots hk
  let y := interior ∘ u
  have sz := integer_separation ha z inj roots
  have su := integer_separation (show (X^k-1:ℤ[X]).Monic by simpa using monic_X_pow_sub_C (1:ℤ) hk.ne') u ui ur
  have sy : 1 ≤ (4:ℝ)^(k*k)*separation y := su.trans (interior_separation u)
  have both : 1 ≤ (4:ℝ)^(k*k)*(separation z*separation y) := by
    have h := mul_le_mul_of_nonneg_right sz (le_trans zero_le_one sy)
    rw [one_mul] at h
    simpa only [mul_left_comm,mul_assoc] using sy.trans h
  let B := ∏ i : Fin d, ∏ l : Fin k, ‖y l-z i‖
  have bn : 0 ≤ B := prod_nonneg (fun i _ => prod_nonneg (fun l _ => norm_nonneg _))
  have det := appended_row_bound z y r up (fun l => by
    have h := norm_add_le (-1/2:ℂ) (u l/4)
    simp only [norm_div,un] at h
    norm_num at h
    change ‖(-1/2:ℂ)+u l/4‖ ≤ 1
    linarith)
  have bup : B ≤ (4:ℝ)^(k*k)*(((d+k).factorial:ℝ)*(∏ i,R i)^(d+k)) := by
    calc
      B = 1*B := (one_mul _).symm
      _ ≤ ((4:ℝ)^(k*k)*(separation z*separation y))*B := mul_le_mul_of_nonneg_right both bn
      _ = (4:ℝ)^(k*k)*(separation z*separation y*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left det (by positivity)
  have ev := product_evaluation (ha.map (Int.castRingHom ℂ)) roots (-2:ℂ)
  have at2 : (A.map (Int.castRingHom ℂ)).eval (-2) = ((A.eval (-2):ℤ):ℂ) := by
    simpa only [map_neg,map_ofNat,Int.coe_castRingHom] using
      (eval_map_apply (p:=A) (f:=Int.castRingHom ℂ) (-2:ℤ))
  have prodn : ((A.eval (-2)).natAbs:ℝ) = ∏ i : Fin d, ‖(-2:ℂ)-z i‖ := by
    rw [←norm_prod,←ev,at2,Complex.norm_intCast]
    simp
  rw [prodn,←prod_pow]
  calc
    _ ≤ ∏ i : Fin d, 2^(k+1)*(∏ l : Fin k, ‖y l-z i‖) := prod_le_prod
      (fun _ _ => by positivity) (fun i _ => auxiliary_cross hk ue (lo i))
    _ = (2:ℝ)^((k+1)*d)*B := by simp [B,prod_mul_distrib,←pow_mul]
    _ ≤ (2:ℝ)^((k+1)*d)*((4:ℝ)^(k*k)*(((d+k).factorial:ℝ)*(∏ i,R i)^(d+k))) :=
      mul_le_mul_of_nonneg_left bup (by positivity)
    _ = _ := by ring

theorem auxiliary_evaluation {A : ℤ[X]} (ha : A.Monic) {d k : ℕ} (hk : 0 < k)
    {z : Fin d → ℂ} (inj : Function.Injective z)
    (roots : (A.map (Int.castRingHom ℂ)).roots = univ.val.map z)
    {R : ℝ} (r : 1 ≤ R) (lo : ∀ i, 1 ≤ ‖z i‖) (up : ∀ i, ‖z i‖ ≤ R) :
    ((A.eval (-2)).natAbs : ℝ)^k ≤
      2^((k+1)*d)*4^(k*k)*((d+k).factorial:ℝ)*R^((d+k)*d) := by
  simpa [←pow_mul,mul_comm d (d+k)] using
    (auxiliary_row_evaluation ha hk inj roots (R:=fun _ => R) (fun _ => r) lo up)

#print axioms auxiliary_row_evaluation
#print axioms auxiliary_evaluation
end CunninghamChain.JonesDiscriminant
