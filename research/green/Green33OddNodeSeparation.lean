import Green33WeightedSquareCurvature
import Green33AlgebraicSquareSeparation

/-! A block of translated samples cannot all be near the integer lattice
at the critical inverse-square-root scale. -/
namespace Green33PolynomialCurvature
open Polynomial Finset Filter Green33SquareRootSieve
open scoped Topology Classical

private theorem weighted_error (S:Finset ℕ) (w:ℕ→ℤ) (zero:∑ i∈S,w i=0) (f:ℕ→ℝ)
    (T U:ℂ) (s δ:ℝ) (sn:0≤s)
    (hit:∀ i∈S,∃ z:ℤ,s*‖(z:ℂ)-(f i:ℂ)*T-U‖≤δ) :
    ∃ z:ℤ,s*‖(z:ℂ)-((∑ i∈S,(w i:ℝ)*f i:ℝ):ℂ)*T‖≤(∑ i∈S,‖(w i:ℂ)‖)*δ := by
  let z (i:ℕ):ℤ:=if hi:i∈S then (hit i hi).choose else 0
  have near (i:ℕ) (hi:i∈S):s*‖(z i:ℂ)-(f i:ℂ)*T-U‖≤δ:=by simpa only [z,dif_pos hi] using (hit i hi).choose_spec
  refine ⟨∑ i∈S,w i*z i,?_⟩
  have rest:(∑ i∈S,(w i:ℂ))=0:=by exact_mod_cast zero
  have rel:((∑ i∈S,w i*z i:ℤ):ℂ)-((∑ i∈S,(w i:ℝ)*f i:ℝ):ℂ)*T=
      ∑ i∈S,(w i:ℂ)*((z i:ℂ)-(f i:ℂ)*T-U):=by
    push_cast
    rw [←sub_zero ((∑ i∈S,(w i:ℂ)*(z i:ℂ))-_),←zero_mul U,←rest,sum_mul,sum_mul,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [rel,sum_mul]
  calc
    _ ≤ s*∑ i∈S,‖(w i:ℂ)*((z i:ℂ)-(f i:ℂ)*T-U)‖:=mul_le_mul_of_nonneg_left (norm_sum_le ..) sn
    _ ≤ _ := by
      rw [mul_sum];apply sum_le_sum
      intro i hi;rw [norm_mul,mul_left_comm];exact mul_le_mul_of_nonneg_left (near i hi) (norm_nonneg _)

/-- In odd degree ≥3, any m+2 offsets have an eventual inverse-square-root
separation. A zero slope uses the half-integral offset directly. -/
theorem odd_nodes (A:ℝ[X]) (m:ℕ) (mp:0<m) (deg:A.natDegree=2*m+1) (lc:0<A.leadingCoeff)
    (L:ℕ) (S:Finset ℕ) (size:S.card=m+2) (bounded:∀ i∈S,i≤L) (T U:ℂ) (ui:IsIntegral ℤ (U-1/2)):
    ∃ δ:ℝ,0<δ ∧ ∀ᶠ v:ℕ in atTop,¬∀ i∈S,∃ z:ℤ,
      Real.sqrt (v:ℝ)*‖(z:ℂ)-(Real.sqrt (A.eval ((v:ℝ)+i)):ℂ)*T-U‖≤δ := by
  have grows:Tendsto (fun v:ℕ=>Real.sqrt (v:ℝ)) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  by_cases tz:T=0
  · obtain ⟨δ,dp,far⟩:=integer_lattice_separation (half_not_int ui)
    refine ⟨δ,dp,?_⟩
    filter_upwards [grows.eventually_gt_atTop 1] with v late
    intro all
    obtain ⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
    obtain ⟨z,near⟩:=all i hi
    simp only [tz,mul_zero,sub_zero] at near
    nlinarith only [near,far z,mul_pos (sub_pos.mpr late) (lt_of_lt_of_le dp (far z))]
  obtain ⟨w,zero,K,kp,lim⟩:=weighted_curvature A m mp deg lc L S size bounded
  let M:ℝ:=∑ i∈S,‖(w i:ℂ)‖
  have mn:0≤M:=sum_nonneg (fun _ _=>norm_nonneg _)
  have tp:0<‖T‖:=norm_pos_iff.mpr tz
  let δ:=K*‖T‖/(4*(M+1))
  have dp:0<δ:=div_pos (mul_pos kp tp) (by positivity)
  have tight:M*δ<K*‖T‖/2:=by
    have e:4*(M+1)*δ=K*‖T‖:=by dsimp [δ];field_simp
    nlinarith only [e,dp,mul_pos kp tp]
  refine ⟨δ,dp,?_⟩
  filter_upwards [lim.eventually_const_lt (show K/2<K by linarith),lim.eventually_lt_const (show K<2*K by linarith),
      grows.eventually_gt_atTop (M*δ+2*K*‖T‖)] with v low high far
  intro hit
  let s:=Real.sqrt (v:ℝ)
  let R:ℝ:=∑ i∈S,(w i:ℝ)*Real.sqrt (A.eval ((v:ℝ)+i))
  obtain ⟨z,err⟩:=weighted_error S w zero (fun i=>Real.sqrt (A.eval ((v:ℝ)+i))) T U s δ (Real.sqrt_nonneg _) hit
  change s*‖(z:ℂ)-(R:ℂ)*T‖≤M*δ at err
  change K/2<s*|R| at low
  change s*|R|<2*K at high
  have id:s*‖(R:ℂ)*T‖=s*|R| * ‖T‖:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  have zn:z=0:=by
    by_contra no
    have one:(1:ℝ)≤‖(z:ℂ)‖:=by
      rw [Complex.norm_intCast,←Int.cast_abs];exact_mod_cast (show (1:ℤ)≤|z| by have:=abs_pos.mpr no;omega)
    have triangle:‖(z:ℂ)‖≤‖(z:ℂ)-(R:ℂ)*T‖+‖(R:ℂ)*T‖:=by simpa only [sub_add_cancel] using norm_add_le ((z:ℂ)-(R:ℂ)*T) ((R:ℂ)*T)
    have tr:=mul_le_mul_of_nonneg_left triangle (Real.sqrt_nonneg (v:ℝ))
    change s*‖(z:ℂ)‖≤s*(_+_) at tr
    rw [mul_add,id] at tr
    have hs:s≤s*‖(z:ℂ)‖:=by simpa using mul_le_mul_of_nonneg_left one (Real.sqrt_nonneg _)
    linarith only [hs,tr,err,far,mul_lt_mul_of_pos_right high tp]
  rw [zn,Int.cast_zero,zero_sub,norm_neg,id] at err
  nlinarith only [err,tight,mul_lt_mul_of_pos_right low tp]

#print axioms odd_nodes
end Green33PolynomialCurvature
