import ThetaRelativeReciprocalPrefixes

/-! A length-sensitive discrepancy bound for the nondivisible cotangent signs beyond the denominator cutoff. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaFourthMomentSignEnvelope
open ThetaCotangentTriangle (quotientSign)
open ThetaNondivisibleCone (nondivSign)
open ThetaShortReciprocalBlocks (sgn)
variable {p : ℕ} [Fact p.Prime]

def rate (p : ℕ) (R : ℝ) := 24*((harmonic (p/2):ℝ)+3)*R
def fixedCost (p : ℕ) := 2+2*(p.sqrt:ℝ)
lemma harmonic_nonneg (m : ℕ) : (0:ℝ)≤(harmonic m:ℝ) := by
  exact_mod_cast (show 0≤harmonic m by unfold harmonic;positivity)

theorem signs {J n k : ℕ} (hp : p%2=1) (jpos : 0<J) (last : J+n≤p/2) (hk : k<p/2)
    {R : ℝ} (rpos : 0≤R) (sc : 6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤R^4*(J:ℝ)^3) :
    |∑ i∈range n,sgn p (J+i) k|≤2+rate p R*(J+n) := by
  have ppos := (Fact.out : p.Prime).pos
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr ppos
  have hp2 : 0<p/2 := by omega
  have mpos : 0<((p/2:ℕ):ℝ) := Nat.cast_pos.mpr hp2
  have b := ThetaReciprocalParity.block_signs (p:=p) (L:=1) (H:=p/2) hp hk last (by decide) (by omega) hp2 le_rfl
    (E:=6*R*(J+n)) (by positivity) (fun c hc => ThetaRelativeReciprocalPrefixes.interval hp jpos le_rfl last rpos sc hc)
  have one : 2*(n:ℝ)*1/p≤2 := (div_le_iff₀ pp).mpr (by exact_mod_cast (show 2*n*1≤2*p by omega))
  have ratio : (p:ℝ)/(((p/2:ℕ):ℝ)*1)≤3 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (show p≤3*((p/2)*1) by omega))
  simp only [Nat.cast_one] at b
  let F : ℝ := 6*R*(J+n)
  have f0 : 0≤F := by dsimp [F];positivity
  have wt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right ratio (harmonic (p/2):ℝ)) (by norm_num : (0:ℝ)≤4)) f0
  exact b.trans ((add_le_add one wt).trans_eq (by dsimp [rate,F];ring))

lemma masking {J n k : ℕ} (hp : p%2=1) (last : J+n≤p/2) (hk : k<p/2) :
    |(∑ i∈range n,(nondivSign p (2*(J+i)+1) (2*k+1):ℝ)) -∑ i∈range n,sgn p (J+i) k|≤2*(p.sqrt:ℝ) := by
  let u (i : ℕ) := 2*(J+i)+1
  let v := 2*k+1
  let s := (range n).filter (fun i => u i∣v)
  have sub : s.card≤v.divisors.card := by
    apply card_le_card_of_injOn u
    · intro i m;exact Nat.mem_divisors.mpr ⟨(mem_filter.mp m).2,by dsimp [v];omega⟩
    · intro i _ j _ eq;dsimp [u] at eq;omega
  have bound := sub.trans ((ThetaReciprocalBlocks.divisors_card_sqrt v).trans (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt (by dsimp [v];omega : v≤p))))
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have step (i : ℕ) (m : i∈range n) :
      |(nondivSign p (u i) v:ℝ)-sgn p (J+i) k|≤ if u i∣v then 1 else 0 := by
    have h := mem_range.mp m
    by_cases dv : u i∣v
    · simp only [nondivSign,if_pos dv,Int.cast_zero,zero_sub,abs_neg,sgn,quotientSign]
      split_ifs <;> norm_num
    · simp only [nondivSign,if_neg dv,sgn]
      rw [ThetaCotangentTriangle.quotient_eq_reciprocal_of_not_dvd hp (by dsimp [u];omega) (by dsimp [v];omega) dv (by dsimp [u];omega) (by dsimp [v];omega)]
      simp [u,v]
  apply (sum_le_sum step).trans
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast bound

theorem original {J n k : ℕ} (hp : p%2=1) (jpos : 0<J) (last : J+n≤p/2) (hk : k<p/2)
    {R : ℝ} (rpos : 0≤R) (sc : 6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤R^4*(J:ℝ)^3) :
    |∑ i∈range n,(nondivSign p (2*(J+i)+1) (2*k+1):ℝ)|≤fixedCost p+rate p R*J+rate p R*n := by
  have a := masking hp last hk
  have b := signs hp jpos last hk rpos sc
  unfold fixedCost
  linarith only [abs_sub_abs_le_abs_sub (∑ i∈range n,(nondivSign p (2*(J+i)+1) (2*k+1):ℝ)) (∑ i∈range n,sgn p (J+i) k),a,b]

end Arxiv.«2501.03234».ThetaFourthMomentSignEnvelope
#print axioms Arxiv.«2501.03234».ThetaFourthMomentSignEnvelope.original
