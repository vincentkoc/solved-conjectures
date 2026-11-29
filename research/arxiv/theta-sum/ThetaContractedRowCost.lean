import ThetaContractedThetaRows
import ThetaUpperSeparatedCost

/-! Reciprocal frequency control from the first numerator with Yv ≥ u. -/
namespace Arxiv.«2501.03234».ThetaContractedRowCost
open Finset Real ThetaContractedThetaRows ThetaUpperResonanceModulus ThetaReciprocalRowTransform
open ThetaCotangentTriangle ThetaNondivisibleCone ThetaReciprocalCutoff ThetaUpperSeparatedCost
noncomputable section

private theorem normalized_weight {p u : ℕ} (hu : 0<u) (hul : u<p) :
    weight p u/p≤1/(u:ℝ) := by
  have hp : 0<(p:ℝ) := by exact_mod_cast hu.trans hul
  have hu' : 0<(u:ℝ) := Nat.cast_pos.mpr hu
  rw [div_le_div_iff₀ hp hu'];simpa only [one_mul] using (le_div_iff₀ hu').mp (weight_le hu hul)

theorem basic {p j Y : ℕ} [Fact p.Prime] (hj : j<p/2) (hY : 0<Y) :
    |row p j Y|≤(2+log (Y:ℝ))*(1/(2*(j:ℝ)+1)) := by
  let u := 2*j+1
  have hu : 0<u := by dsimp [u];omega
  have hul : u<p := by dsimp [u];omega
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : |tail p j Y/p|≤2+log (Y:ℝ) := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
    exact trivial_tail hj hY
  change |weight p u/p*(tail p j Y/p)|≤_
  rw [abs_mul,abs_of_nonneg (div_nonneg (weight_pos hu hul).le hp.le)]
  apply (mul_le_mul (normalized_weight hu hul) hT (abs_nonneg _) (by positivity)).trans_eq
  simp [u,mul_comm]

theorem separated {p j Y H : ℕ} [Fact p.Prime] (hj : j<p/2) (hY : 0<Y) (hH : 0<H)
    (hsep : ¬2*j+1∣modulus p H) :
    |row p j Y|≤(8*Y*(1+log (p:ℝ))/H)*(1/(2*(j:ℝ)+1)) := by
  let u := 2*j+1
  let K := ThetaContractedThetaRows.start j Y
  let v := 2*K+1
  have hu : 0<u := by dsimp [u];omega
  have hul : u<p := by dsimp [u];omega
  have hK : K≤j := (ThetaContractedOddIndices.edges hY j).2.1
  have hv : 0<v := by dsimp [v];omega
  have hvl : v<p := by dsimp [v];omega
  have hgeom : u≤Y*v := (ThetaContractedOddIndices.edges hY j).2.2
  let : NeZero u := ⟨hu.ne'⟩
  have hp := (Fact.out : p.Prime)
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hu' : 0<(u:ℝ) := Nat.cast_pos.mpr hu
  have hv' : 0<(v:ℝ) := Nat.cast_pos.mpr hv
  have hH' : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (fun h => hul.not_ge (Nat.le_of_dvd hu h))
  have ho : u%2=1 := by dsimp [u];omega
  let D := 2*(u:ℝ)*freqCost p u
  have hf : 0≤freqCost p u := sum_nonneg fun _ _ => by positivity
  have hd : 0≤D := by dsimp [D];positivity
  let W := fun i : ℕ => weight p (2*(K+i)+1)
  let g := fun i : ℕ => (nondivSign p u (2*(K+i)+1):ℝ)
  have htail := weighted_abs W g (n:=p/2-K) hd
    (by dsimp [W];apply (weight_pos (by omega) (by omega)).le)
    (by intro i hi;apply (weight_pos (by omega) (by omega)).le)
    (by intro i hi;apply weight_antitone <;> omega)
    (fun n _ => row_le ho hc K n)
  have hT : |tail p j Y|≤D*weight p v := by
    simpa only [tail,sum_Ico_eq_sum_range,W,g,K,u,v,Nat.add_zero] using htail
  have hw : weight p v/p≤(Y:ℝ)/u := by
    apply (normalized_weight hv hvl).trans
    rw [div_le_div_iff₀ hv' hu',one_mul];exact_mod_cast hgeom
  have hTR : |tail p j Y/p|≤D*((Y:ℝ)/u) := by
    rw [abs_div,abs_of_pos hp']
    calc _ ≤ D*weight p v/p := div_le_div_of_nonneg_right hT hp'.le
         _ = D*(weight p v/p) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hw hd
  have hZ : |row p j Y|≤(2*Y*freqCost p u)*(1/(u:ℝ)) := by
    change |weight p u/p*(tail p j Y/p)|≤_
    rw [abs_mul,abs_of_nonneg (div_nonneg (weight_pos hu hul).le hp'.le)]
    exact (mul_le_mul (normalized_weight hu hul) hTR (abs_nonneg _) (by positivity)).trans_eq (by dsimp [D];field_simp)
  have hf' := (ThetaSeparatedRowFrequency.bound ho hc hsep).trans
    (mul_le_mul_of_nonneg_left (harmonic_cap hp.pos (show u/2≤p by omega)) (by norm_num))
  apply hZ.trans
  rw [show 2*(j:ℝ)+1=(u:ℝ) by dsimp [u];push_cast;rfl]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ hH']
  nlinarith only [mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg Y (α:=ℝ))]

#print axioms basic
#print axioms separated
end
end Arxiv.«2501.03234».ThetaContractedRowCost
