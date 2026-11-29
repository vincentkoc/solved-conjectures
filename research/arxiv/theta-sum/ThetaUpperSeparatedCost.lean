import ThetaUpperOpenRows
import ThetaSeparatedRowFrequency

/-! Sharp upper-row cost away from a short rational congruence. -/
namespace Arxiv.«2501.03234».ThetaUpperSeparatedCost
open Finset Real ThetaUpperOpenRows ThetaUpperResonanceModulus ThetaReciprocalRowTransform
open ThetaCotangentTriangle ThetaNondivisibleCone ThetaReciprocalCutoff
noncomputable section

theorem harmonic_cap {p n : ℕ} (hp : 0<p) (hn : n≤p) :
    (harmonic n:ℝ)≤1+log (p:ℝ) := by
  by_cases h : n=0
  · subst n;simp [harmonic];linarith only [log_nonneg (by exact_mod_cast hp : (1:ℝ)≤p)]
  · apply (harmonic_le_one_add_log n).trans
    gcongr

theorem row_cost {p j H : ℕ} [Fact p.Prime] (hj : j<p/2) (hH : 0<H)
    (hsep : ¬2*j+1∣modulus p H) :
    |row p j|≤(8*(1+log (p:ℝ))/H)*(1/(2*(j:ℝ)+1)) := by
  let u := 2*j+1
  have hu : 0<u := by dsimp [u];omega
  have hul : u<p := by dsimp [u];omega
  let : NeZero u := ⟨hu.ne'⟩
  have hp := (Fact.out : p.Prime)
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hu' : 0<(u:ℝ) := Nat.cast_pos.mpr hu
  have hH' : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  have hc : p.Coprime u := hp.coprime_iff_not_dvd.mpr (fun h => hul.not_ge (Nat.le_of_dvd hu h))
  have ho : u%2=1 := by dsimp [u];omega
  let D := 2*(u:ℝ)*freqCost p u
  have hf : 0≤freqCost p u := sum_nonneg fun _ _ => by positivity
  have hd : 0≤D := by dsimp [D];positivity
  let W := fun i : ℕ => weight p (2*(j+i)+1)
  let g := fun i : ℕ => (nondivSign p u (2*(j+i)+1):ℝ)
  have htail := weighted_abs W g (n:=p/2-j) hd
    (by dsimp [W];apply (weight_pos (by omega) (by omega)).le)
    (by intro i hi;apply (weight_pos (by omega) (by omega)).le)
    (by intro i hi;apply weight_antitone <;> omega)
    (fun n _ => row_le ho hc j n)
  have hT : |tail p j|≤D*weight p u := by
    simpa only [tail,sum_Ico_eq_sum_range,W,g,u,Nat.add_zero] using htail
  have hW : 0≤weight p u := (weight_pos hu hul).le
  have hw : weight p u/p≤1/(u:ℝ) := by
    rw [div_le_div_iff₀ hp' hu'];simpa only [one_mul] using (le_div_iff₀ hu').mp (weight_le hu hul)
  have hTR : |tail p j/p|≤D*(1/(u:ℝ)) := by
    rw [abs_div,abs_of_pos hp']
    calc _ ≤ D*weight p u/p := div_le_div_of_nonneg_right hT hp'.le
         _ = D*(weight p u/p) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hw hd
  have hZ : |row p j|≤2*freqCost p u*(1/(u:ℝ)) := by
    change |weight p u/p*(tail p j/p)|≤_
    rw [abs_mul,abs_of_nonneg (div_nonneg hW hp'.le)]
    exact (mul_le_mul hw hTR (abs_nonneg _) (by positivity)).trans_eq (by dsimp [D];field_simp)
  have hfreq := (ThetaSeparatedRowFrequency.bound ho hc hsep).trans
    (mul_le_mul_of_nonneg_left (harmonic_cap hp.pos (show u/2≤p by omega)) (by norm_num))
  apply hZ.trans
  rw [show 2*(j:ℝ)+1=(u:ℝ) by dsimp [u];push_cast;rfl]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_div_iff₀ hH']
  linarith only [hfreq]

#print axioms row_cost
end
end Arxiv.«2501.03234».ThetaUpperSeparatedCost
