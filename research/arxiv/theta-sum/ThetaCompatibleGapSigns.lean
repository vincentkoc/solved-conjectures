import ThetaSameClassEnergy
import ThetaGapSpectralDigits

/-! The best weighted pigeonhole bound for a negative additive gap bias,
uniform over all moduli with an odd prime divisor. -/
namespace Arxiv.«2501.03234».ThetaCompatibleGapSigns
open Filter Finset Real MeasureTheory ThetaAdditiveGapTable ThetaAdditiveGapKernel ThetaAdditiveGapCounts
open ThetaGapFourierCoefficients ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaFiniteProjection ThetaSameClassEnergy
noncomputable section
variable {q : ℕ} [NeZero q]

theorem total_density : ∑ a : ZMod q,density a=1 := by
  have hφ : (q.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [←units_sum (fun a : ZMod q => density a) (fun a ha => by
    have hn : ¬a.val.Coprime q := by simpa only [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val] using ha
    simp [density,hn])]
  have h (u : (ZMod q)ˣ) : (u:ZMod q).val.Coprime q := by
    simpa only [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val] using u.isUnit
  simp only [density,if_pos (h _),sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  field_simp

omit [NeZero q] in
theorem density_nonneg (a : ZMod q) : 0≤density a := by unfold density;split_ifs <;> positivity

theorem unavailable {d : ZMod q} (hd : kernel density d=0) (hAP : ProgressionMangoldt) (F : G →₁[haar] ℝ) :
    kernel (table hAP F) d=0 := by
  have h := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun a => density a*density (a+d))
    (fun a _ => mul_nonneg (density_nonneg a) (density_nonneg _))).mp hd
  apply sum_eq_zero
  intro a _
  have H := h a (mem_univ _)
  by_cases h₀ : a.val.Coprime q
  · by_cases h₁ : (a+d).val.Coprime q
    · have := Nat.totient_pos.mpr (NeZero.pos q)
      simp only [density,if_pos h₀,if_pos h₁] at H
      exact False.elim ((by positivity : 0<(1/(q.totient:ℝ))*(1/q.totient)).ne' H)
    · simp [table,h₁]
  · simp [table,h₀]

theorem weighted_negative (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (hE : 0<energy q) :
    ∃ d : ZMod q,d≠0 ∧ 0<kernel density d ∧
      (q.totient-1:ℝ)*(kernel (table hAP F) d/kernel density d)≤ -energy q := by
  classical
  let D := kernel (density (q:=q))
  let K := kernel (table hAP F : ZMod q → ℝ)
  have hn (d : ZMod q) : 0≤D d := sum_nonneg fun a _ => mul_nonneg (density_nonneg a) (density_nonneg _)
  have hs : ∑ d,D d=1 := by rw [show (∑ d,D d)=(∑ a : ZMod q,density a)^2 from mass _,total_density,one_pow]
  have hz : ∑ d,K d=0 := by rw [show (∑ d,K d)=(∑ a : ZMod q,table hAP F a)^2 from mass _,centered hAP hF];norm_num
  have h₀ : D 0=1/(q.totient:ℝ) := density_zero
  have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h₀' : 0<D 0 := by rw [h₀];positivity
  have hK : K 0=energy q*D 0 := (div_eq_iff h₀'.ne').mp (exact_energy hAP hF)
  let I := (univ : Finset (ZMod q)).erase 0
  have ds : ∑ d∈I,D d=1-D 0 := by have H := sum_erase_add (s:=univ) D (mem_univ (0:ZMod q));rw [hs] at H;linarith
  have ks : ∑ d∈I,K d= -K 0 := by have H := sum_erase_add (s:=univ) K (mem_univ (0:ZMod q));rw [hz] at H;linarith
  let A := I.filter (fun d => 0<D d)
  have equal (f : ZMod q → ℝ) (hf : ∀ d,D d=0 → f d=0) : ∑ d∈A,f d=∑ d∈I,f d := by
    apply sum_subset (filter_subset ..)
    intro d hd hno
    exact hf d (le_antisymm (le_of_not_gt (fun hh => hno (mem_filter.mpr ⟨hd,hh⟩))) (hn d))
  have ea := equal K (fun d hd => unavailable hd hAP F)
  have ed := equal D (fun _ hd => hd)
  have nan : A.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty,ks,hK] at ea
    linarith only [ea,mul_pos hE h₀']
  obtain ⟨d,hd,hm⟩ := exists_min_image A (fun d => K d/D d) nan
  have bound (e : ZMod q) (he : e∈A) : K d/D d*D e≤K e :=
    (le_div_iff₀ (mem_filter.mp he).2).mp (hm e he)
  have B := sum_le_sum bound
  rw [←mul_sum,ed,ea,ds,ks,hK,h₀] at B
  refine ⟨d,(mem_erase.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2,?_⟩
  change ((q.totient:ℝ)-1)*(K d/D d)≤ -energy q
  have he : 1-1/(q.totient:ℝ)=(q.totient-1:ℝ)/q.totient := by field_simp
  rw [he,←mul_div_assoc,←neg_mul,←mul_div_assoc,mul_one,div_le_div_iff_of_pos_right hφ] at B
  simpa only [mul_comm (K d/D d)] using B

#print axioms weighted_negative
end
end Arxiv.«2501.03234».ThetaCompatibleGapSigns
