import ThetaAdditiveGapLimit
import ThetaPrimeSpectrum

/-! Every prime modulus q = 3 mod 4 has a positive zero gap coefficient
and a negative nonzero gap coefficient for the centered original products. -/
namespace Arxiv.«2501.03234».ThetaPrimeGapObstruction
open Filter Finset Real MeasureTheory ThetaAdditiveGapTable ThetaAdditiveGapKernel
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaLegendreFactors ThetaDiagonalConstant
open scoped Topology
noncomputable section

variable (q : ℕ) [Fact q.Prime]
def chi (a : ZMod q) : ℝ := symbol q a.val

theorem chi_cast (n : ℕ) : chi q (n:ZMod q)=(symbol q n:ℝ) := by
  simp only [chi,ZMod.val_natCast,symbol_mod q (dvd_refl q)]

theorem norm_square : ∑ a : ZMod q,(chi q a)^2=(q:ℝ)-1 := by
  classical
  have hq := (Fact.out : q.Prime).two_le
  let I := (univ : Finset (ZMod q)).erase 0
  have h (a : ZMod q) (ha : a∈I) : (chi q a)^2=1 := by
    have h₀ := (mem_erase.mp ha).1
    have hval : a.val≠0 := fun hh => h₀ ((ZMod.val_eq_zero a).mp hh)
    have hnd : ¬q∣a.val := fun hh => (Nat.le_of_dvd (Nat.pos_of_ne_zero hval) hh).not_gt a.val_lt
    rcases symbol_unit q hnd with hh|hh <;> simp [chi,hh]
  have hz : chi q 0=0 := by simp [chi,symbol_zero q (dvd_zero q)]
  rw [←sum_erase_add (s:=univ) (f:=fun a => (chi q a)^2) (mem_univ (0:ZMod q)),hz]
  simp only [zero_pow (by decide : 2≠0),add_zero]
  change (∑ a∈I,(chi q a)^2)=_
  rw [sum_congr rfl h]
  simp [I,card_erase_of_mem,ZMod.card,Nat.cast_sub (show 1≤q by omega)]

theorem projection (hAP : ProgressionMangoldt) (h : q%4=3) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    ∃ C : ℝ,C≠0 ∧ Tendsto (primeMean (fun p => (symbol q p:ℝ)*residual p)) atTop (𝓝 C) ∧
      ∑ a : ZMod q,chi q a*table hAP F a=C := by
  obtain ⟨_,C,_,_,hc,hne,_⟩ := ThetaPrimeSpectrum.prime_correlation q hAP h
  refine ⟨C,hne,hc,?_⟩
  have h₀ := ThetaPrimeSpectrum.prime_character_mean q hAP (by omega)
  have L := hc.sub (h₀.mul_const diagonalConstant)
  rw [zero_mul,sub_zero] at L
  apply tendsto_nhds_unique (weighted hAP hF (chi q)) (L.congr ?_)
  intro X
  simp only [primeMean,chi_cast,ThetaPairBiasThree.center,mul_sub,sum_sub_distrib,div_mul_eq_mul_div,sum_mul,←sub_div]

theorem signs (hAP : ProgressionMangoldt) (h : q%4=3) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    ∃ C : ℝ,C≠0 ∧ Tendsto (primeMean (fun p => (symbol q p:ℝ)*residual p)) atTop (𝓝 C) ∧
      C^2/(q-1:ℝ)≤kernel (table hAP F : ZMod q → ℝ) 0 ∧
      ∃ d : ZMod q,d≠0 ∧ kernel (table hAP F) d≤ -(C^2)/(q-1:ℝ)^2 ∧
        kernel (table hAP F) (-d)=kernel (table hAP F) d := by
  obtain ⟨C,hC,hcorr,he⟩ := projection q hAP h hF
  have hq : (1:ℝ)<q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hp := quadratic (table hAP F) (chi q)
  rw [he,norm_square] at hp
  have ht := opposite (centered (q:=q) hAP hF) (by simpa [ZMod.card] using (Fact.out : q.Prime).one_lt)
  obtain ⟨d,hd,hh⟩ := ht
  rw [ZMod.card] at hh
  refine ⟨C,hC,hcorr,(div_le_iff₀ (by linarith)).mpr (by linarith only [hp]),d,hd,?_,even ..⟩
  rw [le_div_iff₀ (by positivity : 0<((q:ℝ)-1)^2)]
  nlinarith only [hp,mul_le_mul_of_nonneg_left hh (by linarith : 0≤(q:ℝ)-1)]

#print axioms signs
end
end Arxiv.«2501.03234».ThetaPrimeGapObstruction
