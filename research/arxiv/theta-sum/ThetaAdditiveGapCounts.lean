import ThetaAdditiveGapLimit

/-! The natural prime-pair mass for a prescribed additive gap residue. -/
namespace Arxiv.«2501.03234».ThetaAdditiveGapCounts
open Filter Finset Real MeasureTheory ThetaAdditiveGapLimit ThetaAdditiveGapKernel ThetaClassPairLaws
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaAlmostPeriodicWindows
open ThetaGapBiasThree
open scoped Topology
noncomputable section

variable {q : ℕ} [NeZero q]
def density (a : ZMod q) : ℝ := if a.val.Coprime q then 1/(q.totient:ℝ) else 0

theorem cell_mass {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ) (hAP : ProgressionMangoldt)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X))
    (a b : ZMod q) : Tendsto (fun X => scale X (H X)*total (cell a b X (H X)) (fun _ => 1)) atTop
      (𝓝 (density a*density b)) := by
  by_cases hp : a.val.Coprime q ∧ b.val.Coprime q
  · simpa only [total,sum_const,nsmul_eq_mul,mul_one,cell,density,if_pos hp.1,if_pos hp.2,scale,weight] using
      pair_count hθ ht h hAP (NeZero.pos q) a.val_lt hp.1 (NeZero.pos q) b.val_lt hp.2 hF hH
  · have he : density a*density b=0 := by
      by_cases ha : a.val.Coprime q
      · simp [density,show ¬b.val.Coprime q from fun hb => hp ⟨ha,hb⟩]
      · simp [density,ha]
    rw [he];apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop q] with X hx
    simp [ThetaAdditiveGapLimit.empty hx hp,total]

theorem mass {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (h : Equidistributed θ) (hAP : ProgressionMangoldt)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {H : ℕ → ℕ} (hH : ∀ᶠ X : ℕ in atTop,Admits θ X (H X))
    (d : ZMod q) : Tendsto (fun X => scale X (H X)*((ThetaAdditiveGapLimit.gap d X (H X)).card:ℝ)) atTop
      (𝓝 (kernel density d)) := by
  apply (tendsto_finsetSum univ (fun a _ => cell_mass hθ ht h hAP hF hH a (a+d))).congr
  intro X
  rw [←mul_sum,←ThetaAdditiveGapLimit.decompose];simp [total]

theorem prime_kernel (q : ℕ) [Fact q.Prime] (d : ZMod q) :
    kernel density d=(if d=0 then (q:ℝ)-1 else (q:ℝ)-2)/(q-1:ℝ)^2 := by
  classical
  have hp := (Fact.out : q.Prime)
  have hq := hp.two_le
  have den (a : ZMod q) : density a=if a=0 then 0 else 1/((q:ℝ)-1) := by
    have e : a.val.Coprime q ↔ a≠0 := by rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val,isUnit_iff_ne_zero]
    simp only [density,e,Nat.totient_prime hp,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    by_cases ha : a=0 <;> simp [ha]
  let I := ((univ : Finset (ZMod q)).erase 0).erase (-d)
  have ht : kernel density d=∑ a∈I,(1/((q:ℝ)-1))^2 := by
    have he : I=univ.filter (fun a : ZMod q => a≠0 ∧ a≠-d) := by ext a;simp [I,and_comm]
    rw [he,sum_filter,kernel];apply sum_congr rfl;intro a _
    simp only [den,add_eq_zero_iff_eq_neg]
    by_cases h₀ : a=0 <;> by_cases h₁ : a= -d <;> simp [h₀,h₁,pow_two]
  rw [ht,sum_const,nsmul_eq_mul,div_pow,one_pow,←div_eq_mul_one_div]
  congr 1
  by_cases hd : d=0
  · subst d;simp [I,card_erase_of_mem,ZMod.card,Nat.cast_sub (by omega : 1≤q)]
  · have he : -d∈(univ : Finset (ZMod q)).erase 0 := mem_erase.mpr ⟨neg_ne_zero.mpr hd,mem_univ _⟩
    simp only [I,card_erase_of_mem he,card_erase_of_mem (mem_univ (0:ZMod q)),card_univ,ZMod.card,if_neg hd]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one];ring

#print axioms prime_kernel
#print axioms mass
end
end Arxiv.«2501.03234».ThetaAdditiveGapCounts
