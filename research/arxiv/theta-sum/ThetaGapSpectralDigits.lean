import ThetaModelPeriods
import ThetaConductorDecay

/-! Exactly the odd prime-power digits detect positive Fourier mass. -/
namespace Arxiv.«2501.03234».ThetaGapSpectralDigits
open Filter Finset ThetaNaturalPrimeMeans ThetaSpectralVariance ThetaFiniteProjection
open ThetaLevelCoefficients ThetaPrimitiveSpectrum DirichletCharacter
open scoped Topology
noncomputable section

theorem witness (hAP : ProgressionMangoldt) {p : ℕ} (hp : p.Prime) (h₂ : p≠2) (k : ℕ) :
    ∃ u : Mode,u.modulus=p^(k+1) ∧ 0<u.mass := by
  let q := p^(k+1)
  let : NeZero q := ⟨(pow_pos hp.pos _).ne'⟩
  have hq : 1<q := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)
  have ho : _root_.Odd q := (hp.odd_of_ne_two h₂).pow
  obtain ⟨χ,hχ,hod⟩ := ThetaPrimePowerDigit.exists_primitive_odd hp h₂ k
  change DirichletCharacter ℂ q at χ
  have hn : χ≠1 := by intro he;have H : χ.conductor=q := hχ;rw [he,conductor_one] at H;omega
  have hc := (spectrum χ hχ hq hAP).2.mpr ⟨ho,hod⟩
  rw [if_pos ho,←ThetaConductorDecay.primitive_value χ hχ hn ho] at hc
  refine ⟨⟨q,NeZero.pos _,χ,hχ⟩,rfl,?_⟩
  exact sq_pos_of_pos (norm_pos_iff.mpr hc)

theorem supported (u : Mode) (hu : u.mass≠0) : _root_.Odd u.modulus ∧ 1<u.modulus := by
  have hn : value u.character≠0 := fun h => hu (by simp [Mode.mass,h])
  have hc : u.character.conductor=u.modulus := u.primitive
  have hne : u.character≠1 := fun he => hn (by simp [value,he])
  have ho : _root_.Odd u.modulus := by
    by_contra hh
    exact hn (by rw [value,if_neg hne,if_neg (hc.symm ▸ hh)])
  have h₁ := mt (eq_one_iff_conductor_eq_one (χ:=u.character)).mpr hne
  rw [hc] at h₁
  have := u.positive
  exact ⟨ho,by omega⟩

theorem pos_iff {q : ℕ} [NeZero q] (hAP : ProgressionMangoldt) :
    0<energy q ↔ ¬∃ k : ℕ,q=2^k := by
  classical
  rw [←sum_modes q hAP]
  constructor
  · rintro h ⟨k,rfl⟩
    have hzero : ∑ u∈modesAt (2^k),u.mass=0 := by
      apply sum_eq_zero
      intro u hu
      by_contra hn
      have hd := (mem_modesAt u).mp hu
      obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      have ⟨ho,hl⟩ := supported u hn
      rw [hi] at ho hl
      cases i with
      | zero => simp at hl
      | succ i => exact (Nat.not_even_iff_odd.mpr ho) (by rw [pow_succ];exact Even.mul_left (by decide : Even (2:ℕ)) _)
    linarith
  · intro hh
    obtain ⟨p,hp,hd,h₂⟩ : ∃ p : ℕ,p.Prime ∧ p∣q ∧ p≠2 := by
      by_contra! hf
      exact hh ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (NeZero.ne q) (fun hpr hd => hf _ hpr hd)⟩
    obtain ⟨u,hu,hpos⟩ := witness hAP hp h₂ 0
    simp only [zero_add,pow_one] at hu
    exact hpos.trans_le (single_le_sum (f:=Mode.mass) (fun i _ => sq_nonneg _) ((mem_modesAt u).mpr (hu ▸ hd)))

#print axioms witness
#print axioms pos_iff
end
end Arxiv.«2501.03234».ThetaGapSpectralDigits
