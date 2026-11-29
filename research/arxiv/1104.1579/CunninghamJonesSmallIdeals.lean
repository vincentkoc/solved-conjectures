import Mathlib

/-! Principal ideals of norm at most six in the cubic field used for Jones's curve. -/
namespace CunninghamChain.JonesCubicField
open NumberField Ideal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

private theorem principal_of_equal_norm {I : Ideal (𝓞 K)} {b : 𝓞 K}
    (mem : b ∈ I) (pos : 0 < I.absNorm) (eq : (span {b}).absNorm = I.absNorm) :
    Submodule.IsPrincipal I := by
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem I).mpr mem)
  have h := congrArg (absNorm (S := 𝓞 K)) hJ
  rw [map_mul, eq] at h
  have one : J.absNorm = 1 := by
    have e : I.absNorm * 1 = I.absNorm * J.absNorm := by simpa only [mul_one] using h
    exact (Nat.eq_of_mul_eq_mul_left pos e).symm
  have top : J = ⊤ := absNorm_eq_one_iff.mp one
  exact ⟨⟨b, by simpa [top] using hJ.symm⟩⟩

private theorem principal_of_prime_generator_norm {I : Ideal (𝓞 K)} (hI : I.IsPrime)
    {b : 𝓞 K} {p : ℕ} (mem : b ∈ I) (pr : p.Prime) (norm : (span {b}).absNorm = p) :
    Submodule.IsPrincipal I := by
  have dvd := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem I).mpr mem)
  rw [norm] at dvd
  have eq := (Nat.dvd_prime pr).mp dvd
  rcases eq with h | h
  · exact (hI.ne_top (absNorm_eq_one_iff.mp h)).elim
  · exact principal_of_equal_norm mem (h ▸ pr.pos) (norm.trans h.symm)

private theorem residue_of_prime_card {I : Ideal (𝓞 K)} {p : ℕ} (pr : p.Prime) (h : I.absNorm=p) :
    ∃ f : 𝓞 K →+* ZMod p, ∀ b ∈ I, f b=0 := by
  classical
  have card : Nat.card (𝓞 K ⧸ I)=p := by simpa only [absNorm_apply,Submodule.cardQuot_apply] using h
  have : Finite (𝓞 K ⧸ I) := (Nat.card_ne_zero.mp (card.trans_ne pr.ne_zero)).2
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) pr (by simpa only [Nat.card_eq_fintype_card] using card)
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I),fun b hb => ?_⟩
  change e.symm ((Ideal.Quotient.mk I) b)=0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]

theorem small_prime_principal (v g w a x : 𝓞 K)
    (nv : (span {v}).absNorm=2) (ng : (span {g}).absNorm=4) (nw : (span {w}).absNorm=3)
    (two : v*g=2) (res : g=v^2-3*v-3) (three : w^3=3*a) (cubic : x^3+6*x-11=0)
    {I : Ideal (𝓞 K)} (hI : I.IsPrime) (pos : 0<I.absNorm) (small : I.absNorm≤6) :
    Submodule.IsPrincipal I := by
  have atTwo (h : (2 : 𝓞 K) ∈ I) : Submodule.IsPrincipal I := by
    rw [← two] at h
    rcases hI.mem_or_mem h with h | h
    · exact principal_of_prime_generator_norm hI h (by decide : Nat.Prime 2) nv
    have d := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem I).mpr h)
    rw [ng] at d
    have bound := Nat.le_of_dvd (by decide : 0<4) d
    have one : I.absNorm ≠ 1 := fun e => hI.ne_top (absNorm_eq_one_iff.mp e)
    have notTwo : I.absNorm ≠ 2 := by
      intro n
      obtain ⟨f,hf⟩ := residue_of_prime_card (I:=I) (by decide : Nat.Prime 2) n
      have z := hf g h
      rw [res] at z
      simp only [map_sub,map_pow,map_mul,map_ofNat] at z
      exact (by decide : ∀ t : ZMod 2, t^2-3*t-3 ≠ 0) _ z
    have four : I.absNorm = 4 := by
      by_contra ne
      have eq : I.absNorm=3 := by omega
      rw [eq] at d
      exact (by decide : ¬3∣(4:ℕ)) d
    exact principal_of_equal_norm h pos (ng.trans four.symm)
  have atThree (h : (3 : 𝓞 K) ∈ I) : Submodule.IsPrincipal I := by
    have e : w^3 ∈ I := three ▸ I.mul_mem_right a h
    exact principal_of_prime_generator_norm hI (hI.mem_of_pow_mem 3 e) (by decide : Nat.Prime 3) nw
  have mem := absNorm_mem I
  have one : I.absNorm ≠ 1 := fun e => hI.ne_top (absNorm_eq_one_iff.mp e)
  have cases : I.absNorm=2 ∨ I.absNorm=3 ∨ I.absNorm=4 ∨ I.absNorm=5 ∨ I.absNorm=6 := by omega
  rcases cases with n|n|n|n|n
  · exact atTwo (by simpa [n] using mem)
  · exact atThree (by simpa [n] using mem)
  · apply atTwo
    apply hI.mem_of_pow_mem 2
    norm_num [n] at mem ⊢
    simpa using mem
  · obtain ⟨f,_⟩ := residue_of_prime_card (I:=I) (by decide : Nat.Prime 5) n
    have z := congrArg f cubic
    simp only [map_sub,map_add,map_mul,map_ofNat,map_pow,map_zero] at z
    exact ((by decide : ∀ t : ZMod 5, t^3+6*t-11≠0) _ z).elim
  · have e : (2 : 𝓞 K)*3∈I := by norm_num [n] at mem ⊢; exact mem
    exact (hI.mem_or_mem e).elim atTwo atThree

#print axioms small_prime_principal
end
end CunninghamChain.JonesCubicField
