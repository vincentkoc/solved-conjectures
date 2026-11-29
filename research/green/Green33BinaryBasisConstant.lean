import Green33PowerCountingBounds
import Green33BinarySquareDirections

/-! # The limiting coefficient for binary even-dimensional two-bases

The numerical upper bound uses the published Davydov--Marcugini--Pambianco--Wu
covering codes. Existence of a limit uses the seed transfer for arbitrary
finite abelian groups. -/

namespace Green33BinaryBasisConstant

open Finset Filter Topology Green33PowerBasisMinimum Green33PowerPatch Green33PowerSeedTransfer
  Green33PowerCountingBounds Green33SignedPowerLimits Green33MultiplicityGraphLift
  Green33BinaryDirections

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- In a nontrivial elementary binary group, covering one nonzero direction
already gives two distinct ordered pairs. At zero use the two diagonal pairs. -/
theorem binary_two [Nontrivial H] {S : Finset H} (h2 : ∀ a : H, a+a=0)
    (h : CoversNonzero S) : Basis false 2 S := by
  intro z
  apply one_lt_card.mpr
  by_cases hz : z=0
  · obtain ⟨w,hw⟩ := exists_ne (0:H)
    obtain ⟨a,ha,b,hb,hab,_⟩ := h w hw
    refine ⟨(a,a),mem_pairs.mpr ⟨ha,ha,(h2 a).trans hz.symm⟩,(b,b),
      mem_pairs.mpr ⟨hb,hb,(h2 b).trans hz.symm⟩,?_⟩
    exact fun he => hab (congrArg Prod.fst he)
  · obtain ⟨a,ha,b,hb,hab,he⟩ := h z hz
    refine ⟨(a,b),mem_pairs.mpr ⟨ha,hb,he⟩,(b,a),mem_pairs.mpr
      ⟨hb,ha,(add_comm b a).trans he⟩,?_⟩
    exact fun hh => hab (congrArg Prod.fst hh)

/-- A single covering of each group element is equivalent to the usual
binary distinct-summand condition away from zero. -/
lemma cover_of_basis {S : Finset H} (h2 : ∀ a : H, a+a=0) (h : Basis false 1 S) :
    CoversNonzero S := by
  intro z hz
  obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (h z)
  obtain ⟨ha,hb,he⟩ := mem_pairs.mp hab
  change a + b = z at he
  exact ⟨a,ha,b,hb,fun eq => hz (he ▸ eq ▸ h2 b),he⟩

theorem minimum_one_eq_two [Nontrivial H] [Fintype H] (h2 : ∀ a : H, a+a=0) :
    minimum H false 1 = minimum H false 2 := by
  obtain ⟨T,hT,hcT⟩ := exists_minimum false (show 2 ≤ Fintype.card H from Fintype.one_lt_card)
  obtain ⟨S,hS,hcS⟩ := exists_minimum false (show 1 ≤ Fintype.card H from Fintype.card_pos)
  apply le_antisymm
  · exact (minimum_le (S := T) (g := 1) (fun z => (by decide : 1 ≤ 2).trans (hT z))).trans hcT.le
  · exact (minimum_le (binary_two h2 (cover_of_basis h2 hS))).trans hcS.le

/-- The even-dimensional binary minimum divided by `2^n` converges to a
constant in `[√2,51/32]`. The upper coefficient is Wu's published parameter. -/
theorem even_binary_constant :
    ∃ c : ℝ, Real.sqrt 2 ≤ c ∧ c ≤ 51/32 ∧
      Tendsto (fun n => (minimum (Cube (2*n)) false 1 : ℝ)/(2:ℝ)^n) atTop (𝓝 c) := by
  have hcard : 1 < Fintype.card (ZMod 2) := by decide
  obtain ⟨c,hc⟩ := parity_limit (ZMod 2) hcard false 1 0
  have normeq (n : ℕ) : normalized (Cube (2*n+0)) false 1 =
      (minimum (Cube (2*n)) false 1 : ℝ)/(2:ℝ)^n := by
    rw [normalized,cube_card]
    simp only [Nat.add_zero,Nat.cast_one,one_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [show 2*n = n+n by omega,pow_add,Real.sqrt_mul_self (by positivity)]
  have ht := hc.congr normeq
  refine ⟨c,ge_of_tendsto ht ?_,le_of_tendsto ht ?_,ht⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : Nonempty (Fin (2*n)) := ⟨⟨0,by omega⟩⟩
    have large : 2 ≤ Fintype.card (Cube (2*n)) := Fintype.one_lt_card
    obtain ⟨T,hT,card⟩ := exists_minimum false large
    have hr := counting hT
    rw [card,cube_card] at hr
    rw [minimum_one_eq_two cube_two]
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
    have hx : (2:ℝ)*2^(2*n) ≤ (minimum (Cube (2*n)) false 2 : ℝ)^2 := by exact_mod_cast hr
    rw [show (2:ℝ)^(2*n)=2^n*2^n by rw [← pow_add]; congr 1; omega] at hx
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hm : (0:ℝ) ≤ minimum (Cube (2*n)) false 2 := Nat.cast_nonneg _
    exact le_of_sq_le_sq (by rw [mul_pow,hs]; nlinarith only [hx]) hm
  · filter_upwards [eventually_ge_atTop 14] with n hn
    obtain ⟨S,cs,cover⟩ := exact_basis n hn
    have : Nonempty (Fin (2*n)) := ⟨⟨0,by omega⟩⟩
    have hs := binary_two cube_two cover
    have bound := minimum_le (S := S) (g := 1) (fun h => (by decide : 1 ≤ 2).trans (hs h))
    rw [cs] at bound
    have hb : (minimum (Cube (2*n)) false 1 : ℝ) ≤ 51 * (2:ℝ)^(n-5) := by exact_mod_cast bound
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
    apply hb.trans
    rw [show (2:ℝ)^n=(2:ℝ)^(n-5)*32 by
      rw [show (32:ℝ)=(2:ℝ)^5 by norm_num,← pow_add,Nat.sub_add_cancel (by omega)]]
    linarith

#print axioms Green33BinaryBasisConstant.binary_two
#print axioms Green33BinaryBasisConstant.cover_of_basis
#print axioms Green33BinaryBasisConstant.minimum_one_eq_two
#print axioms Green33BinaryBasisConstant.even_binary_constant

end Green33BinaryBasisConstant
