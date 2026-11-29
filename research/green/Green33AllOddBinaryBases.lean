import Green33KohlmeyerKruerSeeds

/-! # The optimal two-basis coefficient in every large odd binary dimension

Kohlmeyer and Kruer supply seeds of dimension `2n-1` with vanishing relative
excess along a sparse sequence. Convergence of the odd-dimensional minimum
propagates their coefficient to every sufficiently large odd dimension. -/

namespace Green33AllOddBinaryBases

open Filter Topology Green33BinaryBasisConstant Green33KohlmeyerKruerSeeds Green33BinaryDirections
  Green33PowerPatch Green33PowerCountingBounds Green33SignedPowerLimits Green33PowerBasisMinimum

/-- Number of points in a smallest two-basis in binary dimension `2m+1`. -/
noncomputable def oddMinimum (m : ℕ) := minimum (Cube (2*m+1)) false 1

private theorem normalize (m : ℕ) : normalized (Cube (2*m+1)) false 2 =
    (oddMinimum m : ℝ)/2^(m+1) := by
  have : Nonempty (Fin (2*m+1)) := ⟨⟨0,by omega⟩⟩
  rw [normalized,oddMinimum,← minimum_one_eq_two cube_two,cube_card]
  push_cast
  congr 1
  have ee : (2:ℝ)*2^(2*m+1)=2^(m+1)*2^(m+1) := by
    rw [← pow_add,← pow_succ']; congr 1; omega
  rw [ee,Real.sqrt_mul_self (by positivity)]

private lemma seed_cost {n t a : ℕ} (ht : 2*t ≤ n)
    (ha : a ≤ 2^n + 2^(n-t-1) + 2^(n-t)) :
    (a:ℝ)/2^n ≤ 1 + 2/(2:ℝ)^t := by
  have hh : (2:ℕ)^(n-t-1) ≤ 2^(n-t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : (a:ℝ) ≤ (2:ℝ)^n + 2*2^(n-t) := by
    exact_mod_cast (show a ≤ 2^n + 2*2^(n-t) by omega)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mpr
  apply hb.trans
  rw [show (2:ℝ)^n=2^(n-t)*2^t by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
  apply le_of_eq
  field_simp

/-- The ordinary minimum in binary dimension `2m+1` is `(1+o(1))2^(m+1)`. -/
theorem odd_minimum_limit :
    Tendsto (fun m => (oddMinimum m : ℝ)/2^(m+1)) atTop (𝓝 1) := by
  obtain ⟨c,hlo,hc⟩ := parity_limit_ge_one (ZMod 2) (by decide) false (g:=2) (by decide) 1
  have hall := hc.congr normalize
  choose n hn S hS hcard using sparse_odd_seeds
  have hm : Tendsto (fun r => n r - 1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b,?_⟩
    intro r hr
    have h := hn r
    have hpow := Nat.lt_pow_self (n:=r) (show 1 < 2 by decide)
    omega
  have hg : Tendsto (fun r : ℕ => (2:ℕ)^r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun r hr => hr.trans (Nat.le_of_lt (Nat.lt_pow_self (by decide)))⟩
  have hsmall : Tendsto (fun r : ℕ => (2:ℝ)/2^((2:ℕ)^r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hg)
  have hhi : c ≤ 1 := by
    apply le_of_tendsto_of_tendsto' (hall.comp hm)
      (by simpa using (tendsto_const_nhds (x := (1:ℝ))).add hsmall)
    intro r
    change (oddMinimum (n r-1) : ℝ)/2^(n r-1+1) ≤ 1+2/(2:ℝ)^((2:ℕ)^r)
    have hp : 0 < (2:ℕ)^r := by positivity
    have hn' := hn r
    rw [Nat.sub_add_cancel (by omega)]
    exact seed_cost hn' ((minimum_le (hS r)).trans (hcard r))
  rwa [show c=1 from le_antisymm hhi hlo] at hall

#print axioms Green33AllOddBinaryBases.odd_minimum_limit


open Finset Green33Hyperbola Green33AffineSecants Green33MultiplicityGraphLift Green40
open scoped Classical

/-- In every odd redundancy there is a binary linear covering code of radius two.
Its length is the ordinary basis minimum in that syndrome dimension. -/
theorem odd_covering_codes (m : ℕ) :
    ∃ V : Submodule (ZMod 2) (𝔽₂ (oddMinimum m)),
      IsCoveringSubspace (oddMinimum m) 2 V ∧
      Nat.card (𝔽₂ (oddMinimum m) ⧸ V) = 2^(2*m+1) := by
  obtain ⟨S,hS,sz⟩ := exists_minimum false (show 1 ≤ Fintype.card (Cube (2*m+1)) from Fintype.card_pos)
  have hc := covering_kernel S hS
  rwa [show S.card=oddMinimum m from sz] at hc

/-- A parabola with one additional point determines every direction using
asymptotically the counting minimum, in every binary field of odd degree. -/
theorem odd_binary_planes (m : ℕ) (F : Type*) [Field F] [Fintype F] [CharP F 2]
    (ord : Fintype.card F=2^(2*m+1)) : ∃ P : Finset (F×F),
    P.card=oddMinimum m+1 ∧ directions P=univ ∧ (P.filter (fun w => w.2≠w.1^2)).card=1 := by
  obtain ⟨S,hS,sz⟩ := exists_minimum false (show 1 ≤ Fintype.card (Cube (2*m+1)) from Fintype.card_pos)
  have cov := cover_of_basis cube_two hS
  obtain ⟨e⟩ := elementary_equiv (cube_two (n:=2*m+1)) (fun x : F => CharTwo.add_self_eq_zero x)
    ((cube_card (2*m+1)).trans ord.symm)
  obtain ⟨P,card,full,off⟩ := one_corner _ (rainbow_cover (transport_rainbow e (show Rainbow S id from cov)))
  rw [card_map,sz] at card
  exact ⟨P,card,directions_full full,off⟩

private lemma inv_scale : Tendsto (fun m : ℕ => (1:ℝ)/2^(m+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1))

/-- Plane cardinalities in the field-order normalization of Granville's question. -/
theorem odd_plane_limit :
    Tendsto (fun m : ℕ => ((oddMinimum m : ℝ)+1)/Real.sqrt ((2:ℝ)^(2*m+1)))
      atTop (𝓝 (Real.sqrt 2)) := by
  have h := (odd_minimum_limit.add inv_scale).mul_const (Real.sqrt 2)
  rw [add_zero,one_mul] at h
  apply h.congr
  intro m
  have hs : Real.sqrt ((2:ℝ)^(2*m+1))*Real.sqrt 2=2^(m+1) := by
    rw [← Real.sqrt_mul (by positivity), ←pow_succ,
      show 2*m+1+1=(m+1)*2 by omega,pow_mul,Real.sqrt_sq (by positivity)]
  change ((oddMinimum m:ℝ)/2^(m+1)+1/2^(m+1))*Real.sqrt 2=_
  rw [←add_div,←hs]
  field_simp

#print axioms Green33AllOddBinaryBases.odd_covering_codes
#print axioms Green33AllOddBinaryBases.odd_binary_planes
#print axioms Green33AllOddBinaryBases.odd_plane_limit


/-- The radius-two ball volume divided by the number of cosets tends to one,
for the covering codes above at every odd redundancy. -/
theorem odd_covering_density :
    Tendsto (fun m : ℕ => (Nat.card (hammingBall (oddMinimum m) 2) : ℝ)/2^(2*m+1))
      atTop (𝓝 1) := by
  have hi := ((odd_minimum_limit.mul odd_minimum_limit).add (odd_minimum_limit.mul inv_scale)).add
    ((inv_scale.mul inv_scale).const_mul 2)
  simp only [mul_one,mul_zero,add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
  · intro m
    obtain ⟨V,cov,card⟩ := odd_covering_codes m
    have h := ball_lower V cov
    rw [card] at h
    change (1:ℝ) ≤ _
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast h
  · intro m
    have hu : 2*(Nat.card (hammingBall (oddMinimum m) 2):ℝ) ≤
        (oddMinimum m:ℝ)^2 + oddMinimum m + 2 := by exact_mod_cast ball_upper (oddMinimum m)
    have hd : (2:ℝ)^(m+1)*(2:ℝ)^(m+1)=2^(2*m+1)*2 := by
      rw [←pow_add,←pow_succ]; congr 1; omega
    change _ ≤ (oddMinimum m:ℝ)/2^(m+1)*((oddMinimum m:ℝ)/2^(m+1))+
      (oddMinimum m:ℝ)/2^(m+1)*(1/2^(m+1)) + 2*((1/2^(m+1))*(1/2^(m+1)))
    rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,mul_div_assoc',←add_div,hd]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)^(2*m+1) by positivity)]

#print axioms Green33AllOddBinaryBases.odd_covering_density

end Green33AllOddBinaryBases
