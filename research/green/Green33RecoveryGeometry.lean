import Green33RecoveryPhysical

/-! Near-full critical bases give a dense family of low-overlap checks. -/
open Finset Filter Green33KernelLaw Green33TailEnergy Green33TranslateOverlap
open scoped BigOperators Topology Pointwise
namespace Green33LiftRecovery
variable {ι : Type*} {l : Filter ι}

/-- Normalized missing rows, low-degree vertices, and the finite costs
in the recovery bound all vanish along every near-full critical sequence. -/
theorem geometric_errors (n m : ι → ℕ+) (T : ∀ i,Finset (ZMod (n i)))
    (π : ∀ i,ZMod (n i) →+ ZMod (m i)) (onto : ∀ i,Function.Surjective (π i))
    (K : ℕ) (degree : ∀ i,Fintype.card (π i).ker=K) (h : ι → ℕ)
    (grow : Tendsto (fun i => (n i).val) l atTop)
    (crit : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (n i)) l (𝓝 (Real.sqrt 2)))
    (dense : Tendsto (fun i => ((T i+T i).card : ℝ)/(n i : ℝ)) l (𝓝 1))
    (err : Tendsto (fun i => (h i : ℝ)/(n i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i => ((labelRows (π i) (T i))ᶜ.card : ℝ)/(n i : ℝ)) l (𝓝 0) ∧
    Tendsto (fun i => (fewRows (π i) (T i) : ℝ)/(T i).card) l (𝓝 0) ∧
    Tendsto (fun i => K*(maxDifference (T i) : ℝ)/(T i).card) l (𝓝 0) ∧
    Tendsto (fun i => ((h i+omissions (π i) (T i) : ℕ) : ℝ)/((T i).card : ℝ)^2) l (𝓝 0) := by
  obtain ⟨lin,sq⟩ := card_limits n (fun i => (T i).card) grow crit
  have np (i : ι) : 0<(n i : ℝ) := by exact_mod_cast (n i).property
  have root (i : ι) : 0<Real.sqrt (n i) := Real.sqrt_pos.mpr (np i)
  have trim := trim_limit n m T π K (fun i => (degree i).le) grow crit dense
  have omit_lim : Tendsto (fun i => (omissions (π i) (T i) : ℝ)/(n i : ℝ)) l (𝓝 0) := by
    have lim := lin.add (trim.mul crit)
    simp only [zero_mul,add_zero] at lim
    apply lim.congr
    intro i
    simp only [omissions,inactive_card,Nat.cast_add,Nat.cast_mul,add_div,div_mul_div_comm,
      Real.mul_self_sqrt (np i).le]
  have hole_lim : Tendsto (fun i => ((T i+T i)ᶜ.card : ℝ)/(n i : ℝ)) l (𝓝 0) := by
    have lim := dense.const_sub 1
    rw [sub_self] at lim
    apply lim.congr
    intro i
    have h := card_add_card_compl (T i+T i)
    rw [ZMod.card] at h
    have eq : ((T i+T i).card:ℝ)+(T i+T i)ᶜ.card=(n i : ℝ) := by exact_mod_cast h
    field_simp
    linarith
  have pair_lim : Tendsto (fun i => ((T i).card.choose 2 : ℝ)/(n i : ℝ)) l (𝓝 1) := by
    have lim := (sq.sub lin).div_const 2
    norm_num at lim
    apply lim.congr
    intro i
    rw [Nat.cast_choose_two]; ring
  have rows : Tendsto (fun i => ((labelRows (π i) (T i))ᶜ.card : ℝ)/(n i : ℝ)) l (𝓝 0) := by
    have hi := (pair_lim.sub_const 1).add ((hole_lim.add omit_lim).const_mul ((K:ℝ)+1))
    simp only [sub_self,add_zero,mul_zero] at hi
    apply squeeze_zero (fun i => by positivity) _ hi
    intro i
    have b := physical_row_budget (π i) (onto i) (T i)
    rw [degree i] at b
    have cap : ((labelRows (π i) (T i))ᶜ.card : ℝ)+(n i:ℝ) ≤ (T i).card.choose 2+((K:ℝ)+1)*((T i+T i)ᶜ.card+omissions (π i) (T i) : ℝ) := by exact_mod_cast b
    change _/(n i:ℝ) ≤ _/(n i:ℝ)-1+_*(_/(n i:ℝ)+_/(n i:ℝ))
    field_simp
    linarith
  refine ⟨rows,?_,?_,?_⟩
  · have lim : Tendsto (fun i => (fewRows (π i) (T i):ℝ)*(T i).card/(n i:ℝ)) l (𝓝 0) := by
      have hi := ((sq.const_mul 2).sub_const 4).add (rows.const_mul (4*K:ℝ))
      norm_num at hi
      apply squeeze_zero (fun i => by positivity) _ hi
      intro i
      have b := few_budget (π i) (onto i) (T i)
      rw [degree i] at b
      have cap : (fewRows (π i) (T i):ℝ)*(T i).card+4*(n i:ℝ) ≤ 2*((T i).card:ℝ)^2+4*(K:ℝ)*(labelRows (π i) (T i))ᶜ.card := by exact_mod_cast b
      change _/(n i:ℝ) ≤ 2*(_/(n i:ℝ))-4+_*(_/(n i:ℝ))
      field_simp
      linarith
    have h := lim.div sq (by norm_num)
    rw [zero_div] at h
    apply h.congr
    intro i
    change (_/(n i:ℝ))/(_/(n i:ℝ))=_
    rw [div_div_div_cancel_right₀ (np i).ne']
    by_cases z : (T i).card=0
    · simp [z]
    · field_simp
  · have diff := vanishing_max_difference n T grow crit dense
    have hh := (diff.div crit (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))).const_mul (K:ℝ)
    simp only [zero_div,mul_zero] at hh
    apply hh.congr
    intro i
    change _*((_/Real.sqrt (n i))/(_/Real.sqrt (n i)))=_
    rw [div_div_div_cancel_right₀ (root i).ne',mul_div_assoc]
  · have hh := (err.add omit_lim).div sq (by norm_num)
    simp only [add_zero,zero_div] at hh
    apply hh.congr
    intro i
    change (_/(n i:ℝ)+_/(n i:ℝ))/(_/(n i:ℝ))=_
    rw [←add_div,div_div_div_cancel_right₀ (np i).ne',Nat.cast_add]
#print axioms geometric_errors
end Green33LiftRecovery
