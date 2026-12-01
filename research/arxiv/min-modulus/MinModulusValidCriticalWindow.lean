import MinModulusPoissonLimits

/-! The critical probability of Fonollosa's original validity predicate for uniform residue sets. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset Filter RandomValidity Function
open scoped Topology

theorem valid_injective {n p : ℕ} {x : Fin n → ZMod p} (valid : indexedValid x) : Injective x := by
  classical
  intro i j eq
  by_contra ne
  let f (l : Fin n) : ℕ := (if l=i then 0 else 1) + (if l=j then 1 else 0)
  have balance (l) : f l + (if l=i then 1 else 0) = 1 + (if l=j then 1 else 0) := by
    by_cases a : l=i <;> by_cases b : l=j <;> simp [f,a,b,ne,Ne.symm ne]
  have sz := sum_congr (s₁:=univ) rfl (fun l _ => balance l)
  simp [sum_add_distrib] at sz
  have weighted (l) : (f l : ZMod p)*x l + (if l=i then x l else 0) =
      x l + (if l=j then x l else 0) := by
    by_cases a : l=i <;> by_cases b : l=j <;> (simp [f,a,b,ne,Ne.symm ne]; try ring)
  have sums := sum_congr (s₁:=univ) rfl (fun l _ => weighted l)
  simp [sum_add_distrib,eq] at sums
  have hi := valid f (by omega) sums i
  simp [f,ne] at hi

theorem no_collision {n p : ℕ} (hp : n<p) (x : Fin n → ZMod p) :
    (collisions x).card=0 ↔ indexedValid x := by
  classical
  have pos : 0 < (collisions x).card ↔ ¬ indexedValid x := by
    rw [bad_iff_hit hp, card_pos]
    simp [Finset.Nonempty,collisions]
  exact ⟨fun z => Classical.byContradiction (fun bad => by have := pos.mpr bad; omega),
    fun good => Nat.eq_zero_of_not_pos (fun positive => pos.mp positive good)⟩

theorem zero_labels {n p : ℕ} [Fact p.Prime] (hp : n<p) :
    (univ.filter fun x : Fin n → ZMod p => (collisions x).card=0) =
      labelled n (validSets n p) := by
  classical
  ext x
  rw [mem_filter, and_iff_right (mem_univ _), no_collision hp]
  refine ⟨fun val => ?_, fun hx => valid_labelling hx⟩
  let e : Fin n ↪ ZMod p := ⟨x, valid_injective val⟩
  let A := univ.map e
  have orig := (indexed_iff e).mpr val
  have inA : A ∈ validSets n p := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,by simp [A]⟩,orig⟩
  apply mem_biUnion.mpr
  refine ⟨A,inA,mem_filter.mpr ⟨mem_univ _,valid_injective val,?_⟩⟩
  simp [A,e,supportSet,map_eq_image]

theorem exact_zero_fraction {n p : ℕ} [Fact p.Prime] (hp : n<p) :
    pointFraction 0 n p = validFraction n p * ((p.descFactorial n:ℝ)/(p:ℝ)^n) := by
  classical
  have h := labelled_count (validSets n p) (fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2)
  rw [pointFraction,zero_labels hp,h,validFraction,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hn : (p.choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hp.le).ne'
  field_simp

theorem label_factor (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) :
    Tendsto (fun n => ((p n).val.descFactorial n : ℝ)/((p n).val:ℝ)^n) atTop (𝓝 1) := by
  have tiny := polynomial_over_prime p h 2
  have err : Tendsto (fun n => 1 - ((p n).val.descFactorial n:ℝ)/((p n).val:ℝ)^n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ tiny
    · filter_upwards with n
      have pp : 0 < ((p n).val:ℝ) := by exact_mod_cast (p n).prop.pos
      apply sub_nonneg.mpr
      apply (div_le_one (pow_pos pp _)).mpr
      exact_mod_cast Nat.descFactorial_le_pow _ _
    · filter_upwards [eventually_modulus p h 0] with n hn
      have pp : 0 < ((p n).val:ℝ) := by exact_mod_cast (p n).prop.pos
      have loss := distinct_sample_loss (p:=(p n).val) (n:=n) (by omega)
      have powpos := pow_pos pp n
      rw [le_div_iff₀ pp]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr (show ((p n).val.descFactorial n:ℝ) ≤ ((p n).val:ℝ)^n by exact_mod_cast Nat.descFactorial_le_pow _ _)) pp.le]
  simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub err

theorem original (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) :
    Tendsto (fun n => primeFraction n (p n)) atTop (𝓝 (Real.exp (-rate))) := by
  have lim := (point_limit p h 0).div (label_factor p h) one_ne_zero
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_modulus p h 0] with n hn
  let : Fact (p n).val.Prime := ⟨(p n).prop⟩
  have hp : n<(p n).val := by omega
  have hd : 0 < ((p n).val.descFactorial n:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hp.le
  change pointFraction 0 n (p n).val / (((p n).val.descFactorial n:ℝ)/((p n).val:ℝ)^n) = validFraction n (p n).val
  have pp : (0:ℝ) < (p n).val := by exact_mod_cast (p n).prop.pos
  rw [exact_zero_fraction hp, mul_div_cancel_right₀ _ (div_pos hd (pow_pos pp n)).ne']

#print axioms Arxiv.«2607.08366».CriticalProfiles.valid_injective
#print axioms Arxiv.«2607.08366».CriticalProfiles.no_collision
#print axioms Arxiv.«2607.08366».CriticalProfiles.zero_labels
#print axioms Arxiv.«2607.08366».CriticalProfiles.exact_zero_fraction
#print axioms Arxiv.«2607.08366».CriticalProfiles.label_factor
#print axioms Arxiv.«2607.08366».CriticalProfiles.original

end Arxiv.«2607.08366».CriticalProfiles
