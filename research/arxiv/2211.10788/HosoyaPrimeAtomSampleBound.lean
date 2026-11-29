import HosoyaPrimeAtomResidues
import HosoyaPrimeAtomFrequencies

/-! The frequency lost from the sifted residue classes is bounded by the
incidence of large common primes. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset Filter Topology Real IndexDivisors ShiftedGcdLaw ShiftedPrimeTails
open CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

theorem sample_count {A a k : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (lt : a<A)
    (au : a.Coprime A) (pad : k^2∣A) (kp : 0<k) (c r d B x : ℕ)
    (localHit : clipped A c r d a=k) :
    (inClasses x (A*roughProduct A B) (candidates A a c B)).card ≤
      (exactSeeds x c r d k).card+tailCount x c r d B := by
  let L := x.primesLE.filter fun p => ((commonPrimes c r d p).filter (B≤·)).Nonempty
  have lg : L.card≤tailCount x c r d B := by
    unfold tailCount
    calc
      _ = ∑ _p∈L,1 := by simp
      _ ≤ ∑ p∈L,((commonPrimes c r d p).filter (B≤·)).card :=
        sum_le_sum fun p hp => card_pos.mpr (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)
  have sub : inClasses x (A*roughProduct A B) (candidates A a c B)⊆exactSeeds x c r d k∪L := by
    intro p hp
    obtain ⟨pr,hit⟩ := mem_filter.mp hp
    rcases candidate_good ap ret lt au pad kp (Nat.mem_primesLE.mp pr).2 localHit hit with eq|⟨q,hq,big⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨pr,eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨pr,q,mem_filter.mpr ⟨hq,big⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left lg _))

theorem atom_lower_estimate (bv : BombieriVinogradov) :
    ∀ᶠ K : ℕ in atTop,∀ {A a k c r d : ℕ},0<A → A∣Nat.fib A → a<A →
      a.Coprime A → k^2∣A → 0<k → 0<d → clipped A c r d a=k →
      ((candidates A a c (K^2)).card:ℝ)/(A*roughProduct A (K^2)).totient ≤
        law c r d k+((d:ℝ)+1)*rankTail K := by
  filter_upwards [tail_estimate] with K estimate
  intro A a k c r d ap ret lt au pad kp dp localHit
  let B := K^2
  let M := A*roughProduct A B
  let S := candidates A a c B
  have mp : 0<M := Nat.mul_pos ap (roughProduct_pos A B)
  have sub : S⊆reduced M := by
    intro v hv
    obtain ⟨small,unit,_⟩ := candidate_properties ap au hv
    exact mem_filter.mpr ⟨mem_range.mpr small,unit⟩
  have noise := (distributionError_limit bv).const_mul ((d:ℝ)+1) |>.add
    (mesh_error.const_mul (noiseConstant d))
  simp only [mul_zero,add_zero] at noise
  have lim := ((atom_frequency bv c r d k dp).add (tendsto_const_nhds (x:=((d:ℝ)+1)*rankTail K))).add noise
  rw [add_zero] at lim
  apply le_of_tendsto_of_tendsto (residue_frequency bv mp S sub) lim
  filter_upwards [mesh_top.eventually_ge_atTop 64,eventually_ge_atTop c,eventually_ge_atTop (r*r),
    eventually_ge_atTop 2] with x ht hc hr hx
  have pp : 0<(x.primeCounting:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega)
  have h : ((inClasses x M S).card:ℝ) ≤ ((exactSeeds x c r d k).card:ℝ)+tailCount x c r d B := by
    exact_mod_cast sample_count ap ret lt au pad kp c r d B x localHit
  have t := estimate x c r d hc (Nat.le_sqrt.mpr hr) dp ht
  calc
    _ ≤ (((exactSeeds x c r d k).card:ℝ)+(((d:ℝ)+1)*(x.primeCounting*rankTail K+distributionError x)+
        noiseConstant d*(((x:ℝ)+1)/(mesh x:ℝ))))/x.primeCounting :=
      div_le_div_of_nonneg_right (h.trans (add_le_add (le_refl _) t)) pp.le
    _ = _ := by
      field_simp [pp.ne'];ring

#print axioms sample_count
#print axioms atom_lower_estimate
end
end Arxiv.«2211.10788».PrimeGcdAtoms
