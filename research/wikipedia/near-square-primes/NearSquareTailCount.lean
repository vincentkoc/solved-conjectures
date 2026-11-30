import NearSquareFiniteSieve
import Mathlib.NumberTheory.Chebyshev

/-! # Uniform loss on removing a finite prime-square sieve -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

def cutoff (K : ℕ) : Finset Nat.Primes := (range (K+1)).subtype Nat.Prime

@[simp] theorem mem_cutoff (K : ℕ) (p : Nat.Primes) : p ∈ cutoff K ↔ (p:ℕ) ≤ K := by
  exact (Finset.mem_subtype (p := Nat.Prime) (s := range (K+1)) (a := ⟨p.val,p.prop⟩)).trans
    (mem_range.trans Nat.lt_succ_iff)

def exactSet (d a N : ℕ) := (range N).filter (fun n => Squarefree (value d a n))

theorem exact_subset (d a N : ℕ) (P : Finset Nat.Primes) : exactSet d a N ⊆ sift d a P N := by
  intro n hn
  obtain ⟨hn,hs⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,fun p _ => by
    simpa only [pow_two] using (Nat.squarefree_iff_prime_squarefree.mp hs) p.val p.prop⟩

def divisibleSet (B p : ℕ) := (range B).filter (fun n => p^2 ∣ n^2+1)

theorem divisible_count (B p : ℕ) (hp : p.Prime) :
    (divisibleSet B p).card ≤ 2*(B/p^2+1) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have heq : divisibleSet B p = periodicSet (roots p) B := by
    ext n
    simp only [divisibleSet,periodicSet,mem_filter,mem_roots]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  rw [heq,mul_comm]
  exact (periodic_bounds (roots p) B).2.trans (Nat.mul_le_mul_left _ (local_count_le_two hp))

theorem prime_le_input {p m : ℕ} (hp : p.Prime) (h : p^2 ∣ m^2+1) : p ≤ m := by
  by_contra! hm
  have le := Nat.le_of_dvd (by positivity : 0 < m^2+1) h
  have hsq : (m+1)^2 ≤ p^2 := Nat.pow_le_pow_left hm 2
  have hp2 := hp.two_le
  nlinarith

/-- For a progression, inject discarded inputs into the union of the large prime-square classes. -/
theorem discarded_count {d : ℕ} (hd : 0<d) (a N K : ℕ) :
    ((sift d a (cutoff K) N) \ (exactSet d a N)).card ≤
      ∑ p ∈ ((d*N+a).primesLE.filter (K < ·)), (divisibleSet (d*N+a) p).card := by
  let T := (d*N+a).primesLE.filter (K < ·)
  let f := fun n : ℕ => d*n+a
  have hi : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)
  have hm : Set.MapsTo f (↑(sift d a (cutoff K) N \ exactSet d a N) : Set _)
      (↑(T.biUnion (divisibleSet (d*N+a))) : Set _) := by
    intro n hn
    obtain ⟨hs,hnz⟩ := mem_sdiff.mp hn
    obtain ⟨hlt,hfinite⟩ := mem_filter.mp hs
    have hz : ¬ Squarefree (value d a n) := fun h => hnz (mem_filter.mpr ⟨hlt,h⟩)
    rw [Nat.squarefree_iff_prime_squarefree] at hz
    push Not at hz
    obtain ⟨p,hp,hbad⟩ := hz
    have hb : p^2 ∣ (f n)^2+1 := by simpa [f,value,pow_two] using hbad
    have hsmall : K < p := by
      by_contra! h
      exact hfinite ⟨p,hp⟩ ((mem_cutoff _ _).mpr h) hb
    have hfn : f n < d*N+a := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (mem_range.mp hlt) hd) a
    apply mem_biUnion.mpr
    refine ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(prime_le_input hp hb).trans hfn.le,hp⟩,hsmall⟩,?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr hfn,hb⟩
  exact (Finset.card_le_card_of_injOn f hm hi.injOn).trans Finset.card_biUnion_le

/-- Telescoping an integral majorant gives an elementary reciprocal-square tail. -/
theorem inv_square_tail {T : Finset ℕ} {K B : ℕ} (hK : 0<K) (hT : T ⊆ Ioc K B) :
    ∑ p ∈ T, 1/(p:ℝ)^2 ≤ 1/(K:ℝ) := by
  have aux (j : ℕ) :
      (∑ p ∈ Ioc K (K+j), 1/(p:ℝ)^2) ≤ 1/K - 1/((K+j:ℕ):ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have he : Ioc K (K+(j+1)) = insert (K+j+1) (Ioc K (K+j)) := by
        ext p
        simp only [mem_Ioc,mem_insert]; omega
      rw [he,sum_insert (by simp)]
      have hb : (0:ℝ) < K+j := by positivity
      have tail : 1/((K:ℝ)+j+1)^2 ≤ 1/((K:ℝ)+j)-1/((K:ℝ)+j+1) := by
        field_simp
        nlinarith [sq_nonneg ((K:ℝ)+j)]
      push_cast at ih ⊢
      simp only [← add_assoc] at *
      linarith
  have hsub : T ⊆ Ioc K (K+B) := fun p hp => mem_Ioc.mpr ⟨(mem_Ioc.mp (hT hp)).1,
    (mem_Ioc.mp (hT hp)).2.trans (by omega)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((aux B).trans (sub_le_self _ (by positivity)))

/-- A finite uniform truncation error for the actual values on each progression. -/
theorem truncation_error {d : ℕ} (hd : 0<d) (a N : ℕ) {K : ℕ} (hK : 0<K) :
    ((sift d a (cutoff K) N).card:ℝ) ≤ (exactSet d a N).card +
      2*((d*N+a:ℕ):ℝ)/K + 2*((d*N+a).primeCounting:ℝ) := by
  let B := d*N+a
  let T := B.primesLE.filter (K < ·)
  have hsub : T ⊆ Ioc K B := fun _ hp =>
    mem_Ioc.mpr ⟨(mem_filter.mp hp).2,Nat.le_of_mem_primesLE (mem_filter.mp hp).1⟩
  have hcard : T.card ≤ B.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card (filter_subset _ _)
  have hu (p : ℕ) (hp : p ∈ T) : ((divisibleSet B p).card:ℝ) ≤
      (2*(B:ℝ))*(1/(p:ℝ)^2)+2 := by
    have h := divisible_count B p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    have h' : ((divisibleSet B p).card:ℝ) ≤ 2*(((B/p^2:ℕ):ℝ)+1) := by exact_mod_cast h
    have hh : ((B/p^2:ℕ):ℝ) ≤ (B:ℝ)/(p:ℝ)^2 := by
      calc
        _ ≤ (B:ℝ)/((p^2:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; rfl
    linarith only [h',hh, show (B:ℝ)/(p:ℝ)^2=(B:ℝ)*(1/(p:ℝ)^2) by ring]
  have hdiff := discarded_count hd a N K
  change _ ≤ ∑ p ∈ T, (divisibleSet B p).card at hdiff
  rw [Finset.card_sdiff_of_subset (exact_subset d a N (cutoff K))] at hdiff
  have hnat : (sift d a (cutoff K) N).card ≤ (exactSet d a N).card + ∑ p ∈ T, (divisibleSet B p).card := by omega
  have hreal : ((sift d a (cutoff K) N).card:ℝ) ≤ (exactSet d a N).card +
      ∑ p ∈ T, ((divisibleSet B p).card:ℝ) := by exact_mod_cast hnat
  have hsum := Finset.sum_le_sum hu
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hsum
  have htail := mul_le_mul_of_nonneg_left (inv_square_tail hK hsub) (by positivity : 0 ≤ 2*(B:ℝ))
  have hc : (T.card:ℝ) ≤ B.primeCounting := by exact_mod_cast hcard
  change _ ≤ _ + 2*(B:ℝ)/K + 2*(B.primeCounting:ℝ)
  linarith only [hreal,hsum,htail,hc,show 2*(B:ℝ)/(K:ℝ)=2*(B:ℝ)*(1/(K:ℝ)) by ring]

theorem prime_fraction_zero :
    Tendsto (fun n : ℕ => (n.primeCounting:ℝ)/n) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hlim : Tendsto (fun n : ℕ => (Real.log 4 + 1)/Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [h,eventually_gt_atTop 0] with n hn hn0
  rw [Nat.floor_natCast] at hn
  apply (div_le_iff₀ (by exact_mod_cast hn0 : (0:ℝ)<n)).mpr
  calc
    _ ≤ (Real.log 4 + 1) * (n:ℝ) / Real.log n := hn
    _ = _ := by ring

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mem_cutoff
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.exact_subset
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.divisible_count
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.prime_le_input
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.discarded_count
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.inv_square_tail
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.truncation_error
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.prime_fraction_zero
