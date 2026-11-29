import CunninghamSelbergSieve

/-! An upper sieve for the two prime progressions attached to a Fibonacci return rank. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

def progressionPrimes (z A W N : ℕ) : Finset ℕ :=
  (range N).filter fun k => z < A+W*k ∧ (A+W*k).Prime

/-- A prime progression avoiding all the small prime divisors of its step. -/
theorem progression_prime_count {z A W N : ℕ} (hz : 1<z) (hN : (z^4)^4 ≤ N)
    (hw : ∀ p ∈ z.primesLE \ {2}, ¬p∣W) :
    ((progressionPrimes z A W N).card:ℝ)*Real.log ((z:ℝ)+1) ≤ 12*N := by
  classical
  have hE : ({2}:Finset ℕ) ⊆ z.primesLE := by
    simpa only [singleton_subset_iff] using Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have hr (p : ℕ) (hp : p∈z.primesLE \ {2}) :
      2*1<p ∧ Set.InjOn (fun i : ℕ => (2:ZMod p)^i) (↑({0}:Finset ℕ)) := by
    obtain ⟨inP,ne⟩ := mem_sdiff.mp hp
    have h := (Nat.prime_of_mem_primesLE inP).two_le
    simp only [mem_singleton] at ne
    refine ⟨by omega,?_⟩
    intro a ha b hb _
    simpa using (show a=0 from by simpa using ha).trans (show b=0 from by simpa using hb).symm
  have s := CunninghamChain.finite_affine_iterate_sieve_bound true {0} {2} A W
    (N:=N) (k:=1) (by simp) (by decide) hz hE hw hr (by simpa using hN)
  norm_num [progressionPrimes,CunninghamChain.firstKindTerm] at s ⊢
  exact s

/-- Prime values in either of the two progressions. The set contains the prime values
themselves, so repeated parameterizations only decrease its size. -/
def shiftedCandidates (z q N : ℕ) : Finset ℕ :=
  ((progressionPrimes z (q-1) q N).image (fun k => q-1+q*k)) ∪
  ((progressionPrimes z (q+1) q N).image (fun k => q+1+q*k))

theorem shifted_candidates_count {z q N : ℕ} (hz : 1<z) (hq : q.Prime)
    (above : z<q) (hN : (z^4)^4 ≤ N) :
    ((shiftedCandidates z q N).card:ℝ)*Real.log ((z:ℝ)+1) ≤ 24*N := by
  have safe (p : ℕ) (hp : p∈z.primesLE \ {2}) : ¬p∣q := by
    have h := (mem_sdiff.mp hp).1
    have le := Nat.le_of_mem_primesLE h
    intro d
    have eq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesLE h) hq).mp d
    omega
  have lo := progression_prime_count (A:=q-1) hz hN safe
  have hi := progression_prime_count (A:=q+1) hz hN safe
  have size : (shiftedCandidates z q N).card ≤
      (progressionPrimes z (q-1) q N).card + (progressionPrimes z (q+1) q N).card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have non := Real.log_nonneg (show 1≤(z:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) z])
  have sc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (_:ℝ)≤_) non
  push_cast at sc
  linarith only [lo,hi,sc]

/-- A prime less than Y in either residue class is present when the progression length
covers the possible quotients. The lower endpoint is positive in both progressions. -/
theorem mem_shifted_candidates {z q N Y p : ℕ} (qp : 0<q) (above : z+1<q)
    (hN : Y/q<N) (hp : p.Prime) (small : p<Y) (hd : q∣p-1 ∨ q∣p+1) :
    p∈shiftedCandidates z q N := by
  have two := hp.two_le
  have index {k : ℕ} (h : q*k≤Y) : k<N :=
    lt_of_le_of_lt ((Nat.le_div_iff_mul_le qp).mpr (by simpa [Nat.mul_comm] using h)) hN
  rcases hd with ⟨k,hk⟩|⟨k,hk⟩
  · cases k with
    | zero => simp at hk; omega
    | succ k =>
      rw [Nat.mul_succ] at hk
      have val : q+1+q*k=p := by omega
      refine mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (index (by omega)),?_⟩,val⟩)
      rw [val];exact ⟨by omega,hp⟩
  · cases k with
    | zero => simp at hk
    | succ k =>
      rw [Nat.mul_succ] at hk
      have val : q-1+q*k=p := by omega
      refine mem_union_left _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (index (by omega)),?_⟩,val⟩)
      rw [val];exact ⟨by omega,hp⟩

def primeBand (W : ℕ) : Finset ℕ := (Ioc W (2*W)).filter Nat.Prime

/-- The same one-residue sieve bounds the number of candidate rank primes in a dyadic band. -/
theorem prime_band_count {z W : ℕ} (hz : 1<z) (above : z≤W) (hW : (z^4)^4 ≤ W) :
    ((primeBand W).card:ℝ)*Real.log ((z:ℝ)+1) ≤ 12*W := by
  let A := progressionPrimes z (W+1) 1 W
  have bound := progression_prime_count (A:=W+1) (W:=1) hz hW (fun p h =>
    (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1).not_dvd_one)
  have sub : primeBand W ⊆ A.image (fun k => W+1+1*k) := by
    intro p hp
    obtain ⟨mem,prime⟩ := mem_filter.mp hp
    obtain ⟨low,high⟩ := mem_Ioc.mp mem
    have eq : W+1+1*(p-(W+1))=p := by omega
    refine mem_image.mpr ⟨p-(W+1),mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,eq⟩
    rw [eq];exact ⟨by omega,prime⟩
  have le := (card_le_card sub).trans card_image_le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) z]))).trans bound

#print axioms prime_band_count

#print axioms shifted_candidates_count
#print axioms mem_shifted_candidates

#print axioms progression_prime_count
end Arxiv.«2211.10788».NeighborRoughGaps
