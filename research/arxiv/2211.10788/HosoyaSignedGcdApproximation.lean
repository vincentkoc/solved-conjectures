import HosoyaSignedPrimeSamples

/-! An incorrect clipped gcd outside the bounded inputs yields a large common prime. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset SignedPrimeTails PrimeGcdAtoms
open scoped Classical
noncomputable section

def loss (x B : ℕ) (t : Test) := t.c.natAbs+1+signedTail x t.c t.b t.d B

private theorem bad_prime {t : Test} {A B p : ℕ} (pad : t.k^2∣A) (kp : 0<t.k)
    (small : ∀ q : ℕ,q.Prime → q<B → q∣A) (big : t.c.natAbs<p)
    (clip : A.gcd (signedValue t.c t.b t.d p)=t.k) (bad : signedValue t.c t.b t.d p≠t.k) :
    ((primeDivisors t.c t.b t.d p).filter (B≤·)).Nonempty := by
  have dv : t.k∣signedValue t.c t.b t.d p := clip ▸ Nat.gcd_dvd_right A _
  obtain ⟨n,eq⟩ := dv
  have ne : n≠1 := by rintro rfl;simp_all
  obtain ⟨q,pr,qn⟩ := Nat.exists_prime_and_dvd ne
  have mul : t.k*q∣signedValue t.c t.b t.d p := eq ▸ Nat.mul_dvd_mul_left t.k qn
  have qv := (dvd_mul_left q t.k).trans mul
  obtain ⟨left,right⟩ := Nat.dvd_gcd_iff.mp qv
  have pos : 0<(p:ℤ)+t.c := by omega
  have raw : ((p:ℤ)+t.c).toNat=((p:ℤ)+t.c).natAbs := by omega
  refine ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨pr.mem_primeFactors (raw ▸ left) (by omega),right⟩,?_⟩⟩
  by_contra! low
  have into := Nat.dvd_gcd (padded_prime pad pr (small q pr low)) mul
  rw [clip] at into
  have := Nat.le_of_dvd kp into
  nlinarith [pr.two_le]

def misses (A x : ℕ) (t : Test) := x.primesLE.filter fun p =>
  A.gcd (signedValue t.c t.b t.d p)=t.k ∧ signedValue t.c t.b t.d p≠t.k

theorem miss_bound {A B : ℕ} (x : ℕ) (t : Test) (pad : t.k^2∣A) (kp : 0<t.k)
    (small : ∀ q : ℕ,q.Prime → q<B → q∣A) : (misses A x t).card ≤ loss x B t := by
  let L := x.primesLE.filter fun p => ((primeDivisors t.c t.b t.d p).filter (B≤·)).Nonempty
  have sub : misses A x t ⊆ range (t.c.natAbs+1)∪L := by
    intro p hp
    obtain ⟨px,cl,no⟩ := mem_filter.mp hp
    by_cases le : p≤t.c.natAbs
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨px,bad_prime pad kp small (by omega) cl no⟩)
  have l : L.card ≤ signedTail x t.c t.b t.d B := calc
    _ = ∑ _p∈L,1 := by simp
    _ ≤ ∑ p∈L,((primeDivisors t.c t.b t.d p).filter (B≤·)).card :=
      sum_le_sum fun p hp => card_pos.mpr (mem_filter.mp hp).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)
  simpa only [card_range,loss] using
    (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left l _))

theorem sample_bounds (F : Finset Test) (ok : good F) {A B : ℕ} (x : ℕ)
    (pad : ∀ t∈F,t.k^2∣A) (small : ∀ q : ℕ,q.Prime → q<B → q∣A) :
    (seeds F x).card ≤ (localSeeds F A x).card ∧
    (localSeeds F A x).card ≤ (seeds F x).card+∑ t∈F,loss x B t := by
  have sub : seeds F x⊆localSeeds F A x := by
    intro p hp
    obtain ⟨px,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨px,fun t ht => by rw [h t ht,Nat.gcd_eq_right ((dvd_pow_self t.k (by decide : 2≠0)).trans (pad t ht))]⟩
  have cover : localSeeds F A x⊆seeds F x∪F.biUnion (misses A x) := by
    intro p hp
    obtain ⟨px,h⟩ := mem_filter.mp hp
    by_cases yes : hit F p
    · exact mem_union_left _ (mem_filter.mpr ⟨px,yes⟩)
    unfold hit at yes
    push Not at yes
    obtain ⟨t,ht,no⟩ := yes
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨px,h t ht,no⟩⟩)
  exact ⟨card_le_card sub,(card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun t ht => miss_bound x t (pad t ht) (ok t ht).2 small)) _))⟩

#print axioms miss_bound
#print axioms sample_bounds
end
end Arxiv.«2211.10788».SignedPrimeGcd
