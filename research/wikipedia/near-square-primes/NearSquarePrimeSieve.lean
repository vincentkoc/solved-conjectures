import NearSquareTailCount

/-! # A finite upper sieve on the prime inputs of n²+1 -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

local instance (p : Nat.Primes) : NeZero (p:ℕ) := ⟨p.prop.ne_zero⟩

def splitBelow (K : ℕ) : Finset Nat.Primes :=
  (cutoff K).filter (fun p : Nat.Primes => (p:ℕ)%4=1)

def avoiding (p : Nat.Primes) : Finset (ZMod (p:ℕ)) := univ.filter (fun x => x^2+1 ≠ 0)

theorem split_avoiding_card (p : Nat.Primes) (hs : (p:ℕ)%4=1) :
    2 + (avoiding p).card = (p:ℕ) := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p.val)).mpr (by omega : (p:ℕ)%4 ≠ 3)
  have hxx : x^2+1=0 := by rw [pow_two,← hx]; simp
  have hn : x ≠ -x := by
    intro h
    have hz : (2:ZMod p.val)*x=0 := by linear_combination h
    have ht : (2:ZMod p.val)≠0 := fun hh => (show p.val ≠ 2 by omega)
      ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p.val).mp hh))
    have := (mul_eq_zero.mp hz).resolve_left ht
    simp [this] at hxx
  have he : (univ.filter fun y : ZMod p.val => y^2+1=0) = {x,-x} := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hy
      have h : y^2=x^2 := by linear_combination hy-hxx
      exact sq_eq_sq_iff_eq_or_eq_neg.mp h
    · rintro (rfl|rfl) <;> simpa using hxx
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod p.val))) (fun y => y^2+1=0)
  rw [he,Finset.card_pair hn,card_univ,ZMod.card] at hc
  exact hc

noncomputable def splitFactor (p : Nat.Primes) : ℝ := 1-2/(p:ℝ)

theorem density_avoiding (P : Finset Nat.Primes) (hs : ∀ p ∈ P, (p:ℕ)%4=1) :
    ∃ S : Finset (ZMod (∏ p ∈ P, (p:ℕ))), (∀ n : ℕ, (n:ZMod (∏ p ∈ P, (p:ℕ))) ∈ S ↔
      ∀ p ∈ P, ¬ (p:ℕ) ∣ n^2+1) ∧ (S.card:ℝ)/(∏ p ∈ P,(p:ℕ) : ℕ) = ∏ p ∈ P, splitFactor p := by
  have hc : Pairwise fun p r : Nat.Primes => (p:ℕ).Coprime (r:ℕ) := fun p r h =>
    (Nat.coprime_primes p.prop r.prop).mpr (fun eq => h (Subtype.ext eq))
  obtain ⟨S,hm,hd⟩ := finite_residue_system (fun p : Nat.Primes => (p:ℕ)) avoiding hc P
  refine ⟨S,fun n => (hm n).trans (forall_congr' fun p => forall_congr' fun _ => ?_),hd.trans ?_⟩
  · simp only [avoiding,mem_filter,mem_univ,true_and]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  · apply Finset.prod_congr rfl
    intro p hp
    have h : (2:ℝ)+(avoiding p).card=(p:ℝ) := by exact_mod_cast split_avoiding_card p (hs p hp)
    have hne : (p:ℝ)≠0 := by exact_mod_cast p.prop.ne_zero
    unfold splitFactor
    field_simp
    linarith

def primeInputs (N : ℕ) := (range N).filter (fun n => Prime (n^2+1))

/-- Each fixed finite sieve acts directly on the conjecture's prime values, allowing small prime values. -/
theorem prime_count_sieve (K : ℕ) :
    ∃ q : ℕ, ∃ S : Finset (ZMod q), 0<q ∧ (S.card:ℝ)/q = ∏ p ∈ splitBelow K, splitFactor p ∧
      ∀ N, (primeInputs N).card ≤ K+(periodicSet S N).card := by
  let P := splitBelow K
  have hs (p : Nat.Primes) (hp : p ∈ P) : (p:ℕ)%4=1 := (Finset.mem_filter.mp (show p ∈ (cutoff K).filter (fun r : Nat.Primes => (r:ℕ)%4=1) from hp)).2
  obtain ⟨S,hm,hd⟩ := density_avoiding P hs
  refine ⟨_,S,Finset.prod_pos (fun p _ => p.prop.pos),hd,?_⟩
  intro N
  have hsub : primeInputs N ⊆ range K ∪ periodicSet S N := by
    intro n hn
    obtain ⟨hlt,hprime⟩ := Finset.mem_filter.mp hn
    by_cases h : n<K
    · exact Finset.mem_union_left _ (mem_range.mpr h)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hlt,(hm n).mpr (fun p hp hdiv => ?_)⟩
      have heq := (Nat.prime_dvd_prime_iff_eq p.prop (Nat.prime_iff.mpr hprime)).mp hdiv
      have hle := (mem_cutoff _ _).mp (mem_filter.mp hp).1
      nlinarith
  exact (Finset.card_le_card hsub).trans (by simpa using (Finset.card_union_le (range K) (periodicSet S N)))

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.split_avoiding_card
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.density_avoiding
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.prime_count_sieve
