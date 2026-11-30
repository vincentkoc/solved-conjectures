import SternSievePopulation
import SternParameterScale

/-! # Almost-prime remainders for every sufficiently large prime -/

open Finset CunninghamChain.BrunBlocks
namespace SternPrime.QuadraticSieve

open scoped Classical in
noncomputable def witnesses (q : ℕ) : Finset ℕ := (range (q.sqrt+1)).filter fun b =>
  0<b ∧ 4*b^2≤q ∧ Nat.IsAtMostAlmostPrime 4100 (q-2*b^2) ∧
  ∀ p : ℕ, p.Prime → p ∣ q-2*b^2 → q<p^4100

theorem sifted_witness {q J t : ℕ} (hq : q.Prime) (big : 4<q)
    (upper : q<(level 4 J)^4100) (ht : t ∈ sifted q (height q) J) (pos : 0<t) :
    6*t ∈ witnesses q := by
  classical
  let Z := level 4 J
  obtain ⟨ltN,clear⟩ := sieve_mem.mp ht
  have size : 144*t^2 ≤ q := (Nat.mul_le_mul_left 144 (Nat.pow_le_pow_left ltN.le 2)).trans
    (height_bounds q).1
  have le : 72*t^2 ≤ q := (Nat.mul_le_mul_right _ (by decide : 72≤144)).trans size
  have eq : 2*(6*t)^2=72*t^2 := by ring
  have rough {p : ℕ} (hp : p.Prime) (hd : p ∣ q-2*(6*t)^2) : Z < p := by
    by_contra! h
    by_cases small : p ≤ 4
    · have bad4 : p≠4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
      have dp : p=2 ∨ p=3 := by have := hp.two_le; omega
      have c : p ∣ 72*t^2 := by rcases dp with rfl|rfl <;> exact dvd_mul_of_dvd_left (by decide) _
      rw [eq] at hd
      have d := dvd_add hd c
      rw [Nat.sub_add_cancel le] at d
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp d
      omega
    · exact clear p hp (by omega) h ((subtract_hit hp le).mp hd)
  have z1 : 1<Z := (by decide : 1<4).trans_le (scale_bounds J).2.2
  have ne : q-2*(6*t)^2 ≠ 0 := by
    rw [eq]
    have hp : 0<t^2 := by positivity
    omega
  have factors := rough_factor_count z1 ne ((Nat.sub_le q _).trans upper.le) (fun p hp hd => rough hp hd)
  change 6*t ∈ (range _).filter _
  apply mem_filter.mpr
  have sq : (6*t)^2≤q := by nlinarith only [size,Nat.zero_le (t^2)]
  exact ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr sq)),by omega,
    by convert size using 1 <;> ring,factors,fun p hp hd =>
      upper.trans_le (Nat.pow_le_pow_left (rough hp hd).le _)⟩

theorem witness_comparison {q J : ℕ} (hq : q.Prime) (big : 4<q)
    (h2 : q<(level 4 J)^4100) :
    ((sifted q (height q) J).card:ℝ)-1 ≤ (witnesses q).card := by
  classical
  let S := sifted q (height q) J
  have cnt : (S.erase 0).card ≤ (witnesses q).card := by
    refine card_le_card_of_injOn (fun t => 6*t) ?_ ?_
    · intro t ht
      exact sifted_witness hq big h2 (mem_erase.mp ht).2 (Nat.pos_of_ne_zero (mem_erase.mp ht).1)
    · intro a _ b _ h; dsimp at h; omega
  have sub : S ⊆ insert 0 (S.erase 0) := fun t ht => by
    by_cases eq : t=0
    · simp [eq]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨eq,ht⟩)
  have tot := (card_le_card sub).trans (card_insert_le _ _)
  have nn : S.card≤(witnesses q).card+1 := by omega
  exact sub_le_iff_le_add.mpr (by exact_mod_cast nn)

theorem original_population {q : ℕ} (hq : q.Prime) (large : 144*(4^1024)^2 ≤ q) :
    ∃ J, (level 4 J)^1024 ≤ height q ∧ q<(level 4 J)^4100 ∧
      (height q:ℝ) ≤ 4*(2^J:ℝ)^72*(witnesses q).card := by
  classical
  have big : 4<q := (show 4<144*(4^1024)^2 by
    have h : 0<(4^1024:ℕ)^2 := by positivity
    omega).trans_le large
  obtain ⟨J,h1,h2⟩ := parameter_scale large
  have comparison := witness_comparison hq big h2
  exact ⟨J,h1,h2,(coarse_count q (height q) J h1).trans
    (mul_le_mul_of_nonneg_left comparison (by positivity))⟩

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.sifted_witness
#print axioms SternPrime.QuadraticSieve.original_population

#print axioms SternPrime.QuadraticSieve.witness_comparison
