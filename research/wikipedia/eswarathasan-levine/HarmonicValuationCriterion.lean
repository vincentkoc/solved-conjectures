import HarmonicValuationDensity

/-! # The Eswarathasan–Levine problem as existence of a natural density -/

open Filter
open scoped Topology Classical

namespace EswarathasanLevineConjecture.ValuationLevels

theorem tail_prefix_exists {p k n : ℕ} (hp : p.Prime) (lo : p^k≤n)
    (hval : (k:ℤ)+1≤defect p n) : (prefixes p k).Nonempty := by
  have pos : 0<n := (pow_pos hp.pos _).trans_le lo
  have hk := (Nat.le_log_iff_pow_le hp.one_lt pos.ne').mpr lo
  let j := Nat.log p n-k
  have l : k+j=Nat.log p n := by dsimp [j]; omega
  have low : p^(k+j)≤n := l ▸ Nat.pow_log_le_self _ pos.ne'
  have high : n<p^(k+j+1) := by rw [l]; exact Nat.lt_pow_succ_log_self hp.one_lt n
  refine ⟨n/p^j,?_⟩
  simp only [prefixes, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr ?_,
    (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr ?_⟩,(leading_digits hp low high).mp hval⟩
  · rwa [←pow_add]
  · rwa [←pow_add,show k+1+j=k+j+1 by omega]

theorem empty_tail_density {p k : ℕ} (hp : p.Prime) (empty : prefixes p k=∅) :
    HasTailDensity p k 0 := by
  have out (n : ℕ) (hn : p^k≤n) : ¬(k:ℤ)+1≤defect p n := by
    intro h
    have ne := tail_prefix_exists hp hn h
    simp [empty] at ne
  have stable (n : ℕ) (hn : p^k≤n) : tailCount p k n=tailCount p k (p^k) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold tailCount
    rw [Nat.count_add]
    have h : Nat.count (fun t => (k:ℤ)+1≤defect p (p^k+t)) j=0 :=
      Nat.count_iff_forall_not.mpr fun t _ => out _ (by omega)
    rw [h,add_zero]
  apply (tendsto_const_div_atTop_nhds_zero_nat (tailCount p k (p^k):ℝ)).congr'
  filter_upwards [eventually_ge_atTop (p^k)] with n hn using by simp [stable n hn]

theorem tail_density_iff {p k : ℕ} (hp : p.Prime) (L : ℝ) :
    HasTailDensity p k L ↔ prefixes p k=∅ ∧ L=0 := by
  constructor
  · intro h
    have empty : prefixes p k=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨⟨lo,hi⟩,mem⟩ := (show (p^k≤a ∧ a<p^(k+1)) ∧ a∈harmonicNumDivisibleSet p by
        simpa only [prefixes,Finset.mem_filter,Finset.mem_Ico] using ha)
      exact no_density_of_prefix hp lo hi mem ⟨L,h⟩
    exact ⟨empty,tendsto_nhds_unique h (empty_tail_density hp empty)⟩
  · rintro ⟨empty,rfl⟩
    exact empty_tail_density hp empty

theorem finite_iff_tail_density {p : ℕ} (hp : p.Prime) :
    (harmonicNumDivisibleSet p).Finite ↔ ∃ k L, HasTailDensity p k L := by
  constructor
  · intro fin
    obtain ⟨b,hb⟩ := fin.bddAbove
    refine ⟨b,0,empty_tail_density hp ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    simp only [prefixes,Finset.mem_filter,Finset.mem_Ico] at ha
    exact (Nat.lt_pow_self hp.one_lt : b<p^b).not_ge (ha.1.1.trans (hb ha.2))
  · rintro ⟨k,L,h⟩
    have e := ((tail_density_iff hp L).mp h).1
    apply (Set.finite_le_nat (p^k)).subset
    intro n hn
    change n≤p^k
    by_contra! large
    have hn' : 0<n := (pow_pos hp.pos _).trans large
    have val := (positive_iff_mem hp hn').mpr hn
    have log := (Nat.le_log_iff_pow_le hp.one_lt hn'.ne').mpr large.le
    have hlog : (k:ℤ)≤(Nat.log p n:ℤ) := by exact_mod_cast log
    have ne := tail_prefix_exists hp large.le (show (k:ℤ)+1≤defect p n by dsimp [defect]; omega)
    simp [e] at ne

theorem original_density_type :
    (type_of% @EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture) ↔
      ∀ {p : ℕ}, p.Prime → ∃ k L, HasTailDensity p k L := by
  constructor
  · intro h p hp
    exact (finite_iff_tail_density hp).mp (h hp)
  · intro h p hp
    exact (finite_iff_tail_density hp).mpr (h hp)

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.tail_prefix_exists
#print axioms EswarathasanLevineConjecture.ValuationLevels.empty_tail_density
#print axioms EswarathasanLevineConjecture.ValuationLevels.tail_density_iff
#print axioms EswarathasanLevineConjecture.ValuationLevels.finite_iff_tail_density
#print axioms EswarathasanLevineConjecture.ValuationLevels.original_density_type
