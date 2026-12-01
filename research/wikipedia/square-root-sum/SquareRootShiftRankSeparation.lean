import SquareRootShiftInputLengths

/-! High-rank clustered examples exist at every sufficiently large size for each fixed
logarithmic-rank exponent, for every bipartition of the consecutive radicands. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open RadicalSeparation Filter
open scoped Topology

private theorem polynomial_barrier (k : ℕ) : ∀ᶠ n : ℕ in atTop, (40*(n+2)^3+1)^k < 2^n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt (3*k) (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop 2,
    lim.eventually (gt_mem_nhds (show (0:ℝ)<1/321^k by positivity))] with n hn hc
  change (n:ℝ)^(3*k)/2^n < 1/321^k at hc
  have e := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^n) (by positivity : (0:ℝ)<321^k)).mp hc
  have h : 321^k * n^(3*k) < 2^n := by
    exact_mod_cast (show (321:ℝ)^k*(n:ℝ)^(3*k)<2^n by linarith only [e])
  have upper : 40*(n+2)^3+1 ≤ 321*n^3 := by
    have h1 := Nat.pow_le_pow_left (by omega : n+2≤2*n) 3
    nlinarith [Nat.one_le_pow (n:=n) 3 (by omega)]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left upper k)
  simpa [mul_pow,pow_mul] using h

theorem full_rank_clusters (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℕ, ∀ a b : List ℕ, (a++b).Perm (List.range n) →
      Cluster (translate T a) (translate T b) ∧
      inputBits (translate T a) (translate T b) ≤ 40*(n+2)^3 ∧
      ¬rankPromise k (translate T a) (translate T b) := by
  filter_upwards [eventually_ge_atTop 2,polynomial_barrier k] with n hn barrier
  obtain ⟨T,p,pos,lo,hi,labels⟩ := bounded_labels n (by omega)
  refine ⟨T,fun a b order => ?_⟩
  have len : a.length+b.length=n := by simpa using order.length_eq
  have member (i : ℕ) (mem : i ∈ a++b) : i<n := List.mem_range.mp (order.mem_iff.mp mem)
  have width (i : ℕ) (mem : i ∈ a++b) : i ≤ n+1 := (member i mem).le.trans (Nat.le_succ n)
  have count : distinctOffsets a b ≤ n := (distinct_le_length a b).trans_eq len
  have cluster : Cluster (translate T a) (translate T b) := by
    refine ⟨a,b,[],T,n+1,pos,by omega,by simp,by simp,width,?_⟩
    rw [len]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) count)).trans lo
  have sorted : (translate T a ++ translate T b).Perm (translate T (List.range n)) := by
    simpa [translate] using order.map (T+·)
  have size := pair_width_upper (translate T a) (translate T b) (E:=8*(n+2)^2) (by
    intro x hx
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp (sorted.mem_iff.mp hx)
    exact (Nat.add_le_add_left (List.mem_range.mp mem).le _).trans_lt hi)
  have bits : inputBits (translate T a) (translate T b) ≤ 40*(n+2)^3 := by
    simp only [translate,List.length_map,len] at size
    exact size.trans (by nlinarith)
  refine ⟨cluster,bits,?_⟩
  rintro ⟨ds,sub,_,span,rank⟩
  have needed := full_generator_count labels sorted sub span
  have lhs := Nat.pow_le_pow_right (by decide : 0<2) needed
  exact (not_lt_of_ge (lhs.trans (rank.trans (Nat.pow_le_pow_left (Nat.succ_le_succ bits) k)))) barrier

#print axioms PolyTime.RadicalShift.full_rank_clusters

end PolyTime.RadicalShift
