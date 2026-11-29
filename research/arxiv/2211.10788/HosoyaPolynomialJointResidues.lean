import HosoyaPolynomialRankOverlap

/-! Count simultaneous divisibility in all polynomial root classes at a prime. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial IndexDivisors

def polynomialResidues (f : ℤ[X]) (p : ℕ) := (range p).filter fun a : ℕ => (p:ℤ)∣f.eval (a:ℤ)

private theorem is_root_iff (f : ℤ[X]) (p n : ℕ) :
    (p:ℤ)∣f.eval (n:ℤ) ↔ (f.map (Int.castRingHom (ZMod p))).eval (n:ZMod p)=0 := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,eval_map]
  change (Int.castRingHom (ZMod p)) (f.eval (n:ℤ)) = 0 ↔ _
  rw [←eval₂_at_apply]
  simp

theorem residue_count {f : ℤ[X]} (fn : f≠0) {p : ℕ} (hp : p.Prime) (big : f.leadingCoeff.natAbs<p) :
    (polynomialResidues f p).card ≤ f.natDegree := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let g := f.map (Int.castRingHom (ZMod p))
  have lead : (Int.castRingHom (ZMod p)) f.leadingCoeff≠0 := by
    intro zero
    have hit := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr fn)) big) (Int.natCast_dvd.mp hit)
  have gn : g≠0 := by
    intro hz
    apply lead
    have zero := congrArg (fun h : (ZMod p)[X] => h.coeff f.natDegree) hz
    simpa [g,coeff_map,coeff_natDegree] using zero
  have count := card_le_card_of_injOn (s:=polynomialResidues f p) (t:=g.roots.toFinset) (fun n : ℕ => (n:ZMod p))
    (fun n hn => Multiset.mem_toFinset.mpr ((mem_roots gn).mpr ((is_root_iff f p n).mp (mem_filter.mp hn).2)))
    (fun n hn m hm eq => ((ZMod.natCast_eq_natCast_iff ..).mp eq).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hn).1) (mem_range.mp (mem_filter.mp hm).1))
  exact count.trans (g.roots.toFinset_card_le.trans ((card_roots' g).trans (natDegree_map_le ..)))

def jointHits (f : ℤ[X]) (r d p X : ℕ) := (range X).filter fun n : ℕ =>
  (p:ℤ) ∣ f.eval (n:ℤ) ∧ p ∣ lucasFibonacciSum (r+d*n)

theorem joint_hits_bound {f : ℤ[X]} (fn : f≠0) {p : ℕ} (hp : p.Prime) (away : p≠5)
    (big : f.leadingCoeff.natAbs<p) (r d X : ℕ) (dp : 0<d) :
    ((jointHits f r d p X).card:ℝ) ≤ f.natDegree*((d:ℝ)*X*rankWeight p+1) := by
  classical
  let R := polynomialResidues f p
  have sub : jointHits f r d p X ⊆ R.biUnion (fun a => overlap r d a p X) := by
    intro n hn
    obtain ⟨small,dvd,hit⟩ := mem_filter.mp hn
    have eq : ((n%p:ℕ):ZMod p)=n := by simp
    have root : (p:ℤ)∣f.eval ((n%p:ℕ):ℤ) := (is_root_iff f p _).mpr (eq ▸ (is_root_iff f p n).mp dvd)
    exact mem_biUnion.mpr ⟨n%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),root⟩,
      mem_filter.mpr ⟨small,(Nat.mod_modEq ..).symm,hit⟩⟩
  have cards := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ a∈R,((overlap r d a p X).card:ℝ) := by exact_mod_cast cards
    _ ≤ ∑ _a∈R,((d:ℝ)*X*rankWeight p+1) := sum_le_sum fun a _ => overlap_rank_bound hp away r d a X dp
    _ = (R.card:ℝ)*((d:ℝ)*X*rankWeight p+1) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast residue_count fn hp big) (by dsimp [rankWeight];positivity)

#print axioms residue_count
#print axioms joint_hits_bound
end Arxiv.«2211.10788».PolynomialEscape
