import Erdos478MeanDeficit
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! A large supply of primes with a root of any nonconstant integer polynomial. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Polynomial Finset Filter Erdos478.MeanDeficit
noncomputable section

private theorem monic_irred_divisor (f : ℤ[X]) (hf : f.Monic) (hd : 0<f.natDegree) :
    ∃ g : ℤ[X], g.Monic ∧ Irreducible (g.map (algebraMap ℤ ℚ)) ∧ g∣f := by
  obtain ⟨a,irr,b,eq⟩ := WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos f hd) hf.ne_zero
  have mul : a.leadingCoeff*b.leadingCoeff=1 := by rw [←leadingCoeff_mul,←eq,hf.leadingCoeff]
  have unit : IsUnit a.leadingCoeff := isUnit_iff_dvd_one.mpr ⟨_,mul.symm⟩
  rcases Int.isUnit_iff.mp unit with pos|neg
  · have ha : a.Monic := pos
    exact ⟨a,ha,ha.irreducible_iff_irreducible_map_fraction_map.mp irr,⟨b,eq⟩⟩
  · have ha : (-a).Monic := by simp [Monic,neg]
    exact ⟨-a,ha,ha.irreducible_iff_irreducible_map_fraction_map.mp ((associated_of_dvd_dvd (by simp) (by simp) : Associated a (-a)).irreducible_iff.mp irr),
      ⟨-b,by simpa using eq⟩⟩

theorem root_transfer {f g : ℤ[X]} (hd : 0<f.natDegree) (dvd : g∣f.integralNormalization)
    {p : ℕ} (hp : p.Prime) (big : f.leadingCoeff.natAbs<p) (pos : 0<rootCount g p) :
    ∃ a : ℕ, (p:ℤ)∣f.eval (a:ℤ) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let C := Int.castRingHom (ZMod p)
  have lc : C f.leadingCoeff≠0 := by
    intro hz
    have hit := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt hd))) big) (Int.natCast_dvd.mp hit)
  have count : rootCount g p=(g.map C).roots.toFinset.card := by simp [rootCount,hp,C]
  obtain ⟨y,hy⟩ := card_pos.mp (count ▸ pos)
  have root : (g.map C).eval y=0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hy)
  obtain ⟨t,eq⟩ := dvd
  let x := y / C f.leadingCoeff
  have val := integralNormalization_eval₂_leadingCoeff_mul (p:=f) hd C x
  have zero : (integralNormalization f).eval₂ C (C f.leadingCoeff*x)=0 := by
    rw [show C f.leadingCoeff*x=y by dsimp [x];field_simp,eq,eval₂_mul,←eval_map,root,zero_mul]
  have fx : f.eval₂ C x=0 := (mul_eq_zero.mp (val.symm.trans zero)).resolve_left (pow_ne_zero _ lc)
  refine ⟨x.val,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
  change C (f.eval (x.val:ℤ))=0
  rw [←eval₂_at_apply]
  simpa [C] using fx

private theorem root_count_bound {g : ℤ[X]} (hg : g.Monic) {p : ℕ} (hp : p.Prime) :
    rootCount g p≤g.natDegree := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  rw [rootCount,dif_pos hp]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hg.natDegree_map _).le)

/-- Above any fixed cutoff, primes admitting an integral root residue have
arbitrarily large reciprocal mass, even for a nonmonic or reducible polynomial. -/
theorem unbounded_polynomial_prime_mass (f : ℤ[X]) (hd : 0<f.natDegree) (B : ℕ) (A : ℝ) :
    ∃ S : Finset ℕ, (∀ p∈S, p.Prime ∧ B<p ∧ ∃ a : ℕ, (p:ℤ)∣f.eval (a:ℤ)) ∧
      A<∑ p∈S, (1:ℝ)/p := by
  classical
  obtain ⟨g,hg,irr,dvd⟩ := monic_irred_divisor _ (f.monic_integralNormalization (ne_zero_of_natDegree_gt hd))
    (by simpa using hd)
  obtain ⟨C,lower⟩ := irreducible_root_mass g hg irr
  let T := max B f.leadingCoeff.natAbs
  let H := primeMass (rootCount g) T
  let k : ℝ := g.natDegree+1
  have kp : 0<k := by dsimp [k]; positivity
  obtain ⟨n,lb,high⟩ := (lower.and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (C+H+k*A))).exists
  let P := Nat.primesLE (2^n)
  let S := P.filter fun p => T<p ∧ 0<rootCount g p
  refine ⟨S,?_,?_⟩
  · intro p hp
    obtain ⟨pm,gt,rt⟩ := mem_filter.mp hp
    have prime := (Nat.mem_primesLE.mp pm).2
    exact ⟨prime,(le_max_left ..).trans_lt gt,root_transfer hd dvd prime ((le_max_right ..).trans_lt gt) rt⟩
  · let small := P.filter fun p => p≤T
    have sm : ∑ p∈small,(rootCount g p:ℝ)/p ≤ H := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨pm,le⟩ := mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨le,(Nat.mem_primesLE.mp pm).2⟩
      · intros; positivity
    have split : primeMass (rootCount g) (2^n) ≤ (∑ p∈small,(rootCount g p:ℝ)/p)+
        k*(∑ p∈S,(1:ℝ)/p) := by
      change (∑ p∈P, _)≤_
      dsimp only [small,S]
      rw [sum_filter,sum_filter,mul_sum,←sum_add_distrib]
      apply sum_le_sum; intro p pm
      have prime := (Nat.mem_primesLE.mp pm).2
      by_cases cut : p≤T
      · simp [cut,not_lt.mpr cut]
      · by_cases rt : 0<rootCount g p
        · simp only [cut,lt_of_not_ge cut,rt,and_self,if_false,if_true,zero_add]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by
            have b : (rootCount g p:ℝ)≤ g.natDegree := by exact_mod_cast root_count_bound hg prime
            dsimp [k];linarith) (by positivity)
        · have zero : rootCount g p=0 := by omega
          simp [cut,zero]
    by_contra! le
    change C+H+k*A<Real.log n at high
    linarith [mul_le_mul_of_nonneg_left le kp.le]

#print axioms unbounded_polynomial_prime_mass
#print axioms root_transfer
end
end Arxiv.«2211.10788».PolynomialEscape
