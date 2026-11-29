import CunninghamPrivateFactorResidues
import CunninghamPrimeResidueVariance

/-! Count all prime divisors of an orbit term by unit residue hits,
apart from the seed, 2, and a bounded number of large prime factors. -/
namespace CunninghamChain.PrivateFactors
open Finset
open scoped Classical
noncomputable section

def admissible (b : Bool) (i y : ℕ) := y.primesLE.filter fun q => IsUnit (residue b i q)
def hits (b : Bool) (i y p : ℕ) := ∑ q∈admissible b i y,
  indicator (fun (n k : ℕ) => (n:ZMod k)=residue b i k) p q

private theorem divides_root {p q i : ℕ} (pr : p.Prime) (qp : q.Prime) (odd : q≠2)
    (away : q≠p) (b : Bool) (dv : q∣site b p i) :
    IsUnit (residue b i q) ∧ (p:ZMod q)=residue b i q := by
  let _ : Fact q.Prime := ⟨qp⟩
  have np : (p:ZMod q)≠0 := fun h => away ((Nat.prime_dvd_prime_iff_eq qp pr).mp ((ZMod.natCast_eq_zero_iff ..).mp h))
  have two : (2:ZMod q)≠0 := fun h => odd ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have nz : (2:ZMod q)^i≠0 := pow_ne_zero _ two
  have eq₀ : (site b p i : ℤ)=(2:ℤ)^i*p+intercept b (2^i) := term_affine b pr.pos i
  have eq := congrArg (Int.cast : ℤ→ZMod q) eq₀
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at eq
  rw [(ZMod.natCast_eq_zero_iff ..).mpr dv] at eq
  have root : (p:ZMod q)=residue b i q := by
    unfold residue; field_simp [nz]
    linear_combination -eq
  exact ⟨root ▸ isUnit_iff_ne_zero.mpr np,root⟩

private theorem large_count {n y C : ℕ} (hy : 1<y) (size : n≤y^C) :
    (n.primeFactors.filter (y<·)).card ≤ C := by
  by_cases hn : n=0
  · simp [hn]
  let S := n.primeFactors.filter (y<·)
  have lo : y^S.card ≤ ∏ q∈S,q := by
    simpa using (prod_le_prod' (s:=S) (f:=fun _ => y) (g:=id) fun q h => (mem_filter.mp h).2.le)
  have dv := (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset (y<·) n.primeFactors)).trans n.prod_primeFactors_dvd
  exact (pow_le_pow_iff_right₀ hy).mp (lo.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv).trans size))

theorem all_factors_le {p y C i : ℕ} (pp : p.Prime) (hy : 1<y) (b : Bool)
    (size : site b p i≤y^C) : (((site b p i).primeFactors.card:ℕ):ℝ) ≤ hits b i y p+C+2 := by
  let n := site b p i
  let A := (admissible b i y).filter fun q => (p:ZMod q)=residue b i q
  let B := n.primeFactors.filter (y<·)
  have sub : n.primeFactors⊆ (A∪B)∪{2,p} := by
    intro q hq
    by_cases two : q=2
    · exact mem_union_right _ (by simp [two])
    by_cases seed : q=p
    · exact mem_union_right _ (by simp [seed])
    by_cases small : q≤y
    · obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨unit,hit⟩ := divides_root pp qp two seed b dv
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small,qp⟩,unit⟩,hit⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,by omega⟩))
  have card : n.primeFactors.card≤A.card+C+2 := by
    have small := (card_le_card sub).trans (card_union_le ..)
    have ab := card_union_le A B
    have bb : B.card≤C := large_count hy size
    have two : ({2,p}:Finset ℕ).card≤2 := by simpa using (card_insert_le 2 {p})
    omega
  have eq : hits b i y p=(A.card:ℝ) := by simp [hits,A,indicator,sum_boole]
  rw [eq]
  exact_mod_cast card

#print axioms all_factors_le
end
end CunninghamChain.PrivateFactors
