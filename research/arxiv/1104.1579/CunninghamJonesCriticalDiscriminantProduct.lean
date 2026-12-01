import CunninghamJonesParameterDiscriminant
import CunninghamJonesPrivateDiscriminantRoot

/-! Critical point factorization and exact leading term of a shifted Jones discriminant. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset JonesMonodromy
open scoped Classical
noncomputable section

def discScalar (n : ℕ) : ℚ := (-1)^(n*(n-1)/2)*(n:ℚ)^n

theorem root_values {n : ℕ} (hn : 1<n) :
    (criticalSet (geom ℂ n)).val=(geom ℂ n).derivative.roots := by
  let p := geom ℂ n
  have deg : p.natDegree=n := (geom_shape n).2
  have nz : p.derivative≠0 := derivative_ne_zero.mpr (deg.trans_ne (by omega))
  have nod : p.derivative.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro c
    rw [count_roots]
    by_contra! h
    obtain ⟨root,dr⟩ := (one_lt_rootMultiplicity_iff_isRoot nz).mp h
    exact simple_critical (n:=n) (by exact_mod_cast (show n≠0 by omega))
      (by exact_mod_cast (show n+1≠0 by omega)) root dr
  exact Multiset.dedup_eq_self.mpr nod

theorem root_count {n : ℕ} (hn : 1<n) : (criticalSet (geom ℂ n)).card=n-1 := by
  rw [Finset.card,root_values hn,←(IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_derivative,(geom_shape n).2]

theorem disc_factorization {n : ℕ} (hn : 1<n) (k : ℕ) :
    (parameterDisc n k).map (algebraMap ℚ ℂ)=C (discScalar n:ℂ)*
      ∏ c ∈ criticalSet (geom ℂ n),branchLine (geom ℂ n) (3:ℂ)⁻¹ (-(2/3:ℂ)) (k,c) := by
  apply Polynomial.funext
  intro u
  rw [complex_disc_eval,eval_mul,eval_C,eval_prod,leadingCoeff_derivative,
    (geom_shape n).1.leadingCoeff,(geom_shape n).2,one_mul]
  have sc : (discScalar n:ℂ)=(-1:ℂ)^(n*(n-1)/2)*(n:ℂ)^n := by simp [discScalar]
  rw [sc]
  congr 1
  change _=(((criticalSet (geom ℂ n)).val).map _).prod
  rw [root_values hn]
  congr 2
  funext c
  simp only [branchLine,eval_sub,eval_C,eval_mul,eval_X]
  ring

theorem line_shape {K : Type*} [Field K] [CharZero K] (p : K[X]) (b : K) {s : K} (nz : s≠0)
    (i : ℕ × K) : (branchLine p b s i).natDegree=1 ∧ (branchLine p b s i).leadingCoeff= -(4^i.1*s) := by
  have non := mul_ne_zero (pow_ne_zero i.1 (by norm_num : (4:K)≠0)) nz
  have small : (C (p.eval i.2-b)).natDegree<(C (4^i.1*s)*X).natDegree := by
    rw [natDegree_C,natDegree_C_mul_X _ non];decide
  exact ⟨natDegree_sub_eq_right_of_natDegree_lt small |>.trans (natDegree_C_mul_X _ non),by
    rw [branchLine,leadingCoeff_sub_of_degree_lt' (degree_lt_degree small),leadingCoeff_C_mul_X]⟩

theorem parameter_shape {n : ℕ} (hn : 1<n) (k : ℕ) :
    (parameterDisc n k).natDegree=n-1 ∧
      (parameterDisc n k).leadingCoeff=discScalar n*(4^k*(2/3:ℚ))^(n-1) := by
  let V := criticalSet (geom ℂ n)
  let L := fun c : ℂ => branchLine (geom ℂ n) (3:ℂ)⁻¹ (-(2/3:ℂ)) (k,c)
  have shape (c : ℂ) := line_shape (geom ℂ n) (3:ℂ)⁻¹ (by norm_num : -(2/3:ℂ)≠0) (k,c)
  have d (c : ℂ) : (L c).natDegree=1 := (shape c).1
  have lead (c : ℂ) : (L c).leadingCoeff=(4:ℂ)^k*(2/3) := by
    change (branchLine _ _ _ _).leadingCoeff=_
    rw [(shape c).2];ring
  have sn : (discScalar n:ℂ)≠0 := by
    simp only [discScalar,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero n (by exact_mod_cast (show n≠0 by omega)))
  have fac : (parameterDisc n k).map (algebraMap ℚ ℂ)=C (discScalar n:ℂ)*(∏ c ∈ V,L c) :=
    disc_factorization hn k
  have ln (c : ℂ) : L c≠0 := ne_zero_of_natDegree_gt (show 0 < (L c).natDegree by rw [d];decide)
  have vc : V.card=n-1 := root_count hn
  constructor
  · rw [←natDegree_map_eq_of_injective (p:=parameterDisc n k) (algebraMap ℚ ℂ).injective,
      fac,natDegree_C_mul sn,natDegree_prod _ _ (fun c _ => ln c)]
    simp [d,vc]
  · apply (algebraMap ℚ ℂ).injective
    rw [←leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective,fac,leadingCoeff_mul,
      leadingCoeff_C,leadingCoeff_prod]
    simp [lead,vc]

#print axioms disc_factorization
#print axioms parameter_shape
end
end CunninghamChain.JonesDiscriminantRank
