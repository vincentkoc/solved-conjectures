import CunninghamJonesPrimitiveRationalMap

/-! The zero of the exponential parameter avoids all geometric branch values. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem zero_parameter_regular {n : ℕ} (hn : 0<n) {x : K} (hx : 3*(geom K n).eval x=1) :
    (geom K n).derivative.eval x≠0 := by
  intro crit
  rw [critical_value crit] at hx
  have eq := critical_equation crit
  have d : (n:K)≠0 := by exact_mod_cast hn.ne'
  have ds : (n:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have lin : (n:K)*x= -2*((n:K)+1) := by
    linear_combination (3*((n:K)+1))*eq - ((n:K)*x-((n:K)+1))*hx
  let r := -2*((n:ℚ)+1)/(n:ℚ)
  have root : x=algebraMap ℚ K r := by
    simp only [r,map_div₀,map_mul,map_neg,map_ofNat,map_add,map_natCast,map_one]
    exact (eq_div_iff d).mpr (by simpa [mul_comm] using lin)
  have rational : (3:ℚ)*(((n:ℚ)+1)*r^n)=1 := by
    apply (algebraMap ℚ K).injective
    simpa only [map_mul,map_add,map_pow,map_natCast,map_one,map_ofNat,←root] using hx
  have pos : (0:ℚ)<n := by exact_mod_cast hn
  have big : 1≤|r| := by
    have neg : r≤ -1 := (div_le_iff₀ pos).mpr (by linarith)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have absEq := congrArg abs rational
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℚ)<3),
    abs_of_pos (by linarith : 0<(n:ℚ)+1),abs_one] at absEq
  have powBig := one_le_pow₀ big (n:=n)
  nlinarith

def zeroFibre (K : Type*) [Field K] (n : ℕ) : K[X] := geom K n-C ((3:K)⁻¹)

theorem zeroFibre_separable [IsAlgClosed K] {n : ℕ} (hn : 0<n) :
    (zeroFibre K n).Separable := by
  classical
  have deg : (zeroFibre K n).natDegree=n := natDegree_sub_C.trans (geom_shape n).2
  have pn : zeroFibre K n≠0 := fun e => by rw [e,natDegree_zero] at deg;omega
  apply (nodup_roots_iff_of_splits pn (IsAlgClosed.splits _)).mp
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra! h
  obtain ⟨v,d⟩ := (one_lt_rootMultiplicity_iff_isRoot pn).mp h
  have val : (geom K n).eval x=(3:K)⁻¹ := sub_eq_zero.mp (by simpa [IsRoot,zeroFibre] using v)
  apply zero_parameter_regular hn (by rw [val];norm_num)
  simpa [IsRoot,zeroFibre] using d

#print axioms zero_parameter_regular
#print axioms zeroFibre_separable
end
end CunninghamChain.JonesMonodromy
