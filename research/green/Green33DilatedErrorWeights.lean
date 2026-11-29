import Green33DilatedEnergyIdentity
import Green33AsymmetricFibers

/-! Estimates for the reflected difference counts sampled under doubling. -/
namespace Green33DilatedProfile
open Finset Green33Multiplicity Green33ReflectionRigidity Green33CoreSpectrum Green33TailEnergy
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
theorem shifted_diff (D:Finset G) (c:G) (stable:reflectedPart D c=D) (h:G) :
    diffReps D h=reps D (c+h):=by
  rw [←Green33AsymmetricGap.finish_card,←card_reflectedPart]
  congr 1;ext x
  simp only [reflectedPart,mem_filter]
  have sym:=reflect_mem_iff D c (x-h)
  rw [stable] at sym
  rw [show c+h-x=c-(x-h) by abel,sym]

/-- An upper bound on the sizes of the doubling fibers bounds every
translated pullback of a nonnegative weight. -/
theorem pull_weight (T:ℕ) (fiber:∀ z:G,(univ.filter (fun h:G=>h+h=z)).card≤T)
    (c:G) (w:G→ℝ) (pos:∀ z,0≤w z) :
    ∑ h:G,w (c+(h+h))≤T*∑ z:G,w z:=by
  let f (h:G):=c+(h+h)
  have bound (z:G):(univ.filter (fun h=>f h=z)).card≤T:=by
    convert fiber (z-c) using 2
    ext h
    simp only [f,mem_filter,mem_univ,true_and,eq_sub_iff_add_eq]
    rw [add_comm]
  calc
    _=∑ z:G,∑ h∈univ.filter (fun h=>f h=z),w (f h):=by
      symm;simpa using sum_fiberwise_eq_sum_filter univ univ f (fun h=>w (f h))
    _≤∑ z:G,(T:ℝ)*w z:=by
      apply sum_le_sum;intro z _
      calc
        _=∑ _h∈univ.filter (fun h=>f h=z), w z:=
          sum_congr rfl (fun h hh=>congrArg w (mem_filter.mp hh).2)
        _=((univ.filter (fun h=>f h=z)).card:ℝ)*w z:=by simp [nsmul_eq_mul]
        _≤_:=mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound z)) (pos z)
    _=_:=by rw [mul_sum]

#print axioms shifted_diff
#print axioms pull_weight
end Green33DilatedProfile
