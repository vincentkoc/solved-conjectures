import Erdos478DistinctCollisionCharge
import Erdos478AccidentalQuotientCollisions

/-! # Divisibility certificates from matched factorial entries -/
namespace Erdos478.AnchorQuotients
open Finset
open scoped Classical
noncomputable section
variable {ℓ v p : ℕ}

@[simp] theorem Label.forget_span (a : Label ℓ v) : a.forget.span=a.span := by cases a <;> rfl

theorem Label.forget_injective : Function.Injective (Label.forget (ℓ:=ℓ) (v:=v)) := by
  intro a b eq
  cases a <;> cases b <;> simp_all [Label.forget,Forward.forget,Forward.ext_iff]

namespace Anchor
theorem ordered_span (a : Anchor ℓ v p) {i j h : ℕ} (hi : i≤h) (hj : j≤h) : (a.ordered i j).span≤h := by
  unfold ordered
  split_ifs <;> simp [Label.span,coord] <;> omega

theorem matched_divisor [Fact p.Prime] {a b : Anchor ℓ v p} {i j k l : ℕ} {c e : ZMod p}
    (hc : c≠0) (vi : a.s+i<p) (vj : a.s+j<p) (vk : b.s+k<p) (vl : b.s+l<p)
    (eq1 : c*(a.s+i).factorial=e*(b.s+k).factorial)
    (eq2 : c*(a.s+j).factorial=e*(b.s+l).factorial) :
    p∣((a.ordered i j).forget.det (b.ordered k l).forget).natAbs := by
  have rat : (((a.s+j).factorial:ℕ):ZMod p)/(a.s+i).factorial=
      (((b.s+l).factorial:ℕ):ZMod p)/(b.s+k).factorial := by
    apply (div_eq_div_iff (factorial_ne_zero vi) (factorial_ne_zero vk)).mpr
    apply mul_left_cancel₀ hc
    calc c*(_*_)= (e*(b.s+l).factorial)*(b.s+k).factorial := by rw [←mul_assoc,eq2]
         _=(e*(b.s+k).factorial)*(b.s+l).factorial := by ring
         _=c*(_*_) := by rw [←eq1];ring
  apply Label.prime_dvd_det
  · simpa using a.ordered_den_nonzero (j:=j) vi
  · simpa using b.ordered_den_nonzero (j:=l) vk
  · simpa only [Label.value,Label.forget_num,Label.forget_den] using
      (a.ordered_value vi vj).trans (rat.trans (b.ordered_value vk vl).symm)

theorem matched_distinct [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) {a b : Anchor ℓ v p}
    {i j k l : ℕ} (ij : i≠j) {c e : ZMod p} (vi : a.s+i<p)
    (eq1 : c*(a.s+i).factorial=e*(b.s+k).factorial) (apart : a≠b ∨ c≠e ∨ i≠k ∨ j≠l) :
    (a.ordered i j).forget.det (b.ordered k l).forget≠0 := by
  have ne : a.ordered i j≠b.ordered k l := by
    intro eq
    have kl : k≠l := by
      rintro rfl
      exact a.ordered_ne_one ij (by simpa [ordered] using eq)
    obtain ⟨rfl,rfl,rfl⟩ := ordered_recover ij kl eq
    have ce := mul_right_cancel₀ (factorial_ne_zero vi) eq1
    exact apart.elim (fun h => h rfl) (fun rest => rest.elim (fun h => h ce) (fun bad => bad.elim (fun h => h rfl) (fun h => h rfl)))
  simpa only [Label.det,Label.forget_num,Label.forget_den] using Label.det_ne prime hv ne

#print axioms matched_divisor
#print axioms matched_distinct
end Anchor
end
end Erdos478.AnchorQuotients
