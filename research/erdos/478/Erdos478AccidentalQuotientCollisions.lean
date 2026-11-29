import Erdos478RationalQuotientPrimeCount
import Erdos478ScaledFactorialWindows

/-! # Rational identities governing all factorial quotients at good primes -/
namespace Erdos478.AnchorQuotients
open scoped Classical

namespace Forward
variable {ℓ v : ℕ}

def forget (a : Forward ℓ v) : Forward 1 0 :=
  { a with valuation := Nat.factorization_one_right a.q }
end Forward

namespace Label
variable {ℓ v : ℕ}
def forget : Label ℓ v → Label 1 0
  | one => one
  | forward a => forward a.forget
  | backward a => backward a.forget

@[simp] theorem forget_num (a : Label ℓ v) : a.forget.num=a.num := by cases a <;> rfl
@[simp] theorem forget_den (a : Label ℓ v) : a.forget.den=a.den := by cases a <;> rfl
@[simp] theorem forget_fits (a : Label ℓ v) (Q H : ℕ) : a.forget.Fits Q H ↔ a.Fits Q H := by cases a <;> rfl

def rational (a : Label ℓ v) : ℚ := (a.num:ℚ)/a.den

theorem rational_iff_det {a b : Label ℓ v} : a.rational=b.rational ↔ a.det b=0 := by
  rw [rational,rational,div_eq_div_iff (by exact_mod_cast a.den_pos.ne') (by exact_mod_cast b.den_pos.ne'),
    det,sub_eq_zero]
  norm_cast

theorem equality_at_good {p Q H : ℕ} [Fact p.Prime] (good : ¬Hit 1 0 p Q H)
    {a b : Label ℓ v} (fa : a.Fits Q H) (fb : b.Fits Q H)
    (pa : (a.den:ZMod p)≠0) (pb : (b.den:ZMod p)≠0) :
    a.value p=b.value p ↔ a.rational=b.rational := by
  rw [rational_iff_det]
  constructor
  · intro eq
    by_contra ne
    have same : a.forget.det b.forget=a.det b := by simp [det]
    apply good
    exact ⟨(a.forget,b.forget),mem_pairs.mpr ⟨(forget_fits ..).mpr fa,(forget_fits ..).mpr fb,same ▸ ne⟩,
      same ▸ prime_dvd_det pa pb eq⟩
  · intro z
    apply (div_eq_div_iff pa pb).mpr
    have eq : a.num*b.den=b.num*a.den := by exact_mod_cast sub_eq_zero.mp z
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n:ZMod p)) eq

end Label

namespace Anchor
variable {ℓ v p : ℕ}

theorem ordered_den_nonzero [Fact p.Prime] (a : Anchor ℓ v p) {i j : ℕ}
    (vi : a.s+i<p) : ((a.ordered i j).den:ZMod p)≠0 := by
  unfold ordered
  split_ifs with f b
  · change ((a.q^(j-i):ℕ):ZMod p)≠0
    push_cast
    exact pow_ne_zero _ a.base_ne_zero
  · change ((word a.q (a.t+a.q*j) (i-j):ℕ):ZMod p)≠0
    intro z
    have m := a.word_matches j (i-j)
    rw [z,zero_mul,show a.s+j+(i-j)=a.s+i by omega] at m
    exact (mul_ne_zero (pow_ne_zero _ a.base_ne_zero) (factorial_ne_zero vi)) m.symm
  · simp [Label.den]

theorem rational_criterion [Fact p.Prime] {Q H : ℕ} (good : ¬Hit 1 0 p Q H)
    {a b : Anchor ℓ v p} {i j k l : ℕ} (qa : a.q≤Q) (qb : b.q≤Q)
    (ia : i≤H) (ja : j≤H) (kb : k≤H) (lb : l≤H) (va : a.s+H<p) (vb : b.s+H<p) :
    (((a.s+j).factorial:ℕ):ZMod p)/(a.s+i).factorial=(((b.s+l).factorial:ℕ):ZMod p)/(b.s+k).factorial ↔
      (a.ordered i j).rational=(b.ordered k l).rational := by
  rw [←a.ordered_value (by omega) (by omega),←b.ordered_value (by omega) (by omega)]
  exact Label.equality_at_good good (a.ordered_fits qa ia ja) (b.ordered_fits qb kb lb)
    (a.ordered_den_nonzero (by omega)) (b.ordered_den_nonzero (by omega))

theorem intersection_at_good [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) {Q H : ℕ} (good : ¬Hit 1 0 p Q H)
    {a b : Anchor ℓ v p} (qa : a.q≤Q) (qb : b.q≤Q) (va : a.s+H<p) (vb : b.s+H<p)
    {c e : ZMod p} (hc : c≠0) (apart : a≠b ∨ c≠e) : (a.scaled H c ∩ b.scaled H e).card≤1 := by
  apply intersection_of_recovery _ va vb hc apart
  intro i j k l ia ja kb lb ne ne' eq
  apply ordered_recover ne ne'
  by_contra diff
  have rational := (rational_criterion good qa qb ia ja kb lb va vb).mp eq
  exact Label.det_ne prime hv diff (Label.rational_iff_det.mp rational)

#print axioms rational_criterion
#print axioms intersection_at_good
end Anchor
end Erdos478.AnchorQuotients
