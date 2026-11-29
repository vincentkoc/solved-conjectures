import Green51CircuitPopularityBudget

/-! # An explicit rank budget for three times a power of two -/

open scoped Pointwise

open Finset
namespace Green51CircuitQuantization

def spanLoss (d : ℕ) := 2*d-Nat.clog 2 (64*(d+1))
def denominator (d : ℕ) := 3*2^d+1-spanLoss d

theorem exponential_reserve {d : ℕ} (hd : 16≤d) : 64*(d+1)≤2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; omega

theorem denominator_bounds {d : ℕ} (hd : 16≤d) :
    spanLoss d≤2*d ∧ 2*2^d≤denominator d ∧ denominator d+spanLoss d=3*2^d+1 ∧
      64*(d+1)*2^(spanLoss d)≤(2^d)^2 := by
  let u := 2^d
  let c := Nat.clog 2 (64*(d+1))
  have mass : 64*(d+1)≤u := exponential_reserve hd
  have budget : c≤d := (Nat.clog_le_iff_le_pow (by decide)).2 mass
  have pref : 64*(d+1)≤2^c := (Nat.clog_le_iff_le_pow (by decide)).1 (le_refl c)
  have gap : spanLoss d+c=2*d := by change 2*d-c+c=2*d;omega
  have cap : spanLoss d≤2*d := by omega
  have defn : denominator d=3*u+1-spanLoss d := rfl
  have ex : 2^(spanLoss d)*2^c=u^2 := by
    rw [←pow_add,gap]
    dsimp [u]
    rw [←pow_mul,Nat.mul_comm d 2]
  have hi := Nat.mul_le_mul_left (2^(spanLoss d)) pref
  rw [ex] at hi
  refine ⟨cap,?_,?_,?_⟩
  · change 2*u≤denominator d
    omega
  · change denominator d+spanLoss d=3*u+1
    omega
  · rw [Nat.mul_comm (64*(d+1))]
    exact hi

theorem load_budget {g B L S Q δ : ℝ} (hg : 0<g) (hs : 0<S) (hq : 0<Q) (hb : 0<B)
    (scale : B*L≤Q*S) (delta : 0≤δ) (err : S*g*δ≤5*g*(g*L-Q*S)) :
    B≤g ∧ B*δ≤5*Q*(g-B) := by
  have moved : S*δ≤5*(g*L-Q*S) := by
    apply le_of_mul_le_mul_left (a:=g) _ hg
    linarith only [err]
  have weighted := mul_le_mul_of_nonneg_left moved hb.le
  have upper := mul_le_mul_of_nonneg_left scale hg.le
  have scaled : B*δ≤5*Q*(g-B) := by
    apply le_of_mul_le_mul_left (a:=S) _ hs
    nlinarith only [weighted,upper]
  refine ⟨?_,scaled⟩
  by_contra! neq
  have neg := mul_neg_of_pos_of_neg (show 0<5*Q by positivity) (sub_neg.mpr neq)
  linarith only [mul_nonneg hb.le delta,scaled,neg]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.spanLoss
#print axioms Green51CircuitQuantization.denominator
#print axioms Green51CircuitQuantization.exponential_reserve
#print axioms Green51CircuitQuantization.denominator_bounds
#print axioms Green51CircuitQuantization.load_budget
