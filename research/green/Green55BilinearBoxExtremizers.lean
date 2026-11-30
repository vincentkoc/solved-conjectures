import FormalConjectures.GreensOpenProblems.«55»

/-! # Bilinear phases attain the canonical diagonal box statistic -/

open Finset
open scoped ComplexConjugate

namespace Green55BilinearBoxExtremizers

variable {G : Type*} [Fintype G]

theorem box_product (a b : G → ℂ) (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ x, ‖b x‖ = 1)
    [Nonempty G] :
    Green55.boxNorm4 (fun q : G × G => a q.1 * b q.2) = 1 := by
  have unit (z : ℂ) (hz : ‖z‖ = 1) : z * star z = 1 := by
    change z * conj z = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  have rect (x x' y y' : G) :
      (a x*b y) * star (a x*b y') * star (a x'*b y) * (a x'*b y') = 1 := by
    calc
      _ = (a x * star (a x)) * (a x' * star (a x')) * (b y * star (b y)) * (b y' * star (b y')) := by
        simp only [star_mul]; ring
      _ = 1 := by rw [unit _ (ha x),unit _ (ha x'),unit _ (hb y),unit _ (hb y')]; norm_num
  unfold Green55.boxNorm4
  simp only [rect,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp [Complex.mul_re]
  field_simp

variable {p : ℕ} [Fact p.Prime] [AddCommGroup G] [Module (ZMod p) G]

noncomputable def bilinearPhase (T : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p) (q : G × G) : ℂ :=
  ZMod.stdAddChar (T q.1 q.2)

omit [Fintype G] in
theorem derivative (T : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p) (h : G) :
    multiplicativeDerivative (h,h) (bilinearPhase T) =
    fun q : G × G => ZMod.stdAddChar (-T q.1 h) * ZMod.stdAddChar (-T h q.2 - T h h) := by
  funext q
  rcases q with ⟨x,y⟩
  change ZMod.stdAddChar (T x y) * conj (ZMod.stdAddChar (T (x+h) (y+h))) = _
  rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  simp only [map_add,LinearMap.add_apply]
  abel

theorem each_shift (T : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p) (h : G) :
    Green55.boxNorm4 (multiplicativeDerivative (h,h) (bilinearPhase T)) = 1 := by
  rw [derivative]
  exact box_product (fun x => ZMod.stdAddChar (-T x h))
    (fun y => ZMod.stdAddChar (-T h y - T h h))
    (fun _ => AddChar.norm_apply _ _) (fun _ => AddChar.norm_apply _ _)

end Green55BilinearBoxExtremizers

#print axioms Green55BilinearBoxExtremizers.box_product
#print axioms Green55BilinearBoxExtremizers.derivative
#print axioms Green55BilinearBoxExtremizers.each_shift
