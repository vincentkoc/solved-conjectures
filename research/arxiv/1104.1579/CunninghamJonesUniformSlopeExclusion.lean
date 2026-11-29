import CunninghamJonesSmallFactorDensity

/-! Uniform neighborhoods of every positive rational degree slope. -/
namespace CunninghamChain.JonesSlope
open Polynomial
open scoped Polynomial

/-- A fixed proportional neighborhood of every positive rational slope eventually excludes
all monic rational factors of degree at most D, apart from X + 2 at the prescribed exception. -/
theorem uniform_rational_band {a b D : ℕ} (ap : 0<a) (bp : 0<b) (dp : 0<D) :
    ∃ K T : ℕ, 0<K ∧ ∀ {t j h : ℕ}, T≤t → Odd t → a*j≤b*t+h → b*t≤a*j+h →
      K*h≤j → ∀ F : ℚ[X], F.Monic → 0<F.natDegree → F.natDegree≤D →
        F∣(jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ) →
        j=t ∧ a=b ∧ F=X+C 2 := by
  let P := 2^(a*D)
  let K := 2*P*D
  let J := 2*P*((a+2*b)*D+1)
  let T := 7+2*b+(a+1)*J
  have pp : 0<P := Nat.two_pow_pos _
  have jpos : 0<J := by dsimp [J];positivity
  have kp : 2≤K := by
    dsimp [K]
    have z := Nat.mul_pos pp dp
    rw [Nat.mul_assoc]
    omega
  refine ⟨K,T,by omega,?_⟩
  intro t j h large odd left right band F hf fd dd divF
  have ht : 7≤t := by dsimp [T] at large;omega
  have tb : 2*b≤t := by dsimp [T] at large;omega
  have small := (Nat.mul_le_mul_right h kp).trans band
  have jb : J≤j := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<a+1)
    have grow : t≤b*t := Nat.le_mul_of_pos_left t bp
    have tcap : t≤(a+1)*j := by rw [Nat.add_mul,Nat.one_mul];omega
    dsimp [T] at large
    omega
  have jp : 0<j := jpos.trans_le jb
  have aj : j≤a*j := Nat.le_mul_of_pos_left j ap
  have range : j<t*(t+1) := by
    have cap : j≤2*b*t := by nlinarith only [aj,left,small]
    have bound := Nat.mul_le_mul_right t tb
    nlinarith only [cap,bound,ht]
  have cut : 2^(a*F.natDegree)*((h+a+2*b)*F.natDegree+1) ≤ j := by
    have pcap : 2^(a*F.natDegree)≤P := Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.mul_le_mul_left a dd)
    have half : 2*(P*(h*D))≤j := by simpa only [K,mul_comm,mul_left_comm,mul_assoc] using band
    have other : 2*(P*((a+2*b)*D+1))≤j := by simpa only [J,mul_assoc] using jb
    calc
      _ ≤ P*((h+a+2*b)*D+1) := Nat.mul_le_mul pcap
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ dd) _)
      _ = P*(h*D)+P*((a+2*b)*D+1) := by ring
      _ ≤ j := by omega
  exact rational_band ht odd jp bp left right range hf fd divF cut

#print axioms uniform_rational_band
end CunninghamChain.JonesSlope
