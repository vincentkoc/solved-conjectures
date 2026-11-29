import CunninghamJonesJointFactorOrders
import CunninghamJonesFourthOrderOrbits

/-! The cubic family and the signed Pell equation at the minimal shifted gcd. -/
namespace CunninghamChain.JonesShiftedFour
open Polynomial ArithmeticFunction

/-- The minimal shifted gcd occurs at m when some positive degree witnesses reducibility. -/
def exceptional (m : ℕ) : Prop := 3 ≤ m ∧ ∃ j : ℕ, 0<j ∧ (j+1).gcd (carmichael (m-1))=4 ∧
  ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))

def cubic (u : ℕ) := u*(u*(u-1)+1)

/-- Degree three witnesses both reducibility and the minimal shifted exponent on the cubic family. -/
theorem cubic_degree_three {u : ℕ} (hu : 1<u) : 3 ≤ cubic u ∧
    Nat.gcd 4 (carmichael (cubic u-1))=4 ∧
    ¬Irreducible ((jonesSumPolynomial (cubic u) 3).map (Int.castRingHom ℚ)) := by
  have m : 3 ≤ cubic u := by
    unfold cubic
    nlinarith [Nat.sub_add_cancel (show 1 ≤ u by omega),Nat.mul_le_mul_left u (show 1 ≤ u-1 by omega)]
  have root : ((jonesSumPolynomial (cubic u) 3).map (Int.castRingHom ℚ)).IsRoot (-(u:ℚ)) := by
    change Polynomial.eval _ _ = 0
    simp [jonesSumPolynomial,cubic,Finset.sum_range_succ,Nat.cast_sub (show 1 ≤ u by omega)]
    ring
  have red : ¬Irreducible ((jonesSumPolynomial (cubic u) 3).map (Int.castRingHom ℚ)) := by
    intro h
    have hd := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root h root)
    rw [natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape _ _).1] at hd
    contradiction
  have four := JonesOrderSparsity.shifted_gcd_lower m (by decide : 0<3) red
  exact ⟨m,Nat.le_antisymm (Nat.gcd_le_left _ (by decide)) four,red⟩

/-- Every coefficient in the cubic family attains the minimal shifted gcd. -/
theorem cubic_exceptional {u : ℕ} (hu : 1<u) : exceptional (cubic u) := by
  obtain ⟨bound,four,red⟩ := cubic_degree_three hu
  exact ⟨bound,3,by decide,four,red⟩

/-- At shifted exponent four the ordered factor pair satisfies the negative signed Pell equation. -/
theorem conic_of_four {u v : ℕ} (hu : 1<u) (hv : u<v)
    (pow : u^4 ≡ 1 [MOD (u*v-1)]) :
    ∃ k : ℕ, 0<k ∧ (v:ℤ)^2-(k:ℤ)*u*v-(u:ℤ)^2= -(k:ℤ) := by
  let M := u*v-1
  have full : 1 ≤ u*v := Nat.mul_pos (by omega) (by omega)
  have uv : u*v ≡ 1 [MOD M] := by
    apply Nat.modEq_iff_dvd.mpr
    exact ⟨-1,by dsimp [M]; rw [Nat.cast_sub full]; push_cast; ring⟩
  have h₁ := pow.mul_right (v^2)
  have h₂ := (uv.pow 2).mul_left (u^2)
  have same : u^4*v^2=u^2*((u*v)^2) := by ring
  rw [same] at h₁
  have congr : u^2 ≡ v^2 [MOD M] := by simpa [M] using h₂.symm.trans h₁
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hv.le _)).mp congr
  have vu : u^2<v^2 := Nat.pow_lt_pow_left hv (by decide)
  have pos : 0<k := by
    by_contra! z
    obtain rfl : k=0 := by omega
    simp only [Nat.mul_zero] at hk
    omega
  have eq : v^2 = u^2 + M*k := by omega
  have cast := congrArg (fun t : ℕ => (t:ℤ)) eq
  dsimp [M] at cast
  push_cast [Nat.cast_sub full] at cast
  exact ⟨k,pos,by linarith only [show (v:ℤ)^2-k*u*v-(u:ℤ)^2 + k = (v:ℤ)^2-((u:ℤ)^2+((u:ℤ)*v-1)*k) by ring,cast]⟩

/-- Outside the cubic family every admissible pair occurs at least two steps
after a boundary pair in a primitive signed Pell orbit. -/
theorem tail_of_exceptional {m : ℕ} (hm : exceptional m)
    (notCubic : ∀ u, 1<u → cubic u ≠ m) :
    ∃ k s r : ℕ, 0<k ∧ 1<s ∧ (s=k+1 ∨ s+1=k) ∧ product k s (r+2)=m := by
  obtain ⟨bound,j,hj,four,red⟩ := hm
  obtain ⟨u,v,hu,le,prod,cop,_,pow⟩ := JonesOrderSparsity.factor_orders bound hj red
  have lt : u<v := by
    by_contra! ge
    obtain rfl := le_antisymm le ge
    simp_all
  rw [four,←prod] at pow
  obtain ⟨k,hk,eq⟩ := conic_of_four hu lt pow
  obtain ⟨s,n,hs,sp,orb⟩ := orbit_of_conic (by omega) lt cop (Or.inr eq)
  cases n with
  | zero =>
    have := congrArg Prod.fst orb
    simp [orbit] at this
    omega
  | succ n =>
    cases n with
    | zero =>
      have l := congrArg Prod.fst orb
      have h := congrArg Prod.snd orb
      simp [orbit] at l h
      subst s
      have vz : (v:ℤ)=(k:ℤ)*u+1 := by exact_mod_cast h.symm
      rw [vz] at eq
      have denom : ((u:ℤ)+1)*((k:ℤ)+1-u)=0 := by linear_combination eq
      have ku : k+1=u := by rcases mul_eq_zero.mp denom with z|z <;> omega
      apply False.elim (notCubic u hu ?_)
      unfold cubic
      rw [←prod,←h]
      rw [show u-1=k by omega,Nat.mul_comm u k]
    | succ r =>
      exact ⟨k,s,r,hk,sp,hs,by simp [product,orb,prod]⟩

#print axioms tail_of_exceptional

#print axioms cubic_exceptional
end CunninghamChain.JonesShiftedFour
