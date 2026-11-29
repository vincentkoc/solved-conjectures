import CunninghamJonesOrbitParameterCutoff
import CunninghamJonesBoundedFourth
import CunninghamJonesDyadicCubicParameters

/-! Effective size bounds at the minimal shifted Carmichael gcd. -/
namespace CunninghamChain.JonesShiftedFour
open Polynomial
open scoped Classical

private theorem orbit_coordinate_upper (k s n : ℕ) (hs : s≤k+1) :
    (orbit k s n).1≤(k+1)^n ∧ (orbit k s n).2≤(k+1)^(n+1) := by
  induction n with
  | zero => simpa [orbit] using hs
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change k*(orbit k s n).2+(orbit k s n).1≤(k+1)^(n+1+1)
    have inc : (k+1)^n≤(k+1)^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      _ ≤ k*(k+1)^(n+1)+(k+1)^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih.2) (ih.1.trans inc)
      _ = _ := by rw [pow_succ _ (n+1)]; ring

/-- The two divisibility conditions bound the recurrence parameter in terms of the unshifted gcd. -/
theorem orbit_parameter_cap {k s n d : ℕ} (hk : 1<k) (edge : s=k+1 ∨ s+1=k)
    (hn : 2≤n) (hd : 0<d) (dv : ((orbit k s n).2:ℤ)∣(k:ℤ)^d-1)
    (du : ((orbit k s n).1:ℤ)∣(k:ℤ)^d+1) : k≤2^d+2 := by
  obtain ⟨b,sgn,hb⟩ : ∃ b : ℤ, (b=1 ∨ b= -1) ∧ (s:ℤ)=k+b := by
    rcases edge with h|h
    · exact ⟨1,Or.inl rfl,by omega⟩
    · exact ⟨-1,Or.inr rfl,by omega⟩
  have ev := evaluation_pair hb n
  let r := (n-2)/2
  have parity : n=2*r+3 ∨ n+1=2*r+3 := by dsimp [r]; omega
  obtain ⟨x,hx,z⟩ := orbit_interior_root sgn r
  have root : ∃ x : ℝ, |x|<1 ∧ (orbitPolynomial b (2*r+3)).eval₂ (Int.castRingHom ℝ) x=0 :=
    ⟨x,hx,by simpa only [IsRoot,eval_map] using z⟩
  have one : ∃ a : ℤ, (a=1 ∨ a= -1) ∧ (orbitPolynomial b (2*r+3)).eval (k:ℤ)∣(k:ℤ)^d+a := by
    rcases parity with e|e
    · exact ⟨1,Or.inl rfl,by rwa [←e,ev.1]⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [←e,ev.2,sub_eq_add_neg] using dv⟩
  obtain ⟨a,ha,div⟩ := one
  exact_mod_cast OrbitExpansion.parameter_bound_of_root (by omega : 1<2*r+3) hd sgn ha (by omega : 2≤(k:ℤ)) root div

/-- An explicit coefficient cutoff for all noncubic witnesses at shifted gcd four. -/
theorem noncubic_cap {m B : ℕ} (hm : boundedFourth B m) (out : ∀ u, 1<u → cubic u≠m) :
    m≤(2^B+3)^(2*B-1) := by
  obtain ⟨k,s,n,d,hk,_,edge,hn,nd,db,eq,dv,du⟩ := bounded_orbit hm out
  have cap := orbit_parameter_cap hk edge hn (by omega) dv du
  have upper := orbit_coordinate_upper k s n (by omega)
  have kb : k+1≤2^B+3 := by have := Nat.pow_le_pow_right (by decide : 0<2) db; omega
  calc
    m = (orbit k s n).1*(orbit k s n).2 := eq.symm
    _ ≤ (k+1)^n*(k+1)^(n+1) := Nat.mul_le_mul upper.1 upper.2
    _ = (k+1)^(n+(n+1)) := (pow_add ..).symm
    _ ≤ (2^B+3)^(n+(n+1)) := Nat.pow_le_pow_left kb _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- Bound the coefficient using the actual degree of a given reducible polynomial. -/
theorem degree_order_bound {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j)
    (four : (j+1).gcd (ArithmeticFunction.carmichael (m-1))=4)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)))
    (out : ∀ u, 1<u → cubic u≠m) :
    let d := j.gcd (ArithmeticFunction.carmichael m)
    m ≤ (2^d+3)^(2*d-1) :=
  noncubic_cap ⟨hm,j,hj,four,le_rfl,red⟩ out

/-- For Jones's odd dyadic parameter, a noncubic witness forces the same
degree's unshifted gcd to have at least square-root growth in the parameter. -/
theorem dyadic_parameter_cap {t B : ℕ} (odd : Odd t) (hm : boundedFourth B (jonesConstant t))
    (out : ∀ u, 1<u → cubic u≠jonesConstant t) : t≤(B+1)*(2*B-1) := by
  obtain ⟨_,_,n,d,_,_,_,hn,nd,db,_⟩ := bounded_orbit hm out
  have pow2 : 4≤2^B := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤B by omega)
  have cap := noncubic_cap hm out
  have base : 2^B+3≤2^(B+1) := by rw [pow_succ]; omega
  have bound := cap.trans (Nat.pow_le_pow_left base _)
  rw [←pow_mul] at bound
  have dv : 3∣2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have div := Nat.div_mul_cancel dv
  unfold jonesConstant at bound
  by_contra! lt
  have p := Nat.pow_le_pow_right (by decide : 0<2) lt
  rw [pow_succ] at p
  omega
/-- Through T, only logarithmically many prescribed odd parameters can have
a reducible degree at shifted gcd four below the explicit order bound. -/
theorem small_order_parameter_count (T : ℕ) :
    ((Finset.range (T+1)).filter (fun t => 3≤t ∧ Odd t ∧
      ∃ B, boundedFourth B (jonesConstant t) ∧ (B+1)*(2*B-1)<t)).card ≤ 3*(T.log2+1) := by
  classical
  refine (Finset.card_le_card (t:=(Finset.range (T+1)).filter cubicParameter) ?_).trans
    (cubic_parameter_count T)
  intro t ht
  obtain ⟨r,h,odd,B,hm,cut⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨r,h,odd,?_⟩
  by_contra! out
  exact cut.not_ge (dyadic_parameter_cap odd hm out)

#print axioms orbit_parameter_cap
#print axioms noncubic_cap
#print axioms degree_order_bound
#print axioms dyadic_parameter_cap
#print axioms small_order_parameter_count
end CunninghamChain.JonesShiftedFour
