import CunninghamJonesParameterLacunarity
import CunninghamJonesSmallDegrees

/-! Reduce the unrestricted Jones parameter range in coprime degrees to the
published generalized Ramanujan–Nagell table for S = {2,3} and b = −33. -/
namespace CunninghamChain.JonesParameterGap
open Polynomial JonesLucasCoefficients

/-- The positive odd multiples of three in the positive S-unit part of the
published row x²−33=y, S={2,3}. Only the forward inclusion is needed. -/
def TableMinus33 : Prop :=
  ∀ x a b : ℕ, Odd x → 3 ∣ x → x^2=33+2^a*3^b → x ∈ ({9,15,111}:Finset ℕ)

theorem location_of_table (tab : TableMinus33) {t : ℕ} (ht : exceptional t) : t=3 ∨ t=9 := by
  obtain ⟨h,ot,j,hj,cp,re⟩ := ht
  obtain ⟨u,_,eq⟩ := norm_of_reducible h ot hj cp re
  let x := 3*(2*u+1)
  have e : x^2=33+2^(t+3)*3^1 := by dsimp [x]; nlinarith
  have mem := tab x (t+3) 1 (by exact ⟨3*u+1,by dsimp [x]; omega⟩)
    (dvd_mul_right 3 _) e
  have unique {m n : ℕ} (eq : (2:ℕ)^m=2^n) : m=n := Nat.pow_right_injective (by decide) eq
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with e9|e15|e111
  · rw [e9] at e
    have a : 2^(t+3)=2^4 := by norm_num at e ⊢; omega
    have := unique a
    omega
  · left
    rw [e15] at e
    have a : 2^(t+3)=2^6 := by norm_num at e ⊢; omega
    have := unique a
    omega
  · right
    rw [e111] at e
    have a : 2^(t+3)=2^12 := by norm_num at e ⊢; omega
    have := unique a
    omega

#print axioms location_of_table

/-- The earlier fixed-coefficient large-degree cutoff. -/
def cutoff (m : ℕ) : ℕ := 4^(4+(m-1)^2+m^2)

private theorem le_cutoff {m j : ℕ} (hm : 2 ≤ m)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) : j+1 ≤ cutoff m :=
  le_of_not_gt (fun large => red (jones_irreducible_of_large_degree m j hm large))

private theorem degree_at_342 {j : ℕ} (hj : 0<j) (cop : j.Coprime (Nat.totient 342))
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    30 ∣ j+1 ∧ 59 ≤ j ∧ j+1 ≤ cutoff 342 := by
  obtain ⟨u,hu,prod,up,_,_⟩ := JonesRoughDegrees.consecutive_split_of_reducible
    (m:=342) (by decide) hj cop red
  have h18 : u=18 := by
    rcases lt_trichotomy u 18 with low|eq|hi
    · have := Nat.mul_le_mul (by omega : u≤17) (by omega : u+1≤18)
      omega
    · exact eq
    · have := Nat.mul_le_mul (by omega : 19≤u) (by omega : 20≤u+1)
      omega
  subst u
  change (18:ZMod 341)^(j+1)=1 at up
  have period : (18:ZMod 341)^30=1 := by decide +kernel
  have rem : (18:ZMod 341)^((j+1)%30)=1 := by
    calc
      _ = (18:ZMod 341)^((j+1)%30+30*((j+1)/30)) := by rw [pow_add,pow_mul,period,one_pow,mul_one]
      _ = 1 := by rw [Nat.mod_add_div]; exact up
  have cert : ∀ i : Fin 30, (18:ZMod 341)^i.val=1 → i.val=0 := by decide +kernel
  have zero := cert ⟨(j+1)%30,Nat.mod_lt _ (by decide)⟩ rem
  change (j+1)%30=0 at zero
  refine ⟨Nat.dvd_of_mod_eq_zero zero,?_,?_⟩
  · by_contra! low
    have bound : j<35 := by omega
    have six := (small_degree_reducible_iff (by decide) hj bound cop).mp red
    omega
  · exact le_cutoff (by decide) red

/-- Under the published integral S-unit table, every exceptional pair is the
known cubic at parameter three or belongs to one explicit bounded slice at nine. -/
theorem exceptional_pair_of_table (tab : TableMinus33) {t j : ℕ} (ht : 3≤t) (ot : Odd t)
    (hj : 0<j) (cop : j.Coprime (jonesConstant t).totient)
    (red : ¬Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))) :
    (t=3 ∧ j=3) ∨ (t=9 ∧ 30 ∣ j+1 ∧ 59≤j ∧ j+1 ≤ cutoff 342) := by
  rcases location_of_table tab ⟨ht,ot,j,hj,cop,red⟩ with rfl|rfl
  · apply Or.inl
    refine ⟨rfl,?_⟩
    rw [show jonesConstant 3=6 by decide] at cop red
    by_cases small : j<35
    · exact ((small_degree_reducible_iff (by decide) hj small cop).mp red).2
    · by_contra ne
      exact red ((jones_first_parameter_irreducible_iff j (by omega)).mpr ne)
  · apply Or.inr
    rw [show jonesConstant 9=342 by decide] at cop red
    exact ⟨rfl,degree_at_342 hj cop red⟩

#print axioms exceptional_pair_of_table

end CunninghamChain.JonesParameterGap
