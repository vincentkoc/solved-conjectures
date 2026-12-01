import Green51SparsePowerCoverLaw

/-! # Field degrees realizing the full sparse power index -/

open scoped Pointwise

open Finset Green51FibreBalance Green51PowerOrbitOptima Green51RandomFrobeniusShears

namespace Green51SparseOrbitCounts

def sparseIndex (i : ℕ) : ℕ := 2^(i+3)-3

def extensionDegree (i : ℕ) : ℕ := (sparseIndex i).totient*(2*(i+3))

theorem index_size (i : ℕ) : sparseIndex i+3=2^(i+3) ∧ 0 < sparseIndex i := by
  have h := Nat.one_le_two_pow (n:=i)
  simp only [sparseIndex,pow_add]
  norm_num
  omega

theorem degree_lower (i : ℕ) : i+3 ≤ extensionDegree i := by
  have p := Nat.totient_pos.mpr (index_size i).2
  have h := Nat.mul_le_mul_right (2*(i+3)) p
  unfold extensionDegree
  omega

theorem realized_gcd (i : ℕ) :
    (2^((i+3)+extensionDegree i)-3).gcd (2^extensionDegree i-1)=sparseIndex i := by
  let m := extensionDegree i
  let e := i+3
  let t := sparseIndex i
  have h := (index_size i).1
  have odd : Odd t := by
    refine ⟨4*2^i-2,?_⟩
    dsimp [t,sparseIndex]
    rw [pow_add]
    norm_num
    have := Nat.one_le_two_pow (n:=i)
    omega
  have eq := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr odd)).pow (2*e)
  have modEq : 1 ≡ 2^m [MOD t] := by
    simpa only [m,extensionDegree,t,e,one_pow,←pow_mul] using eq.symm
  have divides := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n:=m))).mp modEq
  have repr : 2^(e+m)-3=t+2^e*(2^m-1) := by
    rw [pow_add,Nat.mul_sub_left_distrib,Nat.mul_one]
    have l := Nat.le_mul_of_pos_right (2^e) (Nat.two_pow_pos m)
    change t+3=2^e at h
    omega
  change (2^(e+m)-3).gcd (2^m-1)=t
  rw [repr,Nat.gcd_add_mul_right_left,Nat.gcd_eq_left divides]

theorem realized_orbit {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K] (i : ℕ)
    (dim : Fintype.card K=2^extensionDegree i) :
    (orbit K (2^((i+3)+extensionDegree i)-3)).card*sparseIndex i=2^extensionDegree i-1 := by
  have l : 3 ≤ i+3+extensionDegree i := by omega
  have v := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have p : 0 < 2^((i+3)+extensionDegree i)-3 := by omega
  have eq := orbit_card (K:=K) p
  rwa [dim,realized_gcd] at eq

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.sparseIndex
#print axioms Green51SparseOrbitCounts.extensionDegree
#print axioms Green51SparseOrbitCounts.index_size
#print axioms Green51SparseOrbitCounts.degree_lower
#print axioms Green51SparseOrbitCounts.realized_gcd
#print axioms Green51SparseOrbitCounts.realized_orbit
