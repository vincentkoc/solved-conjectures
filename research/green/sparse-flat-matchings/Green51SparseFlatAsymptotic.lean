import Green51SparseFullDensity

/-! # The finite minimum at prescribed input size and output density -/

open scoped Pointwise

open Finset Module Green53BasisHoles Filter
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise Topology
local notation "F" => ZMod 2

noncomputable def least_dimension (n b : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ A : Finset (Cube n), A.card = 2^((n+1)/2) ∧
    2^n ≤ 2^b*(A+A).card ∧ maxCosetDim F (Cube n) (↑(A+A):Set _) = r}

theorem all_dense_lower {n b : ℕ} (D : Finset (Cube n)) (mass : 2^n ≤ 2^b*D.card) :
    Nat.log 2 n - (Nat.log 2 (b+2)+1) ≤ maxCosetDim F (Cube n) (↑D:Set _) := by
  let c := Nat.log 2 (b+2)+1
  let r := Nat.log 2 n-c
  by_cases fit : c ≤ Nat.log 2 n
  · have non : n≠0 := by intro h;rw [h] at fit;simp [c] at fit
    have eq : Nat.log 2 n=r+c := (Nat.sub_add_cancel fit).symm
    have above := Nat.pow_log_le_self 2 non
    rw [eq,pow_add] at above
    have p : b+2 ≤ 2^c := (Nat.lt_pow_succ_log_self (by decide) (b+2)).le
    have sr : r≤2^r := (Nat.lt_pow_self (by decide : 1<2)).le
    apply Green51SidonThinning.forced_dimension D mass
    change (b+1)*2^r+r ≤ n
    calc
      _ ≤ (b+2)*2^r := by nlinarith only [sr]
      _ ≤ 2^r*2^c := by simpa only [Nat.mul_comm (2^r)] using Nat.mul_le_mul_right (2^r) p
      _ ≤ n := above
  · change Nat.log 2 n-c ≤ _
    rw [Nat.sub_eq_zero_of_le (by omega)]
    exact Nat.zero_le _

theorem finite_sandwich {n b : ℕ} (large : 2^28+8 ≤ n) (hb : 9 ≤ b) :
    Nat.log 2 n - (Nat.log 2 (b+2)+1) ≤ least_dimension n b ∧
      least_dimension n b ≤ cut_dim n + 7 := by
  obtain ⟨A,sz,dense,rank⟩ := critical_dense large
  have p : 512≤2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  have enough := dense.trans (Nat.mul_le_mul_right (A+A).card p)
  let D := {r : ℕ | ∃ B : Finset (Cube n), B.card=2^((n+1)/2) ∧
    2^n ≤ 2^b*(B+B).card ∧ maxCosetDim F (Cube n) (↑(B+B):Set _) = r}
  have witness : maxCosetDim F (Cube n) (↑(A+A):Set _) ∈ D := ⟨A,sz,enough,rfl⟩
  obtain ⟨B,_,mass,beq⟩ := Nat.sInf_mem (show D.Nonempty from ⟨_,witness⟩)
  exact ⟨(all_dense_lower _ mass).trans_eq beq,(Nat.sInf_le witness).trans rank⟩

theorem canonical_upper {n : ℕ} (large : 2^28+8 ≤ n) :
    Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)) ≤ cut_dim n + 7 := by
  obtain ⟨A,sz,_,cap⟩ := critical_dense large
  have den : 1/Real.sqrt ((2:ℝ)^n) ≤ (A.dens:ℝ) := by
    rw [nnratCast_dens,sz]
    simpa [Cube,Fintype.card_pi] using Green51BirthdayFlatBound.square_root_comparison n
  exact (Green51ExponentialDensityRate.finite_bound A den).trans cap

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.least_dimension
#print axioms Green51SparseFlatMatchings.all_dense_lower
#print axioms Green51SparseFlatMatchings.finite_sandwich
#print axioms Green51SparseFlatMatchings.canonical_upper
