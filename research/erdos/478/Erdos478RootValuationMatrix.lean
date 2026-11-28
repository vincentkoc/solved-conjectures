import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Prime powers from vanishing rows of an integral matrix -/
namespace Erdos478.RootValuation
open Finset Matrix
open scoped Classical
noncomputable section

/-- Factor a fixed integer out of every row in a designated set. -/
theorem row_power_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (S : Finset ι) (p : ℤ) (h : ∀ i∈S, ∀ j, p ∣ A i j) :
    p^S.card ∣ A.det := by
  let d (i : ι) : ℤ := if i∈S then p else 1
  let B : Matrix ι ι ℤ := .of fun i j => if hi : i∈S then (h i hi j).choose else A i j
  have factor : diagonal d * B=A := by
    ext i j
    rw [diagonal_mul]
    by_cases hi : i∈S
    · simpa only [d,B,Matrix.of_apply,if_pos hi,dif_pos hi] using (h i hi j).choose_spec.symm
    · simp [d,B,hi]
  rw [←factor,det_mul,det_diagonal]
  have prod_d : ∏ i,d i=p^S.card := by simp [d]
  rw [prod_d]
  exact dvd_mul_right _ _

/-- Pad the Vandermonde rows with standard coordinate rows, so only the
prescribed evaluation points need to be distinct modulo the prime. -/
def padded {r : ℕ} (a : Fin r → ℤ) (s : ℕ) : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℤ :=
  fromBlocks (vandermonde a) (.of fun i j => a i^(r+j.val)) 0 1

theorem det_padded {r : ℕ} (a : Fin r → ℤ) (s : ℕ) : (padded a s).det=(vandermonde a).det := by
  rw [padded,det_fromBlocks_zero₂₁,det_one,mul_one]

private def indices {r N : ℕ} (hr : r≤N) : (Fin r ⊕ Fin (N-r)) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- On the ordinary polynomial coefficient index set, the selected rows are
evaluation at the chosen integral lifts. -/
def evalMatrix {r N : ℕ} (hr : r≤N) (a : Fin r → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  (padded a (N-r)).reindex (indices hr) (indices hr)

def evalIndex {r N : ℕ} (hr : r≤N) (i : Fin r) : Fin N := indices hr (.inl i)

theorem eval_row {r N : ℕ} (hr : r≤N) (a : Fin r → ℤ) (i : Fin r) (j : Fin N) :
    evalMatrix hr a (evalIndex hr i) j=a i^j.val := by
  obtain ⟨u,rfl⟩ := (indices hr).surjective j
  cases u with
  | inl j => simp [evalMatrix,evalIndex,padded,indices,Matrix.reindex_apply,vandermonde_apply]
  | inr j => simp [evalMatrix,evalIndex,padded,indices,Matrix.reindex_apply]

theorem det_prime {p r N : ℕ} [Fact p.Prime] (hr : r≤N) (a : Fin r → ℤ)
    (inj : Function.Injective fun i => (a i : ZMod p)) : ¬(p:ℤ) ∣ (evalMatrix hr a).det := by
  rw [evalMatrix,det_reindex_self,det_padded,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) _ ≠ 0
  rw [RingHom.map_det]
  convert! det_vandermonde_ne_zero_iff.mpr inj using 2
  ext i j
  simp [vandermonde_apply]

theorem evalIndex_injective {r N : ℕ} (hr : r≤N) : Function.Injective (evalIndex hr) := by
  intro i j eq
  exact Sum.inl.inj ((indices hr).injective eq)

/-- Independent evaluation rows which annihilate the matrix modulo p each
supply one factor of p to its integral determinant. -/
theorem prime_power_det {p r N : ℕ} [Fact p.Prime] (hr : r≤N) (a : Fin r → ℤ)
    (inj : Function.Injective fun i => (a i : ZMod p)) (A : Matrix (Fin N) (Fin N) ℤ)
    (vanish : ∀ i j, (p:ℤ) ∣ (evalMatrix hr a*A) (evalIndex hr i) j) :
    p^r ∣ A.det.natAbs := by
  let J := univ.image (evalIndex hr)
  have size : J.card=r := by rw [Finset.card_image_of_injective _ (evalIndex_injective hr),card_univ,Fintype.card_fin]
  have h := row_power_dvd (evalMatrix hr a*A) J (p:ℤ) (by
    intro i hi j
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact vanish k j)
  rw [size,det_mul,←Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul] at h
  have cp : p.Coprime (evalMatrix hr a).det.natAbs := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    fun d => det_prime hr a inj (Int.natCast_dvd.mpr d)
  exact (cp.pow_left r).dvd_of_dvd_mul_left h

#print axioms evalIndex_injective
#print axioms prime_power_det
#print axioms evalMatrix
#print axioms evalIndex
#print axioms eval_row
#print axioms det_prime
#print axioms row_power_dvd
#print axioms padded
#print axioms det_padded
end
end Erdos478.RootValuation
