import HosoyaWindowValuationUnit
import HosoyaBalancedSignCells

/-! Independent Jacobi signs inside an arbitrary prescribed congruence class,
using one exclusive odd valuation for each selected numerator. -/
namespace Arxiv.«2211.10788».HosoyaCharacterWindows
open Finset PrimeObstruction
open scoped Classical

def privateOdd {ι : Type*} (T : Finset ι) (a : ι→ℕ) (m : ℕ) : Prop :=
  ∀ i∈T,∃ p : ℕ,p.Prime ∧ 2<p ∧ ¬p∣m ∧ Odd ((a i).factorization p) ∧
    ∀ j∈T,j≠i → ¬p∣a j

def baseClass {D : ℕ} (m r : ℕ) (u : (ZMod D)ˣ) : Prop := (u:ZMod D).val ≡ r [MOD m]

theorem private_odd_count {ι : Type*} (T : Finset ι) (a : ι→ℕ) (s : ι→ℤ) {D : ℕ}
    [NeZero D] (m r : ℕ) (hm : m∣D) (four : 4∣D) (period : ∀ i∈T,4*a i∣D)
    (his : privateOdd T a m) (sign : ∀ i∈T,s i=1 ∨ s i= -1) :
    2^T.card*(cell (baseClass (D:=D) m r) (fun i => unitSymbol (a i:ℤ)) s T).card =
      (univ.filter (baseClass (D:=D) m r)).card := by
  classical
  apply count_cells _ _ _ _ (fun i hi u => symbol_sign (by simpa using period i hi) u) sign
  intro i hi
  obtain ⟨p,hp,odd,np,exp,other⟩ := his i hi
  obtain ⟨u,fix',sym⟩ := valuation_unit four hp odd
  refine ⟨Equiv.mulLeft u,?_,?_,?_⟩
  · intro g
    have prod : ((↑(u*g):ZMod D).val) ≡ (u:ZMod D).val*(g:ZMod D).val [MOD D] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simp
    have eq := (prod.of_dvd hm).trans ((fix' m hm np).mul (Nat.ModEq.refl (g:ZMod D).val))
    rw [one_mul] at eq
    exact ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩
  · intro g
    change unitSymbol (a i:ℤ) (u*g)=_
    rw [symbol_mul (by simpa using period i hi),sym _ (period i hi),exp.neg_one_pow,neg_one_mul]
  · intro j hj ne g
    change unitSymbol (a j:ℤ) (u*g)=_
    rw [symbol_mul (by simpa using period j hj),sym _ (period j hj),
      Nat.factorization_eq_zero_of_not_dvd (other j hj ne),pow_zero,one_mul]

def jointPeriod {ι : Type*} (T : Finset ι) (a : ι→ℕ) (m : ℕ) := 4*m*∏ i∈T,a i

theorem jointPeriod_spec {ι : Type*} (T : Finset ι) (a : ι→ℕ) {m : ℕ}
    (hm : 0 < m) (pos : ∀ i∈T,0<a i) :
    0<jointPeriod T a m ∧ m∣jointPeriod T a m ∧ 4∣jointPeriod T a m ∧
      ∀ i∈T,4*a i∣jointPeriod T a m := by
  unfold jointPeriod
  refine ⟨Nat.mul_pos (by positivity) (prod_pos pos),?_,?_,?_⟩
  · exact (dvd_mul_left m 4).trans (dvd_mul_right ..)
  · exact (dvd_mul_right 4 m).trans (dvd_mul_right ..)
  · intro i hi
    rw [mul_assoc]
    exact Nat.mul_dvd_mul_left 4 ((dvd_prod_of_mem a hi).trans (dvd_mul_left ..))

#print axioms private_odd_count
#print axioms jointPeriod_spec
end Arxiv.«2211.10788».HosoyaCharacterWindows
