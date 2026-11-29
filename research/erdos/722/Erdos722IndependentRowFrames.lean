import Erdos722BinaryScalarProbes
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! # Independent ordered binary rows give forbidden two-character quotients -/
namespace Erdos722.IndexFourMotions
open Finset FourPoint IndexTwoMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

abbrev Rows (d : ℕ) := Fin 4 → Scalars d

def readRows (m : Rows d) : Scalars d →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun z j := ∑ i,m j i*z i
  map_add' z w := by funext j;simp [mul_add,sum_add_distrib]
  map_smul' a z := by
    funext j
    change (∑ i,m j i*(a*z i))=a*∑ i,m j i*z i
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem read_single (m : Rows d) (i : Option (Fin d)) (j : Fin 4) :
    readRows m (Pi.single i 1) j=m j i := by
  change (∑ k,m j k*Pi.single (M:=fun _ => ZMod 2) i 1 k)=m j i
  rw [sum_eq_single i]
  · simp
  · intro k _ ne;simp [Pi.single,Function.update_of_ne ne]
  · simp

theorem read_onto {m : Rows d} (hi : LinearIndependent (ZMod 2) m) : Function.Surjective (readRows m) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [←span_flip_eq_top_iff_linearIndependent.mpr hi]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨Pi.single i 1,funext (read_single m i)⟩

def coordinatePair (m : Rows d) : Datum d →+ Fibre where
  toFun v := (readRows m (fun i => (v i).1) 0+readRows m (fun i => (v i).2) 2,
    readRows m (fun i => (v i).1) 1+readRows m (fun i => (v i).2) 3)
  map_zero' := by simp [readRows]
  map_add' v w := by ext <;> simp [readRows,mul_add,sum_add_distrib] <;> abel

theorem read_pair (m : Rows d) (z : Scalars d) : rowMap (coordinatePair m) z=
    ((readRows m z 0,readRows m z 1),(readRows m z 2,readRows m z 3)) := by
  ext <;> simp [rowMap,liftScalar,coordinatePair,readRows,smul_eq_mul]

theorem rows_realized {m : Rows d} (hi : LinearIndependent (ZMod 2) m) :
    IndependentRows (coordinatePair m) := by
  rintro ⟨⟨a,b⟩,c,e⟩
  obtain ⟨z,h⟩ := read_onto hi ![a,b,c,e]
  exact ⟨z,by rw [read_pair,h];rfl⟩

theorem independent_count (hd : 3≤d) : Nat.card {m : Rows d // LinearIndependent (ZMod 2) m}=
    (2^(d+1)-1)*(2^(d+1)-2)*(2^(d+1)-4)*(2^(d+1)-8) := by
  have dim : Module.finrank (ZMod 2) (Scalars d)=d+1 := by simp [Scalars]
  rw [card_linearIndependent (by omega : 4≤Module.finrank (ZMod 2) (Scalars d)),dim]
  simp [Fin.prod_univ_succ,mul_assoc]

#print axioms rows_realized
#print axioms independent_count
end
end Erdos722.IndexFourMotions
