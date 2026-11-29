import Green51HammingBallCosets

/-! # A half-density input reading the data bit named by an address -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold
open scoped Classical Pointwise
namespace Green51AddressPopularity

def readSet {m : ℕ} {Y : Type*} [Fintype Y] (g : Y → Fin m) : Finset (Cube m × Y) :=
  univ.filter fun p => p.1 (g p.2) = 0

noncomputable def readPairs {m : ℕ} {Y : Type*} [Fintype Y] [AddGroup Y] (g : Y → Fin m)
    (d : Cube m × Y) : Finset (Cube m × Y) := (readSet g).filter (fun p => d+p ∈ readSet g)

theorem half_coordinate {m : ℕ} (i : Fin m) :
    2 * ∑ x : Cube m, (if x i=0 then 1 else 0 : ℕ) = 2^m := by
  classical
  let f (x : Cube m) : ℕ := if x i=0 then 1 else 0
  let one : Cube m := fun _ => 1
  have shift : ∑ x : Cube m, f (x+one) = ∑ x, f x :=
    Fintype.sum_equiv (Equiv.addRight one) _ _ (fun _ => rfl)
  have pt (x : Cube m) : f x+f (x+one) = 1 := by
    rcases (show ∀ t : F, t=0 ∨ t=1 from by decide) (x i) with h | h <;>
      simp [f,one,Pi.add_apply,h] <;> decide
  change 2*∑ x, f x = _
  calc _ = (∑ x, f x)+(∑ x, f (x+one)) := by rw [shift]; omega
       _ = _ := by rw [←sum_add_distrib]; simp [pt,Green50Downsets.Cube]

theorem volume {m : ℕ} {Y : Type*} [Fintype Y] (g : Y → Fin m) :
    2*(readSet g).card = Fintype.card Y*2^m := by
  classical
  simp only [readSet,card_filter,Fintype.sum_prod_type]
  rw [sum_comm,mul_sum]
  simp_rw [half_coordinate]
  simp

theorem pairs {m : ℕ} {Y : Type*} [Fintype Y] [AddGroup Y] (g : Y → Fin m) (v : Cube m) :
    2*(readPairs g (v,0)).card = (univ.filter fun y : Y => v (g y)=0).card*2^m := by
  classical
  have eq : readPairs g (v,0) = univ.filter (fun p : Cube m × Y => p.1 (g p.2)=0 ∧ v (g p.2)=0) := by
    ext p
    simp only [readPairs,readSet,mem_filter,mem_univ,true_and,Prod.fst_add,Prod.snd_add,zero_add,Pi.add_apply]
    by_cases h : p.1 (g p.2) = 0 <;> simp [h]
  rw [eq,card_filter,Fintype.sum_prod_type,sum_comm,mul_sum,card_filter,sum_mul]
  apply sum_congr rfl
  intro y _
  by_cases h : v (g y)=0
  · simpa [h] using half_coordinate (g y)
  · simp [h]

end Green51AddressPopularity

#print axioms Green51AddressPopularity.readSet
#print axioms Green51AddressPopularity.readPairs
#print axioms Green51AddressPopularity.half_coordinate
#print axioms Green51AddressPopularity.volume
#print axioms Green51AddressPopularity.pairs
