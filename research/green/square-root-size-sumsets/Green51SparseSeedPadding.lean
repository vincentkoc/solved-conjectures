import Green51BirthdayImageSeeds
import Green51SumsetDimensionProducts

/-! # Padding a sparse binary seed to a specified density -/

open scoped Pointwise

open Finset Green53BasisHoles Green51ExponentialDensityRate
namespace Green51BirthdayFlatBound
open scoped Classical
local notation "F" => ZMod 2

theorem padded_seed {N l m k e : ℕ} {A : Finset (Cube N)} (size : A.card=2^m)
    (cap : maxCosetDim F (Cube N) (↑(A+A):Set _)≤k) (support : e≤ m+l) :
    Green51.guaranteedMaxCosetDim (N+l) ((2:ℝ)^e/2^(N+l))≤k+l := by
  let α := (2:ℝ)^m/2^N
  have den : (A.dens:ℝ)=α := by rw [nnratCast_dens,size];simp [α,Cube,Fintype.card_pi]
  have le : α≤1 := by rw [←den];exact_mod_cast A.dens_le_one
  have comp : (2:ℝ)^e/2^(N+l)≤α*1 := by
    calc
      _ ≤ (2:ℝ)^(m+l)/2^(N+l) := by gcongr <;> norm_num
      _ = _ := by simp only [α,pow_add,mul_one];field_simp
  have product := product_bound (m:=N) (n:=l) (α:=α) (β:=1) (by dsimp [α]; positivity) zero_le_one le le_rfl
  have left := (finite_bound A den.symm.le).trans cap
  have trans := monotone_density (n:=N+l) comp (by simpa using le)
  exact (trans.trans product).trans (Nat.add_le_add left (dimension_bound l le_rfl))

theorem coordinate_seed {n e : ℕ} (size : e≤n) :
    Green51.guaranteedMaxCosetDim n ((2:ℝ)^e/2^n)≤e := by
  let N := n-e
  let A : Finset (Cube N) := {0}
  have card : A.card=2^0 := by simp [A]
  have cap : maxCosetDim F (Cube N) (↑(A+A):Set _)≤0 := by simp [A,maxCosetDim_singleton]
  have joint := padded_seed (l:=e) card cap (by simp : e≤0+e)
  simpa only [show N+e=n from Nat.sub_add_cancel size,zero_add] using joint

end Green51BirthdayFlatBound

#print axioms Green51BirthdayFlatBound.padded_seed
#print axioms Green51BirthdayFlatBound.coordinate_seed
