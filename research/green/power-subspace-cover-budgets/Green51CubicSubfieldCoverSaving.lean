import Green51ScaledSubfieldAvoidance
import Green51CubeExtensionPowerIndex
import Green51FrobeniusCriticalExponent

/-! # two-thirds of the field dimension suffices for a fixed Frobenius shear -/

open scoped Pointwise

open Green51FibreBalance Green51FrobeniusCubicOrbit

namespace Green51PowerSubspaceCovers

theorem conductor (j : ℕ) : ∃ a : ℕ,0 < a ∧ a < 2^(117*(6*j+1))-1 ∧
    (2^(39*(6*j+1))-1) ∣ a ∧ (2^(117*(6*j+1))-1) ∣ (2^15-3)*a := by
  obtain ⟨s,hs⟩ := smaller_field_order j
  let a := (2^(39*(6*j+1))-1)*s
  have eq : 2^(117*(6*j+1))-1=6553*a := by
    rw [hs];dsimp [a];ac_rfl
  have pos : 1 < (2:ℕ)^(117*(6*j+1)) := one_lt_pow₀ (by decide) (by omega)
  refine ⟨a,by omega,by omega,⟨s,rfl⟩,⟨5,?_⟩⟩
  rw [eq];norm_num;omega

theorem subfield_saving {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]
    (j : ℕ) (dim : Module.finrank F K=117*(6*j+1)) :
    attainable K (78*(6*j+1)) 15 := by
  classical
  let n := 39*(6*j+1)
  let k := GaloisField 2 n
  letI : Fintype k := Fintype.ofFinite _
  have kd : Module.finrank F k=n := GaloisField.finrank 2 (by dsimp [n];omega)
  have qc : Fintype.card K=2^(117*(6*j+1)) := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have kc : Fintype.card k=2^(39*(6*j+1)) := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,kd]
  have dvd : Module.finrank F k ∣ Module.finrank F K := by rw [kd,dim];exact ⟨3,by dsimp [n];omega⟩
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd dvd
  obtain ⟨a,pos,small,inner,outer⟩ := conductor j
  rw [←kc] at inner
  rw [←qc] at outer small
  obtain ⟨U,ud,miss⟩ := scaled_subfield ι pos small inner outer
  have odd : Odd (117*(6*j+1)) := ⟨351*j+58,by omega⟩
  apply (exact_budget dim odd (78*(6*j+1)) 13).mpr
  refine ⟨U,?_,miss⟩
  have rel := Submodule.finrank_quotient_add_finrank U
  rw [ud,kd,dim] at rel
  dsimp [n] at rel
  omega

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.conductor
#print axioms Green51PowerSubspaceCovers.subfield_saving
