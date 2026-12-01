import CunninghamJonesCubicPermutationLaws

/-! The full power of two in the order of a cubic permutation group detects every sign vector. -/
namespace CunninghamChain.JonesCubicShifts
noncomputable section
variable {ι G : Type*} [Fintype ι] [Group G]

def signs (f : G →* (ι → S3)) : G →* (ι → ℤˣ) :=
  MonoidHom.mk' (fun g i => parity (f g i)) (fun g h => by ext i;simp)

def evenEmbedding (f : G →* (ι → S3)) : (signs f).ker →* (ι → alternatingGroup (Fin 3)) :=
  MonoidHom.mk' (fun u i => ⟨f u.1 i,Equiv.Perm.mem_alternatingGroup.mpr (congrFun u.2 i)⟩)
    (fun g h => by ext i; simp)

theorem signs_surjective (f : G →* (ι → S3)) (inj : Function.Injective f)
    (power : 2^Fintype.card ι ∣ Nat.card G) : Function.Surjective (signs f) := by
  classical
  let s := signs f
  have einj : Function.Injective (evenEmbedding f) := by
    intro u v eq
    apply Subtype.ext
    apply inj
    funext i
    exact congrArg Subtype.val (congrFun eq i)
  have ker := Subgroup.card_dvd_of_injective (evenEmbedding f) einj
  have three : Nat.card (alternatingGroup (Fin 3))=3 := by
    have h := two_mul_nat_card_alternatingGroup (α:=Fin 3)
    have six : Nat.card (Equiv.Perm (Fin 3))=6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin];decide
    rw [six] at h
    omega
  have kd : Nat.card s.ker ∣ 3^Fintype.card ι := by simpa only [Nat.card_pi,three,Finset.prod_const,
    Finset.card_univ] using ker
  have cp : Nat.Coprime (2^Fintype.card ι) (Nat.card s.ker) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _ |>.pow_right _).coprime_dvd_right kd
  have mul := s.ker.card_mul_index
  rw [Subgroup.index_ker] at mul
  have dv : 2^Fintype.card ι ∣ Nat.card s.range := cp.dvd_of_dvd_mul_left (mul ▸ power)
  have ambient : Nat.card (ι → ℤˣ) = 2^Fintype.card ι := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_units_int]
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  exact le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
    (ambient ▸ Nat.le_of_dvd Nat.card_pos dv)

#print axioms signs_surjective
end
end CunninghamChain.JonesCubicShifts
