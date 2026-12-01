import Erdos478SignedRencontresFibres
import Erdos478ConditionedFibreAverages

/-! Point masses for either sign of a uniformly chosen permutation. -/
namespace Erdos478.ParityResolved
open Equiv Finset LowGapAction FrobeniusCertificates FrobeniusCounts
open scoped Classical
noncomputable section

theorem twice_parity_count (k b : ℕ) (s : ℤˣ) (hb : b≤k) :
    2*((univ.filter (fun g : Perm (Fin k) ↦ pointCount g=b ∧ Perm.sign g=s)).card:ℤ) =
      (k.choose b*numDerangements (k-b):ℕ)+(s:ℤ)*signExcess k b := by
  let T := univ.filter (fun g : Perm (Fin k) ↦ pointCount g=b)
  have iden (r : ℤˣ) : (if r=s then (2:ℤ) else 0)=1+(s:ℤ)*(r:ℤ) := by
    rcases Int.units_eq_one_or r with rfl|rfl <;> rcases Int.units_eq_one_or s with rfl|rfl <;> decide
  have sum := sum_congr (s₁:=T) (s₂:=T) rfl (fun g _ ↦ iden (Perm.sign g))
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib,sum_const,nsmul_eq_mul,
    mul_one,←mul_sum] at sum
  simp only [T,filter_filter,count_exact k b hb,signed_rencontres k b hb] at sum
  exact_mod_cast sum

def parityAtom (k b : ℕ) (s : ℤˣ) : ℝ :=
  (((k.choose b*numDerangements (k-b):ℕ):ℝ)+(s:ℤ)*signExcess k b)/k.factorial

theorem sign_atom (k b : ℕ) (s : ℤˣ) (hk : 2≤k) (hb : b≤k) :
    uniform {g : Perm (Fin k) // Perm.sign g=s}
      (fun g ↦ if pointCount g.val=b then (1:ℝ) else 0)=parityAtom k b s := by
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  let χ : Perm (Fin k) →* ℤˣ := Perm.sign
  have mass : uniform (Perm (Fin k)) (fun g ↦ if χ g=s then 1 else 0)=1/2 := by
    rw [quotient_mean χ (Perm.sign_surjective (Fin k)) (fun t ↦ if t=s then 1 else 0)]
    have card : Fintype.card ℤˣ=2 := by decide
    rcases Int.units_eq_one_or s with rfl|rfl <;> norm_num [uniform,card]
  let w (g : Perm (Fin k)) : ℝ := if pointCount g=b then 1 else 0
  change uniform {g : Perm (Fin k) // χ g=s} (fun g ↦ w g.val)=_
  trans uniform (Perm (Fin k)) (fun g ↦ if χ g=s then w g else 0)/
      uniform (Perm (Fin k)) (fun g ↦ if χ g=s then 1 else 0)
  · convert! (conditioned_uniform (fun g ↦ χ g=s) w).symm using 1 <;> congr!
  rw [mass]
  have ind (g : Perm (Fin k)) : (if χ g=s then w g else 0)=
      (if pointCount g=b ∧ Perm.sign g=s then 1 else 0) := by
    dsimp [w,χ];split_ifs <;> simp_all
  simp only [ind,uniform,LinearMap.coe_mk,AddHom.coe_mk,sum_boole,Fintype.card_perm,Fintype.card_fin]
  have twice := twice_parity_count k b s hb
  have eq : 2*((univ.filter (fun g : Perm (Fin k) ↦ pointCount g=b ∧ Perm.sign g=s)).card:ℝ)=
      ((k.choose b*numDerangements (k-b):ℕ):ℝ)+(s:ℤ)*signExcess k b := by exact_mod_cast twice
  unfold parityAtom
  rw [←eq]
  ring

#print axioms sign_atom
#print axioms twice_parity_count
#print axioms parityAtom
end
end Erdos478.ParityResolved
