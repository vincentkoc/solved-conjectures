import Green53CriticalOverlapMass
import Green53CriticalMaskProducts
import Green53SubspaceChannelCounts

/-! # Overlap energies of two half-size masks -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

theorem overlap_zero (S : Finset W) : overlap_count S 0=S.card := by
  unfold overlap_count
  congr 1
  ext x
  simp

theorem energy_full (S : Finset W) (half : 2*S.card=Fintype.card W) :
    overlap_energy S ⊤=1/4 := by
  classical
  let e : (W×(⊤:Submodule F W))≃W×W :=
    { toFun := fun z => (z.1,z.1+z.2.val)
      invFun := fun z => (z.1,⟨z.2-z.1,by trivial⟩)
      left_inv := by rintro ⟨x,⟨y,hy⟩⟩; simp
      right_inv := by rintro ⟨x,y⟩; simp }
  let P := fun x : W => x∈S
  have m := (mass_equiv e (fun z => P z.1 ∧ P z.2)).trans (mass_pair P P)
  rw [←section_energy]
  change mass (fun z : W×(⊤:Submodule F W) => P (e z).1 ∧ P (e z).2)=1/4
  rw [m,mass_finset P S (fun _ => Iff.rfl)]
  have num : 2*(S.card:ℝ)=Fintype.card W := by exact_mod_cast half
  have pos : 0<(Fintype.card W:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [show (S.card:ℝ)=(Fintype.card W:ℝ)/2 by linarith]
  field_simp
  <;> ring

theorem energy_paired (S T : Finset W) (hs : 2*S.card=Fintype.card W)
    (ht : 2*T.card=Fintype.card W)
    (off : ∀ u : W,u≠0 → 2*(overlap_count S u+overlap_count T u)≤Fintype.card W)
    (H : Submodule F W) :
    overlap_energy S H+overlap_energy T H≤(1+1/(Fintype.card H:ℝ))/2 := by
  classical
  let M : ℝ := Fintype.card W
  let h : ℝ := Fintype.card H
  have hm : 0<M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have hh : 0<h := by dsimp [h]; exact_mod_cast Fintype.card_pos
  have each (u : H) :
      2*((overlap_count S u.val:ℝ)+overlap_count T u.val)≤M+(if u=0 then M else 0) := by
    by_cases z : u=0
    · subst u
      simp only [ZeroMemClass.coe_zero,overlap_zero,if_pos rfl]
      dsimp [M]
      exact_mod_cast (by omega : 2*(S.card+T.card)≤Fintype.card W+Fintype.card W)
    · rw [if_neg z,add_zero]
      dsimp [M]
      exact_mod_cast off u.val (fun hv => z (Subtype.ext hv))
  have all := sum_le_sum (s:=(univ:Finset H)) (fun u _ => each u)
  simp only [←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true] at all
  change ((∑ u : H,(overlap_count S u.val:ℝ))/(M*h)+(∑ u : H,(overlap_count T u.val:ℝ))/(M*h))≤(1+1/h)/2
  rw [←add_div]
  apply (div_le_iff₀ (mul_pos hm hh)).mpr
  have alg : (1+1/h)/2*(M*h)=(h*M+M)/2 := by field_simp <;> ring
  rw [alg]
  dsimp [h]
  linarith

theorem proper_binary_size {K : ℕ} (H : Submodule F (Cube K)) (proper : H≠⊤) :
    2*Fintype.card H≤2^K := by
  have sz := proper_size H proper
  have volume (V : Type) [Fintype V] [AddCommGroup V] [Module F V] :
      Fintype.card V=2^(Module.finrank F V) := by
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
  rw [volume ↥H] at sz ⊢
  simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,ZMod.card] at sz
  have rank : Module.finrank F H<K := by
    by_contra! le
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) le)) sz
  rw [Nat.mul_comm,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) rank

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.overlap_zero
#print axioms Green53CriticalPairCodimension.energy_full
#print axioms Green53CriticalPairCodimension.energy_paired
#print axioms Green53CriticalPairCodimension.proper_binary_size
