import Green51BinaryColumnWeights

/-! # Four exceptional word weights have zero vector sum -/
open Finset Green50Downsets Green50Sharp Green51Hadamard
open scoped Classical
namespace Green51ColumnWeights
local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]

theorem even_halfspace (T : U →ₗ[F] Cube 16) (S : Finset U) (cu : Fintype.card U=16)
    (cc : S.card=4) (nz : 0∉S) (weight : ∀x:U,x≠0 → (supp (T x)).card=if x∈S then 10 else 8)
    (L : U →ₗ[F] F) : 2∣(S.filter (fun x => L x≠0)).card := by
  classical
  have pt (x : U) : (16:ℤ)-2*(supp (T x)).card =
      (if x=0 then 16 else 0)-(if x∈S then 4 else 0) := by
    by_cases z : x=0
    · subst x;simp [nz,supp]
    · rw [weight x z]
      by_cases m : x∈S <;> simp [m,z]
  have balance : (∑ x∈S,sign (L x))=(S.card:ℤ)-2*(S.filter (fun x => L x≠0)).card := by
    have atx (x : U) : sign (L x)=1-(if L x≠0 then (2:ℤ) else 0) := by
      by_cases z : L x=0 <;> simp [sign,z]
    simp_rw [atx]
    simp [sum_sub_distrib,sum_ite,mul_comm]
  have h := inversion T L
  change (∑ x:U,sign (L x)*((16:ℤ)-2*(supp (T x)).card))=_ at h
  simp only [pt,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,map_zero,
    show sign (0:F)=1 from rfl,one_mul] at h
  have tot : (∑ x:U,if x∈S then sign (L x)*4 else 0)=
      (∑ x∈S,sign (L x))*4 := by simp [sum_mul]
  rw [tot,balance,cc,cu] at h
  push_cast at h
  omega

end Green51ColumnWeights
#print axioms Green51ColumnWeights.even_halfspace

open Finset
open scoped Classical
namespace Green51ColumnWeights
local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U]

theorem sum_zero_of_even_halfspaces (S : Finset U)
    (h : ∀ L : U →ₗ[F] F, 2 ∣ (S.filter (fun x => L x ≠ 0)).card) :
    ∑ x ∈ S, x = 0 := by
  classical
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro L
  rw [map_sum]
  have vals (x : U) : L x=(if L x ≠ 0 then (1:F) else 0) := by
    generalize L x=a
    have either : a=0 ∨ a=1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases either with z|z <;> simp [z]
  rw [Finset.sum_congr rfl (fun x _ => vals x)]
  simpa [sum_ite] using (ZMod.natCast_eq_zero_iff _ 2).mpr (h L)

end Green51ColumnWeights
#print axioms Green51ColumnWeights.sum_zero_of_even_halfspaces
