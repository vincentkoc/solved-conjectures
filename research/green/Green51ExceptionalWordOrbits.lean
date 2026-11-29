import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Green51BinaryColumnWeights

/-! # Linear equivalence of the possible exceptional word sets -/

namespace Green51ExceptionalSets
open Module Submodule
variable {U : Type*} [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
open scoped Classical
theorem independent_orbit {k : ℕ} {a b : Fin k → U}
    (ha : LinearIndependent (ZMod 2) a) (hb : LinearIndependent (ZMod 2) b) :
    ∃ g : U ≃ₗ[ZMod 2] U, ∀ i, g (a i)=b i := by
  let A := Basis.span ha
  let B := Basis.span hb
  let e := A.equiv B (Equiv.refl _)
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨g,fun i => ?_⟩
  have v := (hg (A i)).symm
  have ei : e (A i)=B i := by
    change A.equiv B (Equiv.refl _) (A i)=B i
    rw [Basis.equiv_apply]
    rfl
  rw [ei] at v
  simpa [A,B] using v

end Green51ExceptionalSets

open Finset
open scoped Classical
namespace Green51ExceptionalSets
local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U]

private theorem bit (a:F) : a=0 ∨ a=1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem pair_ne {u v : U} (ne : u≠v) : u+v≠0 :=
  fun eq => ne (add_right_cancel (eq.trans (ZModModule.add_self v).symm))

theorem triple {a b c : U} (az : a≠0) (bz : b≠0) (cz : c≠0)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (all : a+(b+c)≠0) :
    LinearIndependent F ![a,b,c] := by
  have nab := pair_ne ab
  have nac := pair_ne ac
  have nbc := pair_ne bc
  apply Fintype.linearIndependent_iff.mpr
  intro f h
  have eq : f 0 • a + (f 1 • b + f 2 • c) = 0 := by
    simpa [Fin.sum_univ_succ] using h
  rcases bit (f 0) with h0|h0 <;> rcases bit (f 1) with h1|h1 <;> rcases bit (f 2) with h2|h2
  all_goals simp_all [Fin.forall_fin_succ]


theorem four_frame {S : Finset U} (cs : S.card=4) (nz : 0∉S) (total : ∑x∈S,x=0) :
    ∃v : Fin 3 → U, LinearIndependent F v ∧
      S={v 0,v 1,v 2,v 0+(v 1+v 2)} := by
  classical
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp cs
  have n : a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 := by
    simpa [eq_comm,not_or] using nz
  have hadd : (a+(b+c))+d=0 := by
    simpa [ab,ac,ad,bc,bd,cd,add_assoc] using total
  have hd : a+(b+c)=d := add_right_cancel (hadd.trans (ZModModule.add_self d).symm)
  refine ⟨![a,b,c],triple n.1 n.2.1 n.2.2.1 ab ac bc (hd ▸ n.2.2.2),?_⟩
  simp [hd]

theorem two_frame {S : Finset U} (cs : S.card=2) (nz : 0∉S) :
    ∃v : Fin 2 → U, LinearIndependent F v ∧ S={v 0,v 1} := by
  classical
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp cs
  have n : a≠0 ∧ b≠0 := by simpa [eq_comm,not_or] using nz
  refine ⟨![a,b],linearIndependent_fin2.mpr ⟨n.2,?_⟩,rfl⟩
  intro c
  rcases bit c with hc|hc <;> simp [hc,n.1.symm,ab.symm]

variable [FiniteDimensional F U]

theorem two_orbit {S T : Finset U} (cs : S.card=2) (ct : T.card=2) (ns : 0∉S) (nt : 0∉T) :
    ∃g : U ≃ₗ[F] U,S.image g=T := by
  classical
  obtain ⟨v,hv,hs⟩ := two_frame cs ns
  obtain ⟨w,hw,ht⟩ := two_frame ct nt
  obtain ⟨g,h⟩ := independent_orbit hv hw
  exact ⟨g,by rw [hs,ht]; simp [h]⟩

theorem four_orbit {S T : Finset U} (cs : S.card=4) (ct : T.card=4) (ns : 0∉S) (nt : 0∉T)
    (zs : ∑x∈S,x=0) (zt : ∑x∈T,x=0) : ∃g : U ≃ₗ[F] U,S.image g=T := by
  classical
  obtain ⟨v,hv,hs⟩ := four_frame cs ns zs
  obtain ⟨w,hw,ht⟩ := four_frame ct nt zt
  obtain ⟨g,h⟩ := independent_orbit hv hw
  exact ⟨g,by rw [hs,ht]; simp [h]⟩
end Green51ExceptionalSets
#print axioms Green51ExceptionalSets.two_orbit
#print axioms Green51ExceptionalSets.four_orbit
