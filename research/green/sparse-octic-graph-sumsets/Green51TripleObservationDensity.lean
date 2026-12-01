import Green51JointTranslationLimit
import Green51AnchoredObservationMass

/-! # Uniform lower density for an anchored observation with two independent inputs -/

open scoped Pointwise

open Filter Finset Green51FibreBalance Green53PolynomialColours Green53TraceColours
open scoped Classical Topology

namespace Green51TwistedGraphs

variable {U : Type*} [AddCommGroup U] [Fintype U]

theorem anchored_mass {r d : ℕ} (P : U → Fin r → F)
    (anchor : P 0=0) (degrees : ∀ i,Degree d (fun x => P x i)) :
    (1:ℝ)/2^(d*r) ≤ mass P 0 := by
  classical
  have det := common_zeros d (fun i x => P x i) degrees (fun i => congrFun anchor i)
  have same (x : U) : (∀ i,P x i=0) ↔ P x=0 := (funext_iff ..).symm
  simp only [Fintype.card_fin,same] at det
  rw [mass,div_le_div_iff₀ (by positivity) (by exact_mod_cast Fintype.card_pos (α := U)),one_mul]
  exact_mod_cast det

theorem triple_model {r d : ℕ} (P : U → Fin r → F) (A B : U →+ (Fin r → F))
    (anchor : P 0=0) (degrees : ∀ i,Degree (d+1) (fun x => P x i)) :
    (1:ℝ)/2^((d+1)*r) ≤ mass (fun z : (U×U)×U => P z.1.1+A z.1.2+B z.2) 0 := by
  apply anchored_mass
  · simp [anchor]
  · intro i
    let e : ((U×U)×U) →+ U := (AddMonoidHom.fst U U).comp (AddMonoidHom.fst (U×U) U)
    let l : ((U×U)×U) →+ F :=
      { toFun := fun z => A z.1.2 i+B z.2 i
        map_zero' := by simp
        map_add' := by intro z w;simp;abel }
    exact (show Degree (d+1) (fun z : (U×U)×U => P z.1.1 i+A z.1.2 i+B z.2 i) by
      simp only [add_assoc]
      exact add_additive (degree_pullback e (degrees i)) l)

theorem translated_fibres (r d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (P : ∀ n,K n → Fin r → F) (A B : ∀ n,K n →ₗ[F] (Fin r → F))
    (anchor : ∀ n,P n 0=0) (degrees : ∀ n (l : Module.Dual F (Fin r → F)),Degree (d+1) (fun x => l (P n x)))
    (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n in atTop,(1:ℝ)/2^((d+1)*r)-ε < mass (fun xy : K n×K n => P n xy.1+A n xy.1⁻¹+B n xy.2) 0 := by
  classical
  let _ : Finite (Module.Dual F (Fin r → F)) := Finite.of_injective
    (fun l : Module.Dual F (Fin r → F) => (l : (Fin r → F) → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F (Fin r → F)) := Fintype.ofFinite _
  have det := with_translation (d+1) K grow P (fun n => B n) A degrees 0
  rw [Metric.tendsto_nhds] at det
  filter_upwards [det ε pos] with n small
  rw [Real.dist_eq,sub_zero,abs_lt] at small
  have lb := triple_model (P n) (A n).toAddMonoidHom (B n).toAddMonoidHom (anchor n)
    (fun i => degrees n (LinearMap.proj i))
  change (1:ℝ)/2^((d+1)*r) ≤ mass (fun p : (K n×K n)×K n => P n p.1.1+A n p.1.2+B n p.2) 0 at lb
  linarith [small.1]

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.anchored_mass
#print axioms Green51TwistedGraphs.triple_model
#print axioms Green51TwistedGraphs.translated_fibres
