import Green51AnchoredObservationMass

/-! # A uniform lower bound for zeros of a binary polynomial observation twisted by inversion -/

open scoped Pointwise

open Filter Green51FibreBalance Green53PolynomialColours
open scoped Classical Topology

namespace Green51TwistedGraphs

theorem positive_fibres (r d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)]
    [∀ n,CharP (K n) 2] [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (P : ∀ n,K n → Fin r → F) (A : ∀ n,K n →ₗ[F] (Fin r → F))
    (anchor : ∀ n,P n 0=0)
    (degrees : ∀ n (l : Module.Dual F (Fin r → F)),Degree (d+1) (fun x => l (P n x)))
    (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n in atTop,(1:ℝ)/2^((d+1)*r)-ε < mass (fun x => P n x+A n x⁻¹) 0 := by
  classical
  let _ : Finite (Module.Dual F (Fin r → F)) := Finite.of_injective
    (fun l : Module.Dual F (Fin r → F) => (l : (Fin r → F) → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F (Fin r → F)) := Fintype.ofFinite _
  have near := linear_joint (d+1) K grow P A degrees 0
  rw [Metric.tendsto_nhds] at near
  filter_upwards [near ε pos] with n hn
  rw [Real.dist_eq,sub_zero,abs_lt] at hn
  have lower := independent_origin (P n) (A n).toAddMonoidHom (anchor n)
    (fun i => degrees n (LinearMap.proj i))
  change (1:ℝ)/2^((d+1)*r) ≤ mass (fun xy : K n×K n => P n xy.1+A n xy.2) 0 at lower
  linarith [hn.1]

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.positive_fibres
