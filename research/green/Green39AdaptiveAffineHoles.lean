import Green39CyclicAffineCatalogue
import Green39CatalogueRepairs

/-! # Affine translate centres and unrestricted repairs for a uniform cyclic sample -/

open Filter Topology Real Finset Green39CatalogueTails Green39UniformCatalogue
open Green39IndependentSliceProbability Green39SampledCentreMaps Green39SliceExtensions
open Green39CyclicAffineCatalogue Green39CatalogueRepairs
open scoped Classical Pointwise

namespace Green39AdaptiveAffineHoles

noncomputable def repairCharge {G : Type*} [Fintype G] [AddCommGroup G] {c : ℕ}
    (F : Fin c → G ≃ G) (A D : Finset G) : ℝ :=
  (((A+(images F A∪D))ᶜ.card):ℝ) + A.card*D.card

noncomputable def bad (p c : ℕ) [NeZero p] (ε : ℝ) (A : Finset (ZMod p)) : Prop :=
  ∃ s : Shape p c, ∃ D : Finset (ZMod p),
    repairCharge (transforms s) A D ≤ (exp (-(c:ℝ))-ε)*p

theorem finite_comparison (p c k : ℕ) [NeZero p] (ε : ℝ) :
    chance (bad p c ε) k ≤ chance (fun A => ∃ s ∈ (univ : Finset (Shape p c)),
      holes (transforms s) A ≤ (exp (-(c:ℝ))-ε)*p) k := by
  classical
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A hA
  simp only [good,mem_filter] at hA ⊢
  obtain ⟨hk,s,D,loss⟩ := hA
  refine ⟨hk,s,mem_univ _,?_⟩
  refine le_trans ?_ loss
  unfold holes repairCharge
  exact_mod_cast finite_repair A (images (transforms s) A) D

theorem uniform_moduli {c : ℕ} (cp : 0<c) {ε η : ℝ} (he : 0<ε) (hp : 0<η) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p], p.sqrt=k → chance (bad p c ε) k < η := by
  let b : ℝ := ε^2/(32*c^2)
  have bp : 0<b := by dsimp [b];positivity
  have bound := (polynomial_decay (4*c) bp).eventually_lt_const hp
  filter_upwards [deviation_rate cp he,bound] with k dev small
  intro p _ eq
  have room : k^2 ≤ Fintype.card (ZMod p) := by simpa [←eq] using Nat.sqrt_le' p
  have tail := dev (ZMod p) room (Shape p c) univ transforms
  simp only [ZMod.card,card_univ] at tail
  have models : Fintype.card (Shape p c) ≤ (k+1)^(4*c) := calc
    _ ≤ p^(2*c) := number_shapes p c
    _ ≤ ((k+1)^2)^(2*c) := by
      apply Nat.pow_le_pow_left;simpa [←eq] using (Nat.lt_succ_sqrt' p).le
    _ = _ := by rw [←pow_mul];congr 1;omega
  apply (finite_comparison p c k ε).trans_lt
  apply tail.trans_lt
  apply lt_of_le_of_lt _ small
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact_mod_cast models

theorem sqrt_top : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (m^2)] with p hp using Nat.le_sqrt'.mpr hp

#print axioms finite_comparison
#print axioms uniform_moduli
#print axioms sqrt_top

end Green39AdaptiveAffineHoles
