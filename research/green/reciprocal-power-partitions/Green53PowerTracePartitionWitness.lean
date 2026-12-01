import Green53InversePowerHyperplanes
import Green51ReciprocalPowerGrowthRanges

/-! # A common Green 53 witness and a polynomial decoding obstruction -/

open scoped Pointwise

open Filter Finset Green51FibreBalance Green53TraceColours Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators Pointwise Topology

namespace Green53InversePowerPartitions

theorem shared_witness {j : ℕ} (pos : 0 < j) : ∀ᶠ n : ℕ in atTop, ∀ c : E n,c≠0 →
    (⋃ i,part j n c i)=Set.univ ∧ Pairwise (Function.onFun Disjoint (part j n c)) ∧
    ∃ S : AffineSubspace F (Cube (n+4)), (S:Set (Cube (n+4))).Nonempty ∧
      Module.finrank F S.direction+1=n+4 ∧
      ∀ a b : Fin 2,(S:Set (Cube (n+4))) ⊆ part j n c a+part j n c b := by
  filter_upwards [eventually_ge_atTop (max (16*Green51ReciprocalPowers.cost j 0) (8*Green51ReciprocalPowers.cost j 1))] with n hn
  intro c nc
  obtain ⟨union,disjoint⟩ := partition j n c
  have pow : n+4 < 2^(n+4) := Nat.lt_two_pow_self
  exact ⟨union,disjoint,common_hyperplane pos n nc (by omega) (by omega)⟩

theorem many_observations {j : ℕ} (pos : 0 < j) (d : ℕ) (r : ℕ → ℕ)
    (gap : Tendsto (fun n => n+4-r n*2^d) atTop atTop)
    (c : ∀ n,E n) (nc : ∀ n,c n≠0) (P : ∀ n,Cube (n+4) → Fin (r n) → F)
    (degree : ∀ n (l : Module.Dual F (Fin (r n) → F)), Degree d (fun x => l (P n x)))
    (g : ∀ n,(Fin (r n) → F) → F) :
    Tendsto (fun n => (errors (colour j n (c n)) (fun x => g n (P n x)):ℝ)/(2:ℝ)^(n+4)) atTop (𝓝 (1/2:ℝ)) := by
  classical
  let _ : ∀ n,Fintype (E n) := fun _ => Fintype.ofFinite _
  have dim (n : ℕ) : Module.finrank F (E n)=n+4 := GaloisField.finrank 2 (by omega : n+4≠0)
  have theoremK := Green51ReciprocalPowers.gap_distance pos d E (fun n => n+4) r dim gap c nc
    (fun n y => P n (coordinates n y)) (fun n l => degree_pullback (coordinates n).toLinearMap.toAddMonoidHom (degree n l)) g
  convert theoremK using 1
  funext n
  have er := errors_equiv (coordinates n).toEquiv (colour j n (c n)) (fun x => g n (P n x))
  simp only [Function.comp_def,colour,Green51ReciprocalPowers.bit,LinearEquiv.coe_toEquiv,LinearEquiv.symm_apply_apply] at er
  rw [er.symm,coord_card]
  push_cast
  rfl

end Green53InversePowerPartitions

#print axioms Green53InversePowerPartitions.shared_witness
#print axioms Green53InversePowerPartitions.many_observations
