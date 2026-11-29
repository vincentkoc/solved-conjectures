import Green51SimultaneousColourClasses
import Green51SparseDeletionCost

/-! # A quantitative partition into bases for the same target -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers Green51SparseReliability
open scoped Classical Pointwise
namespace Green51ColouredSubbases

theorem partition_multiplicities {n L : ℕ} (A D : Finset (Cube n)) (j : ℕ)
    (hl : 0<L) (room : L ≤ 2^n)
    (rich : ∀ z∈D,4*L^2*(j+2*n+1) ≤ (representatives A z).card) :
    ∃ f : A → Fin L,∀ i z,z∈D → j ≤ (representatives (cell A f i) z).card := by
  classical
  have pos : 0<(L:ℝ) := by exact_mod_cast hl
  have one : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have prob : (L:ℝ)⁻¹∈Set.Icc 0 1 := ⟨(inv_pos.mpr pos).le,inv_le_one_of_one_le₀ one⟩
  have cost (z) (hz : z∈D) : below A (L:ℝ)⁻¹ z j ≤ ((2:ℝ)^(2*n+1))⁻¹ := by
    have size : 4*(L:ℝ)^2*((j:ℝ)+2*n+1) ≤ (representatives A z).card := by exact_mod_cast rich z hz
    have mark : (j:ℝ)-((L:ℝ)⁻¹)^2*(representatives A z).card/4 ≤ -((2*n+1:ℕ):ℝ) := by
      rw [inv_pow,←div_eq_inv_mul]
      push_cast
      field_simp
      nlinarith only [size]
    have grow : (2:ℝ)^(2*n+1) ≤ exp (((2*n+1:ℕ):ℝ)) := by
      rw [←mul_one (((2*n+1:ℕ):ℝ)),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)]) _
    refine (rare_after_sampling A _ prob z j).trans ((Real.exp_le_exp.mpr mark).trans ?_)
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) grow
  have sumcost:=sum_le_sum cost
  simp only [sum_const,nsmul_eq_mul] at sumcost
  have Dsize : (D.card:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show D.card ≤ 2^n by simpa [Cube] using card_le_univ D)
  have Lsize : (L:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast room
  apply find_colouring A D j hl
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc (L:ℝ)*(∑ z∈D,below A (L:ℝ)⁻¹ z j) ≤ (L:ℝ)*((D.card:ℝ)*((2:ℝ)^(2*n+1))⁻¹) :=
           mul_le_mul_of_nonneg_left sumcost pos.le
       _ ≤ (2:ℝ)^n*((2:ℝ)^n*((2:ℝ)^(2*n+1))⁻¹) := by gcongr
       _ = 1/2 := by rw [show 2*n+1=n*2+1 by omega,pow_succ,pow_mul];field_simp <;> ring
       _ < 1 := by norm_num

theorem erasure_partition {n L : ℕ} (A D : Finset (Cube n)) (t : ℕ)
    (hl : 0<L) (room : L ≤ 2^n)
    (rich : ∀ z∈D,8*L^2*(t+n+1) ≤ (representatives A z).card) :
    ∃ C : Fin L → Finset (Cube n),univ.biUnion C=A ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ∀ i,survives (C i) D t := by
  obtain ⟨f,hf⟩ := partition_multiplicities A D (2*t+1) hl room (fun z hz => by
    have eq : 4*L^2*(2*t+1+2*n+1)=8*L^2*(t+n+1) := by ring
    rw [eq];exact rich z hz)
  refine ⟨cell A f,cells_cover A f,cells_disjoint A f,fun i B sub budget z hz => ?_⟩
  have safe := hf i z hz
  have loss := deletion_loss (cell A f i) B z
  exact (Green51AffineMultiplicity.one_pair B z).mp (by omega)

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.partition_multiplicities
#print axioms Green51ColouredSubbases.erasure_partition
