import Green51RandomShearOmissionMoments
import Green51SurvivingOrbitTails

/-! # upper and lower bounds for the fraction of shears giving full coverage -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical BigOperators

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem orbit_card {j : ℕ} (hj : 0<j) :
    (orbit K j).card*j.gcd (Fintype.card K-1)=Fintype.card K-1 := by
  classical
  have count := section_count (K := K) hj (⊤ : Submodule F K)
  rw [rows_units] at count
  simpa [sectionSet,Fintype.card_units] using count.symm

theorem clean_zero (u : I → K) (V : Submodule F (I → F)) (D : Finset K) :
    univ.filter (fun b : I → K => survivors D (hit u V) b=0)=clean u V D := by
  classical
  ext b
  simp only [clean,mem_filter,mem_univ,true_and,survivors,card_eq_zero,filter_eq_empty_iff,hit]

theorem clean_bounds (u : I → K) (nu : ∀ i,u i≠0) (V : Submodule F (I → F))
    (D : Finset K) (inh : D.Nonempty) (nz : ∀ x∈D,x≠0) :
    let a : ℚ := ((2:ℚ)^Module.finrank F ((I → F) ⧸ V))⁻¹
    let μ : ℚ := D.card*a
    let p := ((clean u V D).card:ℚ)/Fintype.card (I → K)
    1-μ ≤ p ∧ p*(μ+1-a) ≤ 1-a := by
  classical
  let a : ℚ := ((2:ℚ)^Module.finrank F ((I → F) ⧸ V))⁻¹
  let μ : ℚ := D.card*a
  let Y := survivors D (hit u V)
  obtain ⟨first,second⟩ := orbit_moments u nu V D nz
  have pos : 0<μ := mul_pos (by exact_mod_cast card_pos.mpr inh) (by dsimp [a];positivity)
  have square : (∑ b,(Y b:ℚ)^2)/Fintype.card (I → K)=μ*(μ+1-a) := by
    rw [show (∑ b,(Y b:ℚ)^2)/Fintype.card (I → K)=D.card*a+D.card*(D.card-1)*a^2 from second]
    dsimp [μ];ring
  have tails := zero_sandwich Y pos first square
  simpa only [Y,clean_zero] using tails

variable [DecidableEq K]

noncomputable def success (u z : I → K) (e : ℕ) : ℚ :=
  ((univ.filter (fun b : I → K => Covers u b z e)).card:ℚ)/Fintype.card (I → K)

noncomputable def effectiveRank (u : I → K) : ℕ := Module.finrank F ((I → F) ⧸ (rightMap u 0 0).range)

theorem probability_bounds {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m)
    (u z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) :
    let H := orbit K (2^(e+m)-3)
    let a : ℚ := ((2:ℚ)^effectiveRank u)⁻¹
    let μ : ℚ := H.card*a
    1-μ ≤ success u z e ∧ success u z e*(μ+1-a) ≤ 1-a := by
  classical
  let j := 2^(e+m)-3
  let H := orbit K j
  let V := (rightMap u 0 0).range
  have non : H.Nonempty := ⟨1,(orbit_membership 1 j).mpr ⟨1,one_ne_zero,one_pow j⟩⟩
  have nz (x : K) (hx : x∈H) : x≠0 := by
    obtain ⟨h,nh,rfl⟩ := (orbit_membership x j).mp hx
    exact pow_ne_zero _ nh
  have eq : univ.filter (fun b : I → K => Covers u b z e)=clean u V H := by
    ext b
    simp only [mem_filter,mem_univ,true_and]
    exact original_covers dim hm odd u b z nu e
  unfold success
  rw [eq]
  exact clean_bounds u nu V H non nz

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.orbit_card
#print axioms Green51RandomFrobeniusShears.clean_zero
#print axioms Green51RandomFrobeniusShears.clean_bounds
#print axioms Green51RandomFrobeniusShears.probability_bounds
