import Green51HyperplaneSecondaryBounds

/-! # A cylinder lift bounds consecutive changes of the effective denominator -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51UnevenAddresses Green53ParityThreshold Module
open scoped Classical
namespace Green51CircuitQuantization

noncomputable def cylinder {n : ℕ} (A : Finset (Cube n)) : Finset (Cube (n+1)) :=
  (A ×ˢ (univ:Finset (Cube 1))).map (chart n 1 rfl).symm.toEquiv.toEmbedding

theorem cylinder_card {n : ℕ} (A : Finset (Cube n)) : (cylinder A).card=2*A.card := by
  simp [cylinder,Green50Downsets.Cube,Green53ParityThreshold.F,mul_comm]

theorem cylinder_pairs {n : ℕ} (A : Finset (Cube n)) (z : Cube n) :
    (representatives (cylinder A) ((chart n 1 rfl).symm (z,0))).card=2*(representatives A z).card := by
  let e := chart n 1 (n:=n+1) rfl
  have eq : representatives (cylinder A) (e.symm (z,0)) =
      ((representatives A z) ×ˢ (univ:Finset (Cube 1))).map e.symm.toEquiv.toEmbedding := by
    ext x
    obtain ⟨v,rfl⟩ := e.symm.surjective x
    change e.symm v ∈ representatives ((A ×ˢ (univ:Finset (Cube 1))).map e.symm.toEquiv.toEmbedding) (e.symm (z,0)) ↔ _
    simp [representatives,←map_add]
  change (representatives (cylinder A) (e.symm (z,0))).card=_
  rw [eq,card_map,card_product]
  simp [Green50Downsets.Cube,Green53ParityThreshold.F,mul_comm]

theorem doubling (n : ℕ) : value (n+1) 1 ≤ 2*value n 1 := by
  by_contra! big
  have improve : permits n 1 (value n 1+1) := by
    intro A half
    have dense : 2^(n+1)≤2*(cylinder A).card := by
      rw [pow_succ,cylinder_card];omega
    obtain ⟨H,dim,all⟩ := at_value (n+1) 1 (cylinder A) dense
    let e := chart n 1 (n:=n+1) rfl
    let l := e.symm.toLinearMap.comp (LinearMap.inl F (Cube n) (Cube 1))
    let f := H.mkQ.comp l
    refine ⟨f.ker,?_,?_⟩
    · have eq := f.finrank_range_add_finrank_ker
      have cap := Submodule.finrank_le f.range
      have q := H.finrank_quotient_add_finrank
      rw [finrank_fin_fun] at eq q
      omega
    · intro z hz
      have mem : e.symm (z,0)∈H := by
        have eq := LinearMap.mem_ker.mp hz
        simpa [f,l] using eq
      have key := all _ mem
      rw [show e.symm (z,0)=(chart n 1 rfl).symm (z,0) from rfl,cylinder_pairs] at key
      omega
  have impossible := greatest improve
  omega

theorem one_step {n : ℕ} (hn : 32≤n) : reduction (n+1)≤reduction n+1 := by
  have hn' : 32≤n+1 := hn.trans (Nat.le_succ _)
  have a : (0:ℝ)<value n 1 := by exact_mod_cast value_positive hn
  have b : (0:ℝ)<value (n+1) 1 := by exact_mod_cast value_positive hn'
  have r : (value (n+1) 1:ℝ)≤2*value n 1 := by exact_mod_cast doubling n
  have divide : (2:ℝ)^n/(2*value n 1)≤2^(n+1)/(2*value (n+1) 1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [pow_succ]
    have cost := mul_le_mul_of_nonneg_left r (show 0≤2*(2:ℝ)^n by positivity)
    linarith only [cost]
  simp only [reduction,Nat.cast_add,Nat.cast_one]
  linarith only [divide]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.cylinder
#print axioms Green51CircuitQuantization.cylinder_card
#print axioms Green51CircuitQuantization.cylinder_pairs
#print axioms Green51CircuitQuantization.doubling
#print axioms Green51CircuitQuantization.one_step
