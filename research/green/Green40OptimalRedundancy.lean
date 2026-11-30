import Green40BallVolumeGrowth

/-! # Optimal binary-code redundancy and its dependence on length -/

open Finset Filter Topology Green40 Green40RadiusTwoBall Green40BallVolumeGrowth
  Green33BinaryDirections
open scoped Classical Pointwise ENNReal

namespace Green40OptimalRedundancy

def Admits (r N d : ℕ) : Prop := ∃ V : Submodule (ZMod 2) (𝔽₂ N),
  IsCoveringSubspace N r V ∧ Nat.card (𝔽₂ N ⧸ V)=2^d

noncomputable def capacity (r N : ℕ) := Nat.findGreatest (Admits r N) N

private lemma zero_admitted (r N : ℕ) : Admits r N 0 := by
  refine ⟨⊤,?_,?_⟩
  · ext x
    simp only [Set.mem_univ,iff_true]
    exact ⟨x,Submodule.mem_top,0,show hammingNorm (0:𝔽₂ N)≤r by simp,add_zero x⟩
  · simp [Nat.card_eq_fintype_card]

theorem attained (r N : ℕ) : Admits r N (capacity r N) :=
  Nat.findGreatest_spec (m:=0) (Nat.zero_le _) (zero_admitted r N)

theorem maximal {r N d : ℕ} (h : Admits r N d) : d≤capacity r N := by
  obtain ⟨V,cov,card⟩ := h
  have bound := Nat.card_le_card_of_surjective _ V.mkQ_surjective
  rw [card,show Nat.card (𝔽₂ N)=2^N by rw [Nat.card_eq_fintype_card,cube_card]] at bound
  exact Nat.le_findGreatest (Nat.pow_le_pow_iff_right (by decide : 1<2) |>.mp bound) ⟨V,cov,card⟩

private lemma vanishes_quot {N : ℕ} (V : Submodule (ZMod 2) (𝔽₂ N)) (v : 𝔽₂ N) (hv : v∈V) :
    V.mkQ v=0 := (Submodule.Quotient.mk_eq_zero V).mpr hv

theorem quotient_covered {N r : ℕ} (V : Submodule (ZMod 2) (𝔽₂ N)) (cov : IsCoveringSubspace N r V)
    (z : 𝔽₂ N ⧸ V) : ∃ u∈hammingBall N r, V.mkQ u=z := by
  obtain ⟨x,rfl⟩ := V.mkQ_surjective z
  have h : x∈(V:Set (𝔽₂ N))+hammingBall N r := by rw [cov]; trivial
  obtain ⟨v,hv,u,hu,rfl⟩ := h
  exact ⟨u,hu,by change V.mkQ u=V.mkQ (v+u); rw [map_add,vanishes_quot V v hv,zero_add]⟩

theorem kernel_admits {N r d : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (M : 𝔽₂ N →ₗ[ZMod 2] W) (size : Nat.card W=2^d)
    (onto : ∀ z : W, ∃ b∈hammingBall N r,M b=z) : Admits r N d := by
  have surj : Function.Surjective M := fun z => by obtain ⟨b,_,eq⟩ := onto z; exact ⟨b,eq⟩
  refine ⟨M.ker,?_,(Nat.card_congr (LinearMap.quotKerEquivOfSurjective M surj).toEquiv).trans size⟩
  ext x
  simp only [Set.mem_univ,iff_true]
  obtain ⟨b,hb,eq⟩ := onto (M x)
  exact ⟨x-b,show M (x-b)=0 by rw [map_sub,eq,sub_self],b,hb,sub_add_cancel ..⟩

private lemma pad_weight {N : ℕ} (x : 𝔽₂ N) : hammingNorm (Fin.snoc (α:=fun _ => ZMod 2) x 0)=hammingNorm x := by
  have eq : support (Fin.snoc (α:=fun _ => ZMod 2) x 0)=(support x).map Fin.castSuccEmb := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [support,Fin.snoc_last,Fin.snoc_castSucc]
  change (support _).card=(support _).card
  rw [eq,card_map]

theorem capacity_mono (r : ℕ) : Monotone (capacity r) := by
  apply monotone_nat_of_le_succ
  intro N
  obtain ⟨V,cov,card⟩ := attained r N
  let forget : 𝔽₂ (N+1) →ₗ[ZMod 2] 𝔽₂ N :=
    { toFun := fun x i => x i.castSucc, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply maximal (kernel_admits (V.mkQ.comp forget) card ?_)
  intro z
  obtain ⟨b,hb,eq⟩ := quotient_covered V cov z
  exact ⟨Fin.snoc (α:=fun _ => ZMod 2) b 0,show hammingNorm _≤r by rw [pad_weight]; exact hb,by
    change V.mkQ (fun i => Fin.snoc (α:=fun _ => ZMod 2) b 0 i.castSucc)=z
    simpa only [Fin.snoc_castSucc] using eq⟩

private theorem rate_for_code {r N d : ℕ} (V : Submodule (ZMod 2) (𝔽₂ N))
    (ord : Nat.card (𝔽₂ N ⧸ V)=2^d) :
    (Nat.card V : ℝ≥0∞)*(Nat.card (hammingBall N r) : ℝ≥0∞)/(2:ℝ≥0∞)^N =
      (vol r N : ℝ≥0∞)/2^d := by
  have sz := Submodule.card_eq_card_quotient_mul_card V
  rw [ord,show Nat.card (𝔽₂ N)=2^N by rw [Nat.card_eq_fintype_card,cube_card]] at sz
  have h : (2:ℝ≥0∞)^N=Nat.card V*(2:ℝ≥0∞)^d := by exact_mod_cast sz
  have hv : (Nat.card V : ℝ≥0∞)≠0 := by exact_mod_cast (Nat.card_pos (α:=V)).ne'
  rw [h,ENNReal.mul_div_mul_left _ _ hv (by simp)]
  rfl

theorem density_at_capacity (r N : ℕ) :
    minDensity N r=(vol r N : ℝ≥0∞)/2^(capacity r N) := by
  apply le_antisymm
  · obtain ⟨V,cov,ord⟩ := attained r N
    apply iInf_le_of_le V
    exact iInf_le_of_le cov (rate_for_code V ord).le
  · apply le_iInf
    intro V
    apply le_iInf
    intro cov
    let d := Module.finrank (ZMod 2) (𝔽₂ N ⧸ V)
    have ord : Nat.card (𝔽₂ N ⧸ V)=2^d := by
      rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
    have h := maximal (show Admits r N d from ⟨V,cov,ord⟩)
    rw [rate_for_code V ord]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ≥0∞)) h) _

/-- Once each syndrome appears as a coordinate column, its unit vector covers
it at radius one. Padding then works for every greater length. -/
theorem full_columns {r : ℕ} (hr : 0<r) (d : ℕ) : d≤capacity r (2^d) := by
  let N:=Fintype.card (Cube d)
  let e : Fin N ≃ Cube d := (Fintype.equivFin _).symm
  let M : 𝔽₂ N →ₗ[ZMod 2] Cube d := (Pi.basisFun (ZMod 2) (Fin N)).constr (ZMod 2) (fun i => e i)
  have h : Admits r N d := by
    apply kernel_admits M (by rw [Nat.card_eq_fintype_card,cube_card])
    intro z
    let i := e.symm z
    refine ⟨(Pi.basisFun (ZMod 2) (Fin N)) i,?_,?_⟩
    · have letter : (Pi.basisFun (ZMod 2) (Fin N)) i=bits {i} := by
        rw [Pi.basisFun_apply]; ext j; by_cases eq : j=i <;> simp [bits,eq]
      change (support _).card ≤ r
      rw [letter,support_bits,card_singleton]
      exact hr
    · exact ((Pi.basisFun (ZMod 2) (Fin N)).constr_basis (ZMod 2) (fun i => e i) i).trans (e.apply_symm_apply z)
  simpa only [N,cube_card] using maximal h

theorem capacity_unbounded {r : ℕ} (hr : 0<r) : Tendsto (capacity r) atTop atTop :=
  tendsto_atTop_atTop.mpr fun d => ⟨2^d,fun _ hk => (full_columns hr d).trans (capacity_mono r hk)⟩

#print axioms full_columns
#print axioms capacity_unbounded
#print axioms attained
#print axioms maximal
#print axioms capacity_mono
#print axioms density_at_capacity
end Green40OptimalRedundancy
