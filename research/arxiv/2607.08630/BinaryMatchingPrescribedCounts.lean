import BinaryMatchingPrescribedLists

/-! Enumeration for the labelled difference lists in Balister--Győri--Schelp's formulation. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial Filter
open scoped Topology

open Classical in
noncomputable def matchingCount {s : ℕ} (v : Fin (2^(s-1)) → 𝔽₂ s) : ℕ :=
  (univ.filter (Witness v)).card

theorem ordered_list_limit {h : ℕ} {a : 𝔽₂ h} (ha : a ≠ 0) (u : 𝔽₂ h →₀ ℕ)
    (valid : ∀ b ∈ u.support, b≠0 ∧ b≠a)
    (v : (t : ℕ) → Fin (2^(h+t-1)) → 𝔽₂ (h+t))
    (fixed : ∀ᶠ t in atTop, (∀ i, (splitCube h t (v t i)).2=0) ∧
      reducedHistogram a (fun i => (splitCube h t (v t i)).1) = 2 • u) :
    Tendsto (fun t => (matchingCount (v t):ℝ)/((2:ℝ)^t)^u.degree) atTop
      (𝓝 (((u.multinomial*(2^h/4)^u.degree : ℕ):ℝ)/u.degree.factorial)) := by
  classical
  apply (original_count ha u valid).congr'
  filter_upwards [fixed,eventually_ge_atTop 2] with t ht ht2
  have eq : (univ.filter (Witness (v t))) = cubeRealizations h t a (4 • u) := by
    ext f
    simp only [mem_filter,mem_univ,true_and]
    rw [list_matching_iff (by omega) a _ ht.1,ht.2,smul_smul]
    norm_num
  rw [matchingCount,eq]

theorem odd_edge_obstruction {h : ℕ} {a : 𝔽₂ h} (ha : a ≠ 0) (profile : 𝔽₂ h →₀ ℕ)
    {m : ℕ} (hu : profile.degree=4*m) {b : 𝔽₂ h} (odd : ¬ 4 ∣ profile b) :
    ∃ c : ℕ → ℕ, ∀ t, (cubeRealizations h t a profile).card =
      ∑ j ∈ range m, (2^t).choose j*c j := by
  classical
  let g := translate (double_zero h) ha
  let w := fun f : Pairing (𝔽₂ h) => directionProfile f g
  let c j := coeff profile ((activePolynomial w g)^j)
  have high (f : Pairing (𝔽₂ h)) (hf : f ≠ g) : 4 ≤ (w f).degree :=
    (degree_profile f g).symm ▸ four_le_moved hf
  have zero : c m=0 := by
    change coeff profile ((activePolynomial w g)^m)=0
    rw [top_profile w g (base_weight g) high _ _ hu]
    change coeff profile ((localPolynomial (fun f : Minimum (translate (double_zero h) ha) =>
      directionProfile f.val (translate (double_zero h) ha)))^m)=0
    rw [minimum_polynomial (double_zero h) ha,←map_pow]
    exact coeff_expand_of_not_dvd _ odd
  refine ⟨c,fun t => ?_⟩
  have eq := original_binomial (I:=𝔽₂ t) (double_zero h) ha profile
  rw [transfer_cube]
  apply eq.trans
  change (∑ j ∈ range (profile.degree/4+1),(Fintype.card (𝔽₂ t)).choose j*c j) = _
  simp [hu,sum_range_succ,zero]

#print axioms Arxiv.«2607.08630».ProfileCounts.ordered_list_limit
#print axioms Arxiv.«2607.08630».ProfileCounts.odd_edge_obstruction

end Arxiv.«2607.08630».ProfileCounts
