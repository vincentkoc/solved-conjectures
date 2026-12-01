import BinaryMatchingCubeTransfer

/-! Stable counts on the original binary cubes, including the explicit leading constant. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial Filter
open scoped Topology

theorem cube_card (s : ℕ) : Fintype.card (𝔽₂ s) = 2^s := by
  simp [𝔽₂,𝔽]

theorem cube_polynomial {h : ℕ} {a : 𝔽₂ h} (ha : a ≠ 0) (profile : 𝔽₂ h →₀ ℕ) :
    ∃ c : ℕ → ℕ, (∀ t, (cubeRealizations h t a profile).card =
      ∑ j ∈ range (profile.degree/4+1), (2^t).choose j*c j) ∧
      (∀ u : 𝔽₂ h →₀ ℕ, profile=4 • u → (∀ b ∈ u.support, b≠0 ∧ b≠a) →
        c u.degree = u.multinomial*(2^h/4)^u.degree) := by
  let g := translate (double_zero h) ha
  let w := fun f : Pairing (𝔽₂ h) => directionProfile f g
  refine ⟨fun j => coeff profile ((activePolynomial w g)^j),?_,?_⟩
  · intro t
    rw [transfer_cube]
    simpa only [cube_card] using original_binomial (I:=𝔽₂ t) (double_zero h) ha profile
  · intro u he hu
    subst profile
    simpa only [cube_card] using top_multiplicity (double_zero h) ha u hu

theorem original_count {h : ℕ} {a : 𝔽₂ h} (ha : a ≠ 0) (u : 𝔽₂ h →₀ ℕ)
    (valid : ∀ b ∈ u.support, b≠0 ∧ b≠a) :
    Tendsto (fun t : ℕ => ((cubeRealizations h t a (4 • u)).card:ℝ)/((2:ℝ)^t)^u.degree)
      atTop (𝓝 (((u.multinomial * (2^h/4)^u.degree : ℕ):ℝ)/u.degree.factorial)) := by
  obtain ⟨c,count,leading⟩ := cube_polynomial ha (4 • u)
  have val := leading u rfl valid
  have e := (binomial_limit u.degree c).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  rw [val] at e
  apply e.congr
  intro t
  rw [count]
  simp

theorem original_witnesses (s : ℕ) (v : Fin (2^(s-1)) → 𝔽₂ s) (f : Pairing (𝔽₂ s)) :
    (∃ e : Fin (2^(s-1)) × Fin 2 ≃ 𝔽₂ s, fromLabels e=f ∧ ∀ i, e (i,0)+e (i,1)=v i) ↔
    ∀ b, Fintype.card {x // x+f.mate x=b}=2*Fintype.card {i // v i=b} :=
  original_label_iff v f

#print axioms Arxiv.«2607.08630».ProfileCounts.cube_polynomial
#print axioms Arxiv.«2607.08630».ProfileCounts.original_count
#print axioms Arxiv.«2607.08630».ProfileCounts.original_witnesses

end Arxiv.«2607.08630».ProfileCounts
