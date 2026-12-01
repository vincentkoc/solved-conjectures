import Green51SurvivingOrbitTails

/-! # a zero-count probability from an upper second moment -/

open scoped Pointwise

open Finset Green51RandomFrobeniusShears
open scoped Classical

namespace Green51RandomCubicWindow

theorem zero_mass {A : Type*} [Fintype A] [Nonempty A] (w : A → ℕ) {μ : ℚ} (pos : 0<μ)
    (mean : (∑ x,(w x:ℚ))/Fintype.card A=μ)
    (moment : (∑ x,(w x:ℚ)^2)/Fintype.card A≤μ*(μ+1)) :
    let p := ((univ.filter (fun x => w x=0)).card:ℚ)/Fintype.card A
    1-μ≤p ∧ p*(1+μ)≤1 := by
  let M := (∑ x,(w x:ℚ)^2)/Fintype.card A
  let a := μ+1-M/μ
  have ha : 0≤a := by
    have h : M/μ≤μ+1 := (div_le_iff₀ pos).mpr (by simpa [M,mul_comm] using moment)
    dsimp [a]; linarith
  have meq : M=μ*(μ+1-a) := by
    dsimp [a]
    field_simp [pos.ne']
    <;> ring
  obtain ⟨lo,hi⟩ := zero_sandwich w pos mean meq
  refine ⟨lo,?_⟩
  let p := ((univ.filter (fun x => w x=0)).card:ℚ)/Fintype.card A
  change p*(μ+1-a)≤1-a at hi
  change p*(1+μ)≤1
  have ple : p≤1 := by
    apply (div_le_one (by exact_mod_cast (Fintype.card_pos (α:=A)))).mpr
    exact_mod_cast card_le_univ _
  nlinarith only [hi,mul_le_mul_of_nonneg_right ple ha]

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.zero_mass
