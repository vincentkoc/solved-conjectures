import Mathlib

/-! Integer certificates for the regular congruence classes in the radius-two
Lee sphere argument of Leung and Zhou (arXiv:1808.08520). -/
namespace Green33FiniteMoore

/-- Canonical fifth-power residue at an ordinary or exceptional site. -/
def residue (m j b : ℤ) : ℤ :=
  (2 * (2*m+1)^3 - 4*m*j + 2*m*(2*m+1)*b) % 5

def weight (u : ℤ) : ℤ := u * (5-u)

/-- Applying the fifth-power residue to a nonnegative count costs at most four
units of quadratic weight for each exceptional fifth-power label. -/
theorem residue_cost (g h u : ℤ) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hu : (g+h)%5=u) : u ≤ g+h ∧ weight g ≤ weight u + 4*h := by
  have ul : 0 ≤ u := hu ▸ Int.emod_nonneg _ (by decide)
  have uh : u < 5 := hu ▸ Int.emod_lt_of_pos _ (by decide)
  constructor
  · omega
  by_cases ge : 5 ≤ g
  · have h1 : 0 ≤ weight u := mul_nonneg ul (by omega)
    have h2 : weight g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg (by omega)
    omega
  by_cases he : 2 ≤ h
  · have h1 : 0 ≤ weight u := mul_nonneg ul (by omega)
    have h2 : weight g ≤ 6 := by interval_cases g <;> decide
    omega
  interval_cases g <;> interval_cases h <;> norm_num at hu <;> subst u <;> decide

private theorem residue_period (l c j b : ℤ) :
    residue (15*l+c) j b = residue c j b := by
  unfold residue
  change _ ≡ _ [ZMOD 5]
  have hm : 15*l+c ≡ c [ZMOD 5] := by
    change (15*l+c)%5 = c%5
    omega
  exact (((Int.ModEq.refl 2).mul ((((Int.ModEq.refl 2).mul hm).add
    (Int.ModEq.refl 1)).pow 3)).sub (((Int.ModEq.refl 4).mul hm).mul
    (Int.ModEq.refl j))).add ((((Int.ModEq.refl 2).mul hm).mul
    (((Int.ModEq.refl 2).mul hm).add (Int.ModEq.refl 1))).mul (Int.ModEq.refl b))

/-- Sum of a statistic from its five site classes. `n` counts the upper
generic class, and `r` and `t` are the lower generic and tripled-site counts. -/
def layers (m n r t : ℤ) (stat : ℤ → ℤ → ℤ) : ℤ :=
  let outside := 2*m^2-2*m
  (outside-n)*stat r 0 + n*stat (r+3) 0 +
    2*m*(stat 2 1 + stat t 0) + stat 1 1

/-- The exact third-power layers contradict either the mass or the energy
bound in each regular residue class beyond dimensions one and two. -/
theorem regular_certificate (m n : ℤ) (hm : 3 ≤ m)
    (h3 : m%3 ≠ 0) (h5 : m%5 ≠ 0)
    (mass : layers m n (if m%3=1 then 0 else 1) (if m%3=1 then 2 else 3)
        (fun j _ => j) = (2*m+1)^2)
    (first : layers m n (if m%3=1 then 0 else 1) (if m%3=1 then 2 else 3)
        (residue m) ≤ (2*m+1)^2 + (2*m+1))
    (second : 2*(2*m+1)^2 + 3*(2*m+1)-1 ≤
        layers m n (if m%3=1 then 0 else 1) (if m%3=1 then 2 else 3)
          (fun j b => weight (residue m j b)) + 4*(2*m+1)) : False := by
  obtain ⟨l,c,mc,alts⟩ : ∃ l c : ℤ, m=15*l+c ∧
      (c=1 ∨ c=2 ∨ c=4 ∨ c=7 ∨ c=8 ∨ c=11 ∨ c=13 ∨ c=14) :=
    ⟨m/15,m%15,by omega,by omega⟩
  subst m
  rcases alts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hc : (15*l+1)%3 = 1 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass first
    have hl : 1 ≤ l := by omega
    nlinarith [sq_nonneg (l-1)]
  · have hc : (15*l+2)%3 = 2 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass first
    have hl : 1 ≤ l := by omega
    nlinarith [sq_nonneg (l-1)]
  · have hc : (15*l+4)%3 = 1 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass second
    have hl : 0 ≤ l := by omega
    nlinarith [sq_nonneg l]
  · have hc : (15*l+7)%3 = 1 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass second
    have hl : 0 ≤ l := by omega
    nlinarith [sq_nonneg l]
  · have hc : (15*l+8)%3 = 2 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass first
    have hl : 0 ≤ l := by omega
    nlinarith [sq_nonneg l]
  · have hc : (15*l+11)%3 = 2 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass second
    have hl : 0 ≤ l := by omega
    nlinarith [sq_nonneg l]
  · have hc : (15*l+13)%3 = 1 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass second
    have hl : 0 ≤ l := by omega
    nlinarith [sq_nonneg l]
  · have hc : (15*l+14)%3 = 2 := by omega
    simp only [hc, layers, residue_period] at mass first second
    norm_num [residue, weight] at mass first
    have hl : 0 ≤ l := by omega
    nlinarith [sq_nonneg l]

#print axioms residue_cost
#print axioms regular_certificate
end Green33FiniteMoore
