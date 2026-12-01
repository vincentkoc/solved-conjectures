import MoserWormGridCode

/-! A finite family of genuine anchored traces covers all traces at scale 3/m. -/

set_option pp.fullNames true

namespace MoserWorm.FiniteTests

private theorem close_sample {m : ℕ} (hm : 0 < m) {f g : Trace}
    (hc : code m f = code m g) (k : Fin (m+1)) :
    dist (f.path (sample m k)) (g.path (sample m k)) ≤ 2 / (m : ℝ) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hb (i : Fin 2) : dist (f.path (sample m k) i) (g.path (sample m k) i) ≤ 1 / m := by
    have he := cell_eq_of_code m hc k i
    have h₁ := Int.floor_le ((m : ℝ) * f.path (sample m k) i)
    have h₂ := Int.lt_floor_add_one ((m : ℝ) * f.path (sample m k) i)
    have h₃ := Int.floor_le ((m : ℝ) * g.path (sample m k) i)
    have h₄ := Int.lt_floor_add_one ((m : ℝ) * g.path (sample m k) i)
    change ⌊_⌋ = ⌊_⌋ at he
    rw [he] at h₁ h₂
    rw [Real.dist_eq, abs_le]
    constructor
    · have hh : g.path (sample m k) i - f.path (sample m k) i ≤ 1 / (m : ℝ) := by
        rw [le_div_iff₀ hp]
        linarith
      linarith
    · rw [le_div_iff₀ hp]
      linarith
  have hd := EuclideanSpace.dist_sq_eq (f.path (sample m k)) (g.path (sample m k))
  rw [Fin.sum_univ_two] at hd
  have h₀ := sq_le_sq' (by linarith [(dist_nonneg : 0 ≤ dist (f.path (sample m k) 0) (g.path (sample m k) 0)), hb 0]) (hb 0)
  have h₁ := sq_le_sq' (by linarith [(dist_nonneg : 0 ≤ dist (f.path (sample m k) 1) (g.path (sample m k) 1)), hb 1]) (hb 1)
  have hr : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  rw [hr]
  nlinarith [sq_nonneg (1 / (m : ℝ)), show 0 ≤ 1 / (m : ℝ) by positivity,
    (dist_nonneg : 0 ≤ dist (f.path (sample m k)) (g.path (sample m k)))]

theorem sample_near {m : ℕ} (hm : 0 < m) (t : Time) :
    ∃ k : Fin (m+1), dist t (sample m k) ≤ 1 / (m : ℝ) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  let j : ℕ := ⌊(t : ℝ) * m⌋₊
  have hj : j ≤ m := Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right t.2.2 hp.le)
  refine ⟨⟨j, by omega⟩, ?_⟩
  have hlo : (j : ℝ) ≤ (t : ℝ) * m := Nat.floor_le (mul_nonneg t.2.1 hp.le)
  have hhi : (t : ℝ) * m < (j : ℝ)+1 := Nat.lt_floor_add_one _
  change |(t : ℝ) - j / m| ≤ 1 / m
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hlo)),
    sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
  linarith

abbrev Codes (m : ℕ) := Set.range (code m)

noncomputable def representative (m : ℕ) (a : Codes m) : Trace := a.property.choose

theorem representative_code (m : ℕ) (a : Codes m) : code m (representative m a) = a.val :=
  a.property.choose_spec

noncomputable def cloud (m : ℕ) (a : Codes m) : Finset Plane := by
  classical
  exact Finset.univ.image fun k => (representative m a).path (sample m k)

noncomputable def tests (m : ℕ) : Finset (Finset Plane) := by
  classical
  exact (Finset.univ : Finset (Codes m)).image (cloud m)

theorem tests_card (m : ℕ) : (tests m).card ≤ 9 ^ m := by
  classical
  calc
    _ ≤ Fintype.card (Codes m) := Finset.card_image_le.trans_eq Finset.card_univ
    _ ≤ Fintype.card (Fin m → Fin 2 → Fin 3) := Fintype.card_subtype_le _
    _ = _ := by simp

theorem test_size_and_worm (m : ℕ) (w : Finset Plane) (hw : w ∈ tests m) :
    w.card ≤ m+1 ∧ ∃ W ∈ Worms, (w : Set Plane) ⊆ W := by
  classical
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
  constructor
  · exact Finset.card_image_le.trans (by simp)
  · refine ⟨Set.range (representative m a).path, ⟨_, (representative m a).lip, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨_, rfl⟩

theorem near_test {m : ℕ} (hm : 0 < m) (f : Trace) :
    ∃ w ∈ tests m, ∀ t, ∃ y ∈ w, dist (f.path t) y ≤ 3 / (m : ℝ) := by
  classical
  let a : Codes m := ⟨code m f, f, rfl⟩
  let g := representative m a
  refine ⟨cloud m a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, ?_⟩
  intro t
  obtain ⟨k, hk⟩ := sample_near hm t
  refine ⟨g.path (sample m k), Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, (dist_triangle _ (f.path (sample m k)) _).trans ?_⟩
  have h₁ : dist (f.path t) (f.path (sample m k)) ≤ dist t (sample m k) := by
    simpa using f.lip.dist_le_mul t (sample m k)
  have h₂ := close_sample hm (representative_code m a).symm k
  change dist (f.path (sample m k)) (g.path (sample m k)) ≤ _ at h₂
  exact (add_le_add (h₁.trans hk) h₂).trans_eq (by ring)

#print axioms tests_card
#print axioms test_size_and_worm
#print axioms near_test

end MoserWorm.FiniteTests
