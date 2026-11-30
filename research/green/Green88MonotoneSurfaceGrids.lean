import Green88TrilinearSurfacePacking
import FormalConjectures.GreensOpenProblems.«88»

/-! The geometric bound on the exact finite-grid objects from Green 88,
after an arbitrary increasing reparametrization of each axis. -/

namespace Green88MonotoneSurfaceGrids

open Green88QuadraticGradientColours Green88RealQuadraticFields Arxiv.«1609.08688»

def realize {N : ℕ} (e : Fin 3 → Fin N → ℝ) (x : Fin 3 → Fin N) : Point :=
  fun i => e i (x i)

theorem realize_inj {N : ℕ} {e : Fin 3 → Fin N → ℝ} (he : ∀ i, StrictMono (e i)) :
    Function.Injective (realize e) := by
  intro x y h
  funext i
  exact (he i).injective (congrFun h i)

theorem realize_comparable {N : ℕ} {e : Fin 3 → Fin N → ℝ} (he : ∀ i, StrictMono (e i))
    {x y : Fin 3 → Fin N} (h : IsComparable₂ x y) : IsComparable₂ (realize e x) (realize e y) := by
  have forward {u v : Fin 3 → Fin N} (h : lt₂ u v) : lt₂ (realize e u) (realize e v) := by
    obtain ⟨i, j, hne, hi, hj⟩ := h
    exact ⟨i, j, hne, he i hi, he j hj⟩
  exact h.imp forward forward

theorem grid_bound {N : ℕ} {S : Finset (Fin 3 → Fin N)}
    (hp : (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂) (e : Fin 3 → Fin N → ℝ)
    (he : ∀ i, StrictMono (e i)) (Q : Quad) (c : ℝ)
    (hn : ∃ z, twisted Q c z ≠ 0) (hs : ∀ x ∈ S, twisted Q c (realize e x) = 0) :
    S.card ≤ 6 * N := by
  classical
  let B (i : Fin 3) := Finset.univ.image (e i)
  let T := S.image (realize e)
  have hB : ∀ x ∈ T, ∀ i, x i ∈ B i := by
    intro x hx i
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have ht : (T : Set Point).Pairwise IsComparable₂ := by
    intro u hu v hv hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact realize_comparable he (hp hx hy (fun h => hne (congrArg _ h)))
  have hz : ∀ x ∈ T, twisted Q c x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hs y hy
  have bound := Green88TrilinearSurfacePacking.box_bound B hB ht Q c hn hz
  have cb (i : Fin 3) : (B i).card = N := by
    simp [B, Finset.card_image_of_injective _ (he i).injective]
  simpa [T, Finset.card_image_of_injective _ (realize_inj he), cb, ← Nat.mul_assoc] using bound

end Green88MonotoneSurfaceGrids

#print axioms Green88MonotoneSurfaceGrids.realize
#print axioms Green88MonotoneSurfaceGrids.realize_inj
#print axioms Green88MonotoneSurfaceGrids.realize_comparable
#print axioms Green88MonotoneSurfaceGrids.grid_bound
