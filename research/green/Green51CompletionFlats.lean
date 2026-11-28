import Green51CompletionModels
import Green51TenDimensions
import Green51FourSpaceMasks

/-! # Explicit affine three-spaces in eight nineteen-point models -/

open Finset Green50Downsets Green51SystematicChecks Green51TenDimensions Green51CompletionModels
open scoped Classical Pointwise
namespace Green51CompletionFlats
local notation "F" => ZMod 2
local notation "V" => Cube 12

private def directionMap (d : Fin 3 → ℕ) : Cube 3 →ₗ[F] V :=
  Fintype.linearCombination F (fun i => point 12 (d i))

private theorem contains_range (A : Finset V) (p : V) (L : Cube 3 →ₗ[F] V)
    (hit : ∀ z, p+L z∈A+A) : p +ᵥ (L.range : Set V) ⊆ ↑(A+A) := by
  intro x hx
  have H : ∃ w : V, (∃ z : Cube 3, L z=w) ∧ p+w=x := hx
  exact H.elim (fun w hw => hw.1.elim (fun z hz => (hw.2 ▸ (hz ▸ hit z))))

theorem certificate (A : Finset V) (p : V) (L : Cube 3 →ₗ[F] V)
    (ker : ∀ z, L z=0 → z=0) (hit : ∀ z,p+L z∈A+A) : ∃ x,FlatAt A x := by
  have inj := (injective_iff_map_eq_zero L).mpr ker
  refine ⟨p,L.range,?_,contains_range A p L hit⟩
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Cube]

/-- A pair of sites attains each of the eight corners. -/
private theorem corners (a : List ℕ) (p : V) (L : Cube 3 →ₗ[F] V) (pairs : Fin 8 → ℕ × ℕ)
    (inside : ∀ j,(pairs j).1∈a ∧ (pairs j).2∈a)
    (sum : ∀ j : Fin 8, p+L (point 3 j.val)=point 12 ((pairs j).1 ^^^ (pairs j).2)) :
    ∀ z,p+L z∈Green51FrameMaps.sites a+Green51FrameMaps.sites a := by
  intro z
  let j : Fin 8 := ⟨Green51FourSpace.encode z,Green51FourSpace.encode_lt z⟩
  have hz : point 3 j.val=z := Green51FourSpace.decode_encode z
  have mem {x : ℕ} (h : x∈a) : point 12 x∈Green51FrameMaps.sites a :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,h,rfl⟩)
  have eq := (congrArg (fun v => p+L v) hz.symm).trans ((sum j).trans
    (Green51SystematicChecks.point_xor 12 _ _))
  exact Eq.mpr (congrArg (fun v => v∈Green51FrameMaps.sites a+Green51FrameMaps.sites a) eq)
    (add_mem_add (mem (inside j).1) (mem (inside j).2))

def rejected : List (Fin 23) := [0,1,2,3,4,6,12,13]

set_option maxHeartbeats 4000000 in
theorem contains (i : Fin 23) (h : i∈rejected) : ∃ p,FlatAt (model i) p := by
  simp only [rejected,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certificate (model 0) (point 12 24) (directionMap ![7,216,25]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 0)) (point 12 24) (directionMap ![7,216,25]) ![(8,16),(32,63),(64,128),(256,455),(0,1),(2,4),(512,729),(874,948)]
        (by decide +kernel) (by decide +kernel))
  · exact certificate (model 1) (point 12 24) (directionMap ![7,216,25]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 1)) (point 12 24) (directionMap ![7,216,25]) ![(8,16),(32,63),(64,128),(256,455),(0,1),(2,4),(512,729),(874,948)]
        (by decide +kernel) (by decide +kernel))
  · exact certificate (model 2) (point 12 24) (directionMap ![7,216,25]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 2)) (point 12 24) (directionMap ![7,216,25]) ![(8,16),(32,63),(64,128),(256,455),(0,1),(2,4),(512,729),(1024,1246)]
        (by decide +kernel) (by decide +kernel))
  · exact certificate (model 3) (point 12 24) (directionMap ![7,216,25]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 3)) (point 12 24) (directionMap ![7,216,25]) ![(8,16),(32,63),(64,128),(256,455),(0,1),(2,4),(512,729),(1024,1246)]
        (by decide +kernel) (by decide +kernel))
  · exact certificate (model 4) (point 12 24) (directionMap ![7,216,25]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 4)) (point 12 24) (directionMap ![7,216,25]) ![(8,16),(32,63),(64,128),(256,455),(0,1),(2,4),(512,729),(1024,1246)]
        (by decide +kernel) (by decide +kernel))
  · exact certificate (model 6) (point 12 40) (directionMap ![7,232,43]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 6)) (point 12 40) (directionMap ![7,232,43]) ![(8,32),(16,63),(64,128),(256,455),(1,2),(0,4),(1024,1259),(2048,2284)]
        (by decide +kernel) (by decide +kernel))
  · exact certificate (model 12) (point 12 24) (directionMap ![7,216,25]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 12)) (point 12 24) (directionMap ![7,216,25]) ![(8,16),(32,63),(64,128),(256,455),(0,1),(2,4),(512,729),(1024,1246)]
        (by decide +kernel) (by decide +kernel))
  · exact certificate (model 13) (point 12 24) (directionMap ![7,216,25]) (by decide +kernel)
      (corners (Green51FrameRows.labels (extra 13)) (point 12 24) (directionMap ![7,216,25]) ![(8,16),(32,63),(64,128),(256,455),(0,1),(2,4),(512,729),(1024,1246)]
        (by decide +kernel) (by decide +kernel))

end Green51CompletionFlats
#print axioms Green51CompletionFlats.contains
