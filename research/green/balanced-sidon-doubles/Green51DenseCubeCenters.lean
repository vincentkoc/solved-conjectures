import Green51DenseCubeShifts

/-! # Translation centers for binary affine subspaces -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2
variable {n : ℕ}

noncomputable def centers (D : Finset (Cube n)) (W : Submodule F (Cube n)) : Finset (Cube n) :=
  univ.filter fun z => ∀ w∈W,z+w∈D

theorem center_top {D : Finset (Cube n)} {W : Submodule F (Cube n)} {z : Cube n} :
    z∈centers D W ↔ ∀ w∈W,z+w∈D := by simp [centers]

theorem bottom_centers (D : Finset (Cube n)) : centers D ⊥=D := by ext z;simp [center_top]

theorem extend_centers (D : Finset (Cube n)) (W : Submodule F (Cube n))
    (large : 2*2^(finrank F W) ≤ (centers D W).card) :
    ∃ V : Submodule F (Cube n),finrank F V=finrank F W+1 ∧
      (centers D W).card^2≤2*2^n*(centers D V).card := by
  classical
  let T := centers D W
  let B := (W:Set (Cube n)).toFinset
  have cardW : B.card=2^(finrank F W) := by
    rw [show B.card=Fintype.card W from Set.toFinset_card _]
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
  have pos := Nat.two_pow_pos (finrank F W)
  obtain ⟨y,hy,good⟩ := heavy_outside T B (card_pos.mp (by change 0<(centers D W).card;omega))
    (by simpa [cardW,T] using large)
  have outside : y∉W := by simpa [B] using hy
  let V := W ⊔ Submodule.span F {y}
  have inc : T.filter (fun z => z+y∈T) ⊆ centers D V := by
    intro z hz
    obtain ⟨zW,zyW⟩ := mem_filter.mp hz
    apply center_top.mpr
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp hb
    rcases (show ∀ s:F,s=0 ∨ s=1 from by decide) j with rfl|rfl
    · simpa using center_top.mp zW a ha
    · simpa [add_assoc,add_comm,add_left_comm] using center_top.mp zyW a ha
  exact ⟨V,Submodule.finrank_sup_span_singleton outside,
    (by simpa [Cube,Fintype.card_pi] using good.trans (Nat.mul_le_mul_left _ (card_le_card inc)))⟩

theorem center_dimension {D : Finset (Cube n)} {W : Submodule F (Cube n)} {z : Cube n}
    (hz : z∈centers D W) : finrank F W≤ maxCosetDim F (Cube n) (↑D:Set _) := by
  let P := AffineSubspace.mk' z W
  have inside : (P:Set (Cube n))⊆ ↑D := by
    intro v hv
    have hw : v-z∈W := (AffineSubspace.mem_mk').1 hv
    simpa [add_comm] using center_top.mp hz (v-z) hw
  have bound := maxCosetDim_mono F (Cube n) inside
  rwa [maxCosetDim_affineSubspace,AffineSubspace.direction_mk'] at bound

end Green51SidonThinning

#print axioms Green51SidonThinning.centers
#print axioms Green51SidonThinning.center_top
#print axioms Green51SidonThinning.bottom_centers
#print axioms Green51SidonThinning.extend_centers
#print axioms Green51SidonThinning.center_dimension
