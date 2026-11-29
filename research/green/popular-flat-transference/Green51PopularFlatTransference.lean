import Green51RareSumDeletion
import Green51RadialCriticalDensity

/-! # A finite transference inequality for Green's original affine rank -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset Filter Real Module Green50Downsets Green50Sharp Green53ParityThreshold Green51SymmetricLayers
open scoped Pointwise Classical Topology

theorem attaining_flat {n : ℕ} (T : Finset (Cube n)) :
    ∃ S : AffineSubspace F (Cube n), (S : Set (Cube n)) ⊆ ↑T ∧
      finrank F S.direction = maxCosetDim F (Cube n) (T : Set (Cube n)) := by
  let dims : Set ℕ := {finrank F S.direction | (S : AffineSubspace F (Cube n)) (_h : (S : Set (Cube n)) ⊆ ↑T)}
  have bd : BddAbove dims := ⟨n,by
    rintro k ⟨S,_,rfl⟩
    simpa using Submodule.finrank_le S.direction⟩
  obtain ⟨S,inside,hit⟩ := Nat.sSup_mem (show dims.Nonempty from ⟨0,⊥,by simp,by simp⟩) bd
  exact ⟨S,inside,hit⟩

theorem finite_transfer {n b m : ℕ} {α : ℝ} (A : Finset (Cube n))
    (ordinary : n ≤ Green51.guaranteedMaxCosetDim n α + b)
    (buffer : α * (2:ℝ)^n + (m:ℝ)*cost n b ≤ A.card) :
    n ≤ maxCosetDim F (Cube n) (Green51PopularLayers.frequent A m : Set (Cube n)) + b := by
  obtain ⟨A',_,card,keep⟩ := delete_sample A b m
  have hcard := (Nat.cast_le (α:=ℝ)).mpr card
  push_cast at hcard
  have dense : α ≤ (A'.dens:ℝ) := by
    rw [cube_density,le_div_iff₀ (by positivity)]
    linarith
  have dim : Green51.guaranteedMaxCosetDim n α ≤ maxCosetDim F (Cube n) (↑(A'+A') : Set (Cube n)) :=
    Nat.sInf_le ⟨A',dense,rfl⟩
  obtain ⟨S,inS,hit⟩ := attaining_flat (A'+A')
  have high : n ≤ finrank F S.direction + b := by omega
  have inP := keep S high inS
  apply high.trans
  apply Nat.add_le_add_right
  apply le_csSup _ (show _ ∈ {finrank F K.direction | (K : AffineSubspace F (Cube n))
    (_ : (K : Set (Cube n)) ⊆ ↑(Green51PopularLayers.frequent A m))} from ⟨S,inP,rfl⟩)
  exact ⟨n,by rintro k ⟨K,_,rfl⟩; simpa using Submodule.finrank_le K.direction⟩

def Ordinary (c : ℝ) (b : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ α : ℝ,
  α > 1/2 - c/sqrt (n:ℝ) → α ≤ 1 → n ≤ Green51.guaranteedMaxCosetDim n α + b

def Popular (c : ℝ) (b : ℕ) (η : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (A : Finset (Cube n)) (m : ℕ), 1/2-c/sqrt (n:ℝ) < (A.dens:ℝ) →
    (m:ℝ) * cost n b * sqrt (n:ℝ) ≤ η * (2:ℝ)^n →
      n ≤ maxCosetDim F (Cube n) (Green51PopularLayers.frequent A m : Set (Cube n)) + b

theorem transfer {c d : ℝ} {b : ℕ} (ordinary : Ordinary d b) : Popular c b (d-c) := by
  filter_upwards [ordinary,eventually_ge_atTop 1] with n h hn A m dense lim
  have np : 0 < sqrt (n:ℝ) := sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have two : (0:ℝ) < 2^n := by positivity
  let loss : ℝ := (m:ℝ)*cost n b/(2:ℝ)^n
  have scale : loss ≤ (d-c)/sqrt (n:ℝ) := (div_le_div_iff₀ two np).mpr lim
  have non : 0 ≤ loss := by dsimp [loss]; positivity
  have upper : (A.dens:ℝ) ≤ 1 := by exact_mod_cast A.dens_le_one
  have above : 1/2-d/sqrt (n:ℝ) < (A.dens:ℝ)-loss := by rw [sub_div] at scale; linarith
  apply finite_transfer A (h _ above (by linarith))
  rw [cube_density]
  dsimp [loss]
  field_simp <;> linarith

theorem all_coefficients (h : ∀ d : ℝ, 0 < d → ∃ b : ℕ, Ordinary d b) (c : ℝ) (pos : 0 < c) :
    ∃ b : ℕ, Popular c b 1 := by
  obtain ⟨b,hb⟩ := h (c+1) (by linarith)
  exact ⟨b,by simpa using (transfer (c:=c) hb)⟩

end Green51PopularBlockers

#print axioms Green51PopularBlockers.attaining_flat
#print axioms Green51PopularBlockers.finite_transfer
#print axioms Green51PopularBlockers.Ordinary
#print axioms Green51PopularBlockers.Popular
#print axioms Green51PopularBlockers.transfer
#print axioms Green51PopularBlockers.all_coefficients
