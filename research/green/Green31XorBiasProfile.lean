import Green31XorOrientations
import Green31FibreJensen

/-! # Distinct XORs and the coordinate bias profile of a binary Sidon family -/

open Green31XorOrientations Green31FibreJensen

namespace Green31XorBiasProfile

variable {n : ℕ}

def xors (S : Finset (𝔽₂ n)) : Finset (𝔽₂ n) := S.offDiag.image (fun p => p.1+p.2)

def ones (S : Finset (𝔽₂ n)) (i : Fin n) : ℕ := (S.filter (fun a => a i ≠ 0)).card

def totalDistance (S : Finset (𝔽₂ n)) := ∑ i, 2 * ones S i * (S.card - ones S i)

theorem fibre_mass (S : Finset (𝔽₂ n)) :
    ∑ u ∈ xors S, (fibre S u).card = S.card*(S.card-1) := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to (s:=S.offDiag) (t:=xors S) (g:=fun p => p.1+p.2)
    (fun _ hp => Finset.mem_image_of_mem _ hp) (fun _ => (1:ℕ))
  simpa [fibre,Finset.offDiag_card,Nat.mul_sub] using h

theorem coordinate_pairs (S : Finset (𝔽₂ n)) (i : Fin n) :
    (S.offDiag.filter (fun p => (p.1+p.2) i ≠ 0)).card = 2 * ones S i * (S.card - ones S i) := by
  let A := S.filter (fun a => a i ≠ 0)
  let B := S \ A
  have bits : ∀ a b : ZMod 2, a+b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by decide
  have hset : S.offDiag.filter (fun p => (p.1+p.2) i ≠ 0) = A ×ˢ B ∪ B ×ˢ A := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter,Finset.mem_offDiag,Finset.mem_union,Finset.mem_product,
      Finset.mem_sdiff, A, B, Pi.add_apply]
    rw [bits]
    grind
  have hd : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    apply Finset.disjoint_left.2
    rintro ⟨a,b⟩ h1 h2
    exact (Finset.mem_sdiff.1 (Finset.mem_product.1 h2).1).2 (Finset.mem_product.1 h1).1
  rw [hset,Finset.card_union_of_disjoint hd,Finset.card_product,Finset.card_product]
  have ha : A.card = ones S i := rfl
  have hb : B.card = S.card - A.card := Finset.card_sdiff_of_subset (Finset.filter_subset ..)
  rw [hb,ha]
  ring

theorem fibre_distance (S : Finset (𝔽₂ n)) :
    ∑ u ∈ xors S, (fibre S u).card*(support u).card = totalDistance S := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to' (s:=S.offDiag) (t:=xors S) (g:=fun p => p.1+p.2)
    (fun _ hp => Finset.mem_image_of_mem _ hp) (fun u => (support u).card)
  calc
    _ = ∑ p ∈ S.offDiag, (support (p.1+p.2)).card := by simpa [fibre] using h
    _ = ∑ i, (S.offDiag.filter (fun p => (p.1+p.2) i ≠ 0)).card := by
      simp only [support,Finset.card_filter]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun i _ => coordinate_pairs S i)

theorem xor_profile {S : Finset (𝔽₂ n)} (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n)))
    (hs : 2 ≤ S.card) :
    let m := S.card*(S.card-1)
    (m:ℝ) * Real.exp (-(Real.log 2)*(totalDistance S:ℝ)/m) ≤ (xors S).card := by
  apply capacity_average (xors S) (fun u => (fibre S u).card) (fun u => (support u).card)
    (Nat.mul_pos (by omega) (by omega)) (fibre_mass S) (fibre_distance S)
  exact fun u _ => capacity hS u

#print axioms xor_profile
end Green31XorBiasProfile
