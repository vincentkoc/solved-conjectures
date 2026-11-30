import MinModulusUnhitCount
import MinModulusSetLabellings

/-! # A finite upper bound for the fraction of valid sets modulo a prime -/

open Finset Function
namespace Arxiv.«2607.08366».RandomValidity

noncomputable def validSets (n p : ℕ) [NeZero p] : Finset (Finset (ZMod p)) := by
  classical
  exact (univ.powersetCard n).filter IsValidMod

theorem valid_labelling {n p : ℕ} [NeZero p] {v : Fin n → ZMod p}
    (hv : v ∈ labelled n (validSets n p)) : indexedValid v := by
  classical
  obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
  obtain ⟨hi,he⟩ := (mem_filter.mp hv).2
  let e : Fin n ↪ ZMod p := ⟨v,hi⟩
  apply (indexed_iff e).mp
  rw [map_eq_image]
  change IsValidMod (supportSet v)
  rw [he]
  exact (mem_filter.mp hA).2

theorem labelled_unhit {k p : ℕ} [Fact p.Prime] (P : Finset (Fin k →₀ ℕ))
    (hP : P ⊆ profiles k (k+1)) :
    (labelled (k+1) (validSets (k+1) p)).card ≤ ∑ x : Fin k → ZMod p, (survivors P x).card := by
  classical
  let T := (univ : Finset (Fin k → ZMod p)).sigma (survivors P)
  let f (a : (x : Fin k → ZMod p) × ZMod p) : Fin (k+1) → ZMod p := Fin.cons a.2 a.1
  have sub : labelled (k+1) (validSets (k+1) p) ⊆ T.image f := by
    intro v hv
    have hvalid := valid_labelling hv
    let x := Fin.tail v
    let y := v 0
    have hxy : Fin.cons y x=v := Fin.cons_self_tail _
    have miss (m : Fin k →₀ ℕ) (hm : m∈P) : predicted m x ≠ y := by
      intro eq
      apply forbid_anchor x (hP hm)
      rw [eq,hxy]
      exact hvalid
    have hy : y ∈ survivors P x := by
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      exact sum_eq_zero (fun m hm => if_neg (miss m hm))
    exact mem_image.mpr ⟨⟨x,y⟩,mem_sigma.mpr ⟨mem_univ _,hy⟩,hxy⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [T]))

theorem valid_set_bound {k p : ℕ} [Fact p.Prime] (hp : k+1<p) (hk : 0 < k) :
    ((validSets (k+1) p).card:ℝ)*(k+1).factorial*((2*k).choose (k+1)) ≤ (p:ℝ)^k*p^2 := by
  classical
  let P := profiles k (k+1)
  have pc : P.card=(2*k).choose (k+1) := by rw [profile_count];congr 1;omega
  have hpos : P.Nonempty := card_pos.mp (by rw [pc]; exact Nat.choose_pos (by omega))
  have b := unhit_bound hp P (Subset.rfl) hpos
  have hf := labelled_count (validSets (k+1) p) (fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2)
  have hl := labelled_unhit (p:=p) P (Subset.rfl)
  rw [hf] at hl
  have hl' : ((validSets (k+1) p).card:ℝ)*(k+1).factorial ≤
      ∑ x : Fin k → ZMod p, ((survivors P x).card:ℝ) := by exact_mod_cast hl
  exact (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg P.card)).trans b |> fun hh => by simpa only [pc] using hh

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.valid_labelling
#print axioms Arxiv.«2607.08366».RandomValidity.labelled_unhit
#print axioms Arxiv.«2607.08366».RandomValidity.valid_set_bound
