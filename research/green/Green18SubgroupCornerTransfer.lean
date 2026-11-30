import Green18PositiveCommutingProbability

/-! # Averaging the inclusive corner count over a subgroup -/

namespace Green18SubgroupCornerTransfer

open Finset Fintype Green18CentralizerAverages Green18FiniteIndicatorMeans
open Green18TranslatedCornerFibres Green18LiteralCornerCount

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  (H : Subgroup G) [Fintype H]

def slide (h : H × H) : (G × G) ≃ (G × G) :=
  (Equiv.mulLeft (h.1 : G)).prodCongr (Equiv.mulLeft (h.2 : G))

def slice (A : Finset (G × G)) (s : G × G) : Finset (H × H) :=
  univ.filter fun h => slide H h s ∈ A

theorem average_mass (A : Finset (G × G)) : mean (fun s => mass (slice H A s))=mass A := by
  unfold mass
  simp only [slice,mem_filter,mem_univ,true_and]
  rw [mean_swap]
  have eq (v : H × H) := transport (slide H v) (fun s => bit (s∈A))
  exact (congrArg mean (funext eq)).trans (constant _)

omit [Fintype G] in
theorem relative_root (A : Finset (G × G)) (s : G × G) (v : H × H) (d : H) :
    rooted (slice H A s) d v = rooted A (d:G) (slide H v s) := by
  rcases s with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  simp [rooted,slice,slide,mul_assoc]

theorem average_frequency (A : Finset (G × G)) :
    mean (fun s => mean (frequency (slice H A s))) = mean (fun g : H => frequency A (g:G)) := by
  rw [mean_swap]
  congr 1
  funext d
  change mean (fun s => mean (fun v => rooted (slice H A s) d v))=_
  simp_rw [relative_root]
  rw [mean_swap]
  simp_rw [transport,constant,frequency]

theorem normalized (A : Finset (G × G)) :
    mean (frequency A) * (card G:ℝ)^3 = (Green18.numNaiveCorners A:ℝ) + A.card := by
  have h := frequency_eq A
  unfold mean
  rw [←h]
  field_simp

omit [DecidableEq G] in
theorem sub_sum (A : Finset (G × G)) :
    (∑ g : H, frequency A (g:G)) ≤ ∑ g : G, frequency A g := by
  classical
  let e : H ↪ G := ⟨Subtype.val,Subtype.val_injective⟩
  calc
    _ = ∑ g ∈ (univ.map e),frequency A g := by rw [sum_map]; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => (frequency_bounds A g).1)

universe u

/-- Every subgroup supplies a separate lower bound on the same ambient count. -/
theorem subgroup_bound {α : ℝ} (hα : 0<α) :
    ∃ (e : ℕ) (b : ℝ), 0<b ∧ ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G]
      (A : Finset (G × G)) (H : Subgroup G) [Fintype H], α*(card G:ℝ)^2 ≤ A.card →
      (commProb H:ℝ)^e*b*(card H:ℝ)*(card G:ℝ)^2 ≤ (Green18.numNaiveCorners A:ℝ) + A.card := by
  obtain ⟨e,c,hc,law⟩ := Green18PositiveCommutingProbability.inclusive.{u} (show 0<α/2 by positivity)
  refine ⟨e,c*(α/2),by positivity,?_⟩
  intro G _ _ _ A H _ ha
  let C := (commProb H:ℝ)^e * c
  have hcp : 0 ≤ (commProb H:ℝ) := by exact_mod_cast (commProb_pos (M := H)).le
  have hC : 0≤C := mul_nonneg (pow_nonneg hcp _) hc.le
  have localBound (B : Finset (H × H)) : C*(mass B-α/2) ≤ mean (frequency B) := by
    have hb := bounded _ (fun x : H × H => bit_bounds (x∈B))
    change 0 ≤ mass B ∧ mass B ≤ 1 at hb
    by_cases h : α/2 ≤ mass B
    · have incl := law H B (by
        rw [mass_eq,Fintype.card_prod,Nat.cast_mul,le_div_iff₀ (by positivity)] at h
        simpa only [sq] using h)
      rw [← normalized B] at incl
      have ch : C ≤ mean (frequency B) := le_of_mul_le_mul_right incl (by positivity)
      exact (mul_le_of_le_one_right hC (by linarith)).trans ch
    · exact (mul_nonpos_of_nonneg_of_nonpos hC (by linarith)).trans
        (bounded _ (frequency_bounds B)).1
  have h := mean_mono (fun s => localBound (slice H A s))
  simp only [scale,sub,constant,average_mass,average_frequency] at h
  have hα' : α ≤ mass A := by
    rw [mass_eq,Fintype.card_prod,Nat.cast_mul,le_div_iff₀ (by positivity)]
    simpa only [sq] using ha
  have h' := (mul_le_mul_of_nonneg_left (show α/2 ≤ mass A-α/2 by linarith) hC).trans h
  have sum := ((le_div_iff₀ (by positivity : 0<(card H:ℝ))).mp h').trans (sub_sum H A)
  rw [←frequency_eq A]
  calc
    _ = C*(α/2)*(card H:ℝ)*(card G:ℝ)^2 := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right sum (sq_nonneg _)

end Green18SubgroupCornerTransfer

#print axioms Green18SubgroupCornerTransfer.subgroup_bound
