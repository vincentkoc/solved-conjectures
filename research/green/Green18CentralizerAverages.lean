import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! # Centralizer averages and the commuting probability of subgroups -/

namespace Green18CentralizerAverages

open Finset Fintype

noncomputable def mean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / card X

theorem mean_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

theorem mean_swap {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← sum_div, div_div, Finset.sum_comm (f := f)]
  rw [mul_comm]

noncomputable def indicator {G : Type*} [Group G] (x y : G) : ℝ := by
  classical
  exact if x*y=y*x then 1 else 0

theorem symmetric {G : Type*} [Group G] (x y : G) : indicator x y = indicator y x := by
  classical
  simp only [indicator, eq_comm (a := x*y)]

noncomputable def density {G : Type*} [Group G] [Fintype G] (K : Subgroup G) : ℝ :=
  (Nat.card K : ℝ) / card G

theorem density_index {G : Type*} [Group G] [Fintype G] (K : Subgroup G) :
    density K = (K.index : ℝ)⁻¹ := by
  have q : (Nat.card K : ℝ) * K.index = card G := by
    exact_mod_cast K.card_mul_index.trans Nat.card_eq_fintype_card
  rw [density, ← q, ← one_div]
  have h : (Nat.card K : ℝ) ≠ 0 := by exact_mod_cast (Finite.card_pos (α := K)).ne'
  field_simp

theorem density_restrict {G : Type*} [Group G] [Fintype G] (K H : Subgroup G)
    [Fintype H] : density K ≤ density (K.subgroupOf H) := by
  have hk : K.relIndex (⊤ : Subgroup G) ≠ 0 := by rw [Subgroup.relIndex_top_right]; exact K.index_ne_zero_of_finite
  have h := K.relIndex_le_of_le_right (show H ≤ ⊤ from le_top) hk
  rw [Subgroup.relIndex_top_right] at h
  rw [density_index, density_index]
  apply inv_anti₀ (by exact_mod_cast (Nat.pos_of_ne_zero (K.subgroupOf H).index_ne_zero_of_finite))
  exact_mod_cast h

theorem sampled {X G : Type*} [Group X] [Group G] [Fintype X] (φ : X →* G) (g : G) :
    mean (fun x => indicator (φ x) g) = density ((Subgroup.centralizer {g}).comap φ) := by
  classical
  let K := (Subgroup.centralizer {g}).comap φ
  have eq : (univ.filter fun x : X => φ x*g=g*φ x).card = Nat.card K := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [K,Subgroup.mem_centralizer_singleton_iff]
  simp only [mean, indicator, Finset.sum_boole, density]
  rw [eq]

theorem restrict_mean {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    [Fintype H] (g : G) : mean (fun x : G => indicator x g) ≤ mean (fun x : H => indicator (x:G) g) := by
  have h := density_restrict (Subgroup.centralizer ({g} : Set G)) H
  change mean (fun x : G => indicator ((MonoidHom.id G) x) g) ≤ mean (fun x : H => indicator (H.subtype x) g)
  rw [sampled,sampled]
  rw [Subgroup.comap_id]
  rw [Subgroup.comap_subtype]
  exact h

theorem identity {G : Type*} [Group G] [Fintype G] :
    mean (fun x : G => mean (indicator x)) = (commProb G : ℝ) := by
  classical
  unfold mean
  rw [← sum_div,div_div, ← Fintype.sum_prod_type']
  simp only [indicator,Finset.sum_boole]
  rw [commProb_def,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_natCast,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,sq]
  rfl

theorem subgroup {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H] :
    (commProb G : ℝ) ≤ (commProb H : ℝ) := by
  rw [← identity, ← identity]
  calc
    mean (fun x : G => mean (indicator x)) ≤ mean (fun x : G => mean (fun y : H => indicator (y:G) x)) := by
      apply mean_mono
      intro x
      change mean (fun y => indicator x y) ≤ _
      simp_rw [symmetric x]
      exact restrict_mean H x
    _ = mean (fun y : H => mean (fun x : G => indicator (y:G) x)) := mean_swap _
    _ ≤ mean (fun y : H => mean (indicator y)) := by
      apply mean_mono
      intro y
      have h := restrict_mean H (y:G)
      change mean (fun x => indicator (y:G) x) ≤ mean (fun x : H => indicator y x)
      simp_rw [symmetric (y:G), symmetric y]
      convert h using 1
      congr 1
      funext x
      classical
      simp [indicator, Subtype.ext_iff]

end Green18CentralizerAverages

#print axioms Green18CentralizerAverages.subgroup
