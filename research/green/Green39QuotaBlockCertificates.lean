import Green39ContainedSampleRooting

/-! # Probability of avoiding a prescribed family of private offset bins -/

open Finset Real Green39CompositionPolyaStep Green39MatchedGapAvoidance
open Green39PackingRectangleUnion Green39HoleGapMarginal Green39PackedDeletionRate
open Green39IndependentHitting
open scoped Classical

namespace Green39QuotaBlockCertificates

def witnessed {k : ℕ} (m w j : ℕ) (f : Fin k →₀ ℕ) : Prop :=
  ∃ i : Fin (k/2), m-j*w-1 ≤ f (first i) ∧ j*w+w-1 ≤ f (second i)

theorem mean_mono {I : Type*} [Fintype I] [DecidableEq I] {f g : (I →₀ ℕ) → ℝ} (n : ℕ)
    (le : ∀ x ∈ layer I n, f x ≤ g x) : mean n f ≤ mean n g :=
  div_le_div_of_nonneg_right (sum_le_sum le) (Nat.cast_nonneg _)

theorem exp_bound {k n M d s : ℕ} (large : 2 ≤ k) (room : 2*M ≤ n) (b : ℕ → ℕ)
    (order : Monotone b) (inside : b d < M) (gaps : ∀ l<d,s ≤ b (l+1)-b l) :
    mean n (fun f => ∏ i : Fin (k/2), safe M b (d+1) i f) ≤
      exp (-(cost k n M s)*((d:ℝ)+1)) := by
  let i : Fin (k/2) := ⟨0,by omega⟩
  let W := layer (Fin k) n
  have : Nonempty (Fin k) := ⟨first i⟩
  have pop : 0 < (W.card:ℝ) := by exact_mod_cast pos (I:=Fin k) n
  have cnt := separated_bound (distinct i) room b order d s inside gaps
  rw [Fintype.card_fin] at cnt
  have sub : hit (first i) (second i) n M b (d+1) ⊆ W := fun _ h => (criterion.mp h).1
  have cap := cnt.trans (Nat.add_le_add_right (card_le_card sub) _)
  have posB : 0 ≤ oneBound k n M d s := by
    change 0 ≤ 1-_/ (W.card:ℝ)
    rw [sub_nonneg,div_le_one pop,sub_le_iff_le_add]
    exact_mod_cast cap
  let v := F k n (M-1)-F k n (M-1+s)
  have raw : oneBound k n M d s ≤ exp (-((d:ℝ)+1)*v) := by
    apply le_trans _ (add_one_le_exp _)
    have nz : 0 ≤ F k n (M-1+s) := by unfold F;positivity
    dsimp [oneBound,v,F] at *
    push_cast
    simp only [div_eq_mul_inv] at nz ⊢
    linarith only [nz]
  refine (upper (by omega : 0<k) room b order inside gaps).trans
    ((pow_le_pow_left₀ posB raw (k/2)).trans_eq ?_)
  rw [←exp_nat_mul]
  congr 1
  dsimp [cost,v]
  ring

theorem avoiding {k n m w : ℕ} (large : 2 ≤ k) (wp : 0 < w) (room : 2*(m+w-1) ≤ n)
    (D : Finset ℕ) (fits : ∀ j ∈ D,j*w+w ≤ m) :
    mean n (fun f : Fin k →₀ ℕ => mark (∀ j∈D, ¬witnessed m w j f)) ≤
      exp (-(cost k n (m+w-1) w)*(D.card:ℝ)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  by_cases empty : D=∅
  · subst D
    simp [mark,Green39OppositeWeightMeans.constant]
  let d := D.card-1
  have cp := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have hc : D.card=d+1 := by dsimp [d];omega
  let idx := fun j : ℕ => (⟨min j d,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (d+1))
  let j := fun l => D.orderEmbOfFin hc (idx l)
  let b := fun l => j l*w+w-1
  have mem (l) : j l∈D := orderEmbOfFin_mem D hc _
  have step : Monotone j := fun _ _ le => (D.orderEmbOfFin hc).monotone (min_le_min_right _ le)
  have mono : Monotone b := fun _ _ le => Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right w (step le)) _) _
  have gaps (l) (hl : l<d) : w ≤ b (l+1)-b l := by
    have lt : idx l < idx (l+1) := by change min l d < min (l+1) d;omega
    have le := Nat.mul_le_mul_right w (Nat.succ_le_of_lt ((D.orderEmbOfFin hc).strictMono lt))
    change (j l+1)*w ≤ j (l+1)*w at le
    rw [Nat.add_mul,one_mul] at le
    dsimp [b]
    omega
  have bd : b d < m+w-1 := by have := fits _ (mem d);dsimp [b];omega
  have old := exp_bound large room b mono bd gaps
  rw [hc,Nat.cast_add,Nat.cast_one]
  refine le_trans (mean_mono n ?_) old
  intro f _
  by_cases yes : ∀ t∈D, ¬witnessed m w t f
  · rw [mark,if_pos yes]
    apply le_of_eq
    symm
    apply prod_eq_one
    intro i _
    apply if_neg
    rintro ⟨l,h,hl,hr⟩
    have pair := (Green39AdaptivePrivateBins.inflated (x:=f (first i)) (y:=f (second i)) wp (fits _ (mem l))).mpr ⟨hl,hr⟩
    exact yes _ (mem l) ⟨i,pair⟩
  · rw [mark,if_neg yes]
    apply prod_nonneg
    intro i _
    unfold safe
    split <;> norm_num

#print axioms exp_bound
#print axioms avoiding

end Green39QuotaBlockCertificates
