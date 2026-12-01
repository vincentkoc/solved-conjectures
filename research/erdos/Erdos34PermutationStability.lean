import Erdos34MeanSquareDisorder

/-! Optimizing the integer cutoff gives a two-sided comparison depending
only on the squared displacement and the two actual numbers of sums. -/

open Finset Erdos34MeanSquareDisorder Erdos34PrefixExcessEnergy

namespace Erdos34PermutationStability

theorem optimize {a b v : ℝ} (hb : 0<b) (hv : 0≤v)
    (bound : ∀ H : ℕ, ∃ c : ℝ, 0≤c ∧
      a ≤ b*(2*H+1)+c ∧ 2*((H:ℝ)+1)*c ≤ v) :
    a ≤ b+2*Real.sqrt b*Real.sqrt v := by
  let s := Real.sqrt v
  let t := Real.sqrt b
  have hs : 0≤ s := Real.sqrt_nonneg _
  have ht : 0<t := Real.sqrt_pos.mpr hb
  have hs2 : s^2=v := Real.sq_sqrt hv
  have ht2 : t^2=b := Real.sq_sqrt hb.le
  let H := ⌊s/(2*t)⌋₊
  have hr : 0≤ s/(2*t) := by positivity
  have lo : (H:ℝ)*(2*t) ≤ s := (le_div_iff₀ (by positivity)).mp (Nat.floor_le hr)
  have hi : s < ((H:ℝ)+1)*(2*t) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  obtain ⟨c,hc,one,two⟩ := bound H
  have upper : c ≤ t*s := by
    apply le_of_mul_le_mul_left (a:=2*((H:ℝ)+1)) _ (by positivity)
    calc
      _ ≤ v := two
      _ = s*s := by nlinarith only [hs2]
      _ ≤ (((H:ℝ)+1)*(2*t))*s := mul_le_mul_of_nonneg_right hi.le hs
      _ = _ := by ring
  have left : b*(2*H+1) ≤ b+t*s := by
    rw [←ht2]
    nlinarith only [mul_le_mul_of_nonneg_left lo ht.le]
  change a≤b+2*t*s
  linarith

theorem count_pos {n : ℕ} (hn : 0<n) (p : Equiv.Perm (Fin n)) :
    0 < (Erdos34.consecutiveSums n p).card := by
  let i : Fin n := ⟨0,hn⟩
  apply card_pos.mpr
  exact ⟨_,mem_image.mpr ⟨(i,i),mem_filter.mpr ⟨mem_univ _,le_rfl⟩,rfl⟩⟩

theorem two_sided {n : ℕ} (hn : 0<n) (p : Equiv.Perm (Fin n)) :
    let A : ℝ := (Erdos34.consecutiveSums n p).card
    let B : ℝ := (Erdos34.consecutiveSums n (Equiv.refl _)).card
    let V : ℝ := n*(energy p:ℝ)
    A ≤ B+2*Real.sqrt B*Real.sqrt V ∧ B ≤ A+2*Real.sqrt A*Real.sqrt V := by
  let A := (Erdos34.consecutiveSums n p).card
  let B := (Erdos34.consecutiveSums n (Equiv.refl _)).card
  have nonneg : 0≤energy p := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hv : 0 ≤ (n:ℝ)*(energy p:ℝ) := mul_nonneg (by positivity) (by exact_mod_cast nonneg)
  have bounds (H : ℕ) : ∃ c : ℝ, 0≤c ∧
      ((A:ℝ)≤B*(2*(H:ℝ)+1)+c ∧ (B:ℝ)≤A*(2*(H:ℝ)+1)+c) ∧
      2*((H:ℝ)+1)*c≤n*(energy p:ℝ) := by
    let E := (exceptional p H).card
    obtain ⟨f,g⟩ := two_way p H
    have cost := mul_le_mul_of_nonneg_right (budget p H) (by positivity : 0≤(n:ℤ))
    refine ⟨(E:ℝ)*n,by positivity,⟨by exact_mod_cast f,by exact_mod_cast g⟩,?_⟩
    have h : 2*((H:ℤ)+1)*((E:ℤ)*n)≤(n:ℤ)*energy p := by
      simpa only [mul_assoc,mul_comm (energy p) (n:ℤ)] using cost
    exact_mod_cast h
  constructor
  · apply optimize (by exact_mod_cast count_pos hn (Equiv.refl (Fin n))) hv
    intro H
    obtain ⟨c,hc,⟨f,_⟩,cost⟩ := bounds H
    exact ⟨c,hc,f,cost⟩
  · apply optimize (by exact_mod_cast count_pos hn p) hv
    intro H
    obtain ⟨c,hc,⟨_,g⟩,cost⟩ := bounds H
    exact ⟨c,hc,g,cost⟩

end Erdos34PermutationStability
