import NearSquareLocalFactors

/-! # Counting arbitrary sets of residue classes at a finite cutoff -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

def periodicSet {q : ℕ} (S : Finset (ZMod q)) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun n => (n : ZMod q) ∈ S)

theorem periodic_bounds {q : ℕ} [NeZero q] (S : Finset (ZMod q)) (N : ℕ) :
    N/q*S.card ≤ (periodicSet S N).card ∧
      (periodicSet S N).card ≤ (N/q+1)*S.card := by
  have hq := NeZero.pos q
  have down (n : ℕ) : (n : ZMod q).val + q*(n/q) = n := by
    simpa only [ZMod.val_natCast] using Nat.mod_add_div n q
  constructor
  · let f (u : ℕ × ZMod q) := u.2.val + q*u.1
    have hdiv (u : ℕ × ZMod q) : f u / q = u.1 := by
      simp [f,Nat.add_mul_div_left, hq,Nat.div_eq_of_lt u.2.val_lt]
    have hcast (u : ℕ × ZMod q) : (f u : ZMod q) = u.2 := by simp [f]
    have hinj : Function.Injective f := by
      intro u v h
      exact Prod.ext ((hdiv u).symm.trans ((congrArg (·/q) h).trans (hdiv v)))
        ((hcast u).symm.trans ((congrArg (fun a : ℕ => (a : ZMod q)) h).trans (hcast v)))
    have hmem : Set.MapsTo f (↑(range (N/q) ×ˢ S : Finset (ℕ × ZMod q)) : Set _) (periodicSet S N) := by
      intro u hu
      obtain ⟨hi,hs⟩ := Finset.mem_product.mp hu
      have hle := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (mem_range.mp hi))
      have hN := Nat.mul_div_le N q
      have ha := u.2.val_lt
      apply mem_filter.mpr
      exact ⟨mem_range.mpr (by dsimp [f]; rw [Nat.mul_succ] at hle; omega), hcast u ▸ hs⟩
    simpa using Finset.card_le_card_of_injOn f hmem hinj.injOn
  · let f (n : ℕ) : ℕ × ZMod q := (n/q,n)
    have hmem : Set.MapsTo f (periodicSet S N) (↑(range (N/q+1) ×ˢ S : Finset (ℕ × ZMod q)) : Set _) := by
      intro n hn
      obtain ⟨hn,hs⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hn).le)),hs⟩
    have hinj : Function.Injective f := by
      intro n m he
      have h1 : n/q = m/q := congrArg Prod.fst he
      have h2 : (n : ZMod q).val = (m : ZMod q).val := congrArg (fun u => u.2.val) he
      rw [← down n, h1,h2,down m]
    simpa using Finset.card_le_card_of_injOn f hmem hinj.injOn

theorem periodic_density {q : ℕ} [NeZero q] (S : Finset (ZMod q)) :
    Tendsto (fun N : ℕ => ((periodicSet S N).card : ℝ)/N) atTop (𝓝 (S.card/q : ℝ)) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hrem : Tendsto (fun N : ℕ => ((N%q : ℕ):ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
        Tendsto (fun n : ℕ => (q:ℝ)/n) atTop (𝓝 0))
    gcongr
    exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le
  have hid (n : ℕ) (hn : 0<n) : ((n/q : ℕ):ℝ)/n = (1-((n%q:ℕ):ℝ)/n)/q := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.mod_add_div n q)
    push_cast at h
    field_simp
    linarith
  have hd : Tendsto (fun n : ℕ => ((n/q : ℕ):ℝ)/n) atTop (𝓝 (1/(q:ℝ))) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hrem).div_const (q:ℝ)
    simp only [sub_zero] at h
    exact h.congr' ((eventually_gt_atTop 0).mono fun n hn => (hid n hn).symm)
  have hlo := hd.mul_const (S.card : ℝ)
  have hhi := hlo.add ((tendsto_const_nhds (x := (S.card:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  convert_to Tendsto _ atTop (𝓝 ((1/(q:ℝ))*S.card)) using 2
  · ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (by simpa using hhi)
  · filter_upwards with n
    have h := (periodic_bounds S n).1
    have h' : ((n/q : ℕ):ℝ)*S.card ≤ (periodicSet S n).card := by exact_mod_cast h
    simpa only [div_mul_eq_mul_div] using (div_le_div_of_nonneg_right h' (Nat.cast_nonneg n : (0:ℝ)≤_))
  · filter_upwards with n
    have h := (periodic_bounds S n).2
    have h' : ((periodicSet S n).card:ℝ) ≤ (((n/q:ℕ):ℝ)+1)*S.card := by exact_mod_cast h
    calc
      _ ≤ _ := div_le_div_of_nonneg_right h' (Nat.cast_nonneg n)
      _ = _ := by ring

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.periodic_bounds
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.periodic_density
