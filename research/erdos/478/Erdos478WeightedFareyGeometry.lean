import Erdos478DisjointFareyWindows
import Erdos478DenseReducedFractions

/-! # Separation and a quadratic lower bound for complete Farey windows -/
namespace Erdos478.WeightedOverlaps
open Finset Real AnchorQuotients RisingOverlaps
open scoped Classical
noncomputable section

theorem separated_powers {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (limit : 2*a+b≤1/2) {p : ℕ} (big : 4≤p) :
    let Q := powerWindow a p
    let H := powerWindow b p
    Q<p ∧ Q*H<p ∧ Q^2*(H+1)≤p := by
  have pos : 0<(p:ℝ) := Nat.cast_pos.mpr (by omega)
  have one : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
  have fa : (powerWindow a p:ℝ)≤(p:ℝ)^a := Nat.floor_le (rpow_nonneg pos.le _)
  have fb : (powerWindow b p:ℝ)≤(p:ℝ)^b := Nat.floor_le (rpow_nonneg pos.le _)
  have hb' := Real.one_le_rpow one hb
  have extra : (powerWindow b p:ℝ)+1≤2*(p:ℝ)^b := by linarith
  have bound := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) fa 2) extra (by positivity) (by positivity)
  have root := (rpow_le_rpow_of_exponent_le one limit).trans_eq (sqrt_eq_rpow _).symm
  have eq : ((p:ℝ)^a)^2*(2*(p:ℝ)^b)=2*(p:ℝ)^(2*a+b) := by
    rw [rpow_add pos,show 2*a=a*(2:ℝ) by ring,rpow_mul pos.le,rpow_two];ring
  rw [eq] at bound
  have big' : (4:ℝ)≤p := by exact_mod_cast big
  have two : (2:ℝ)≤sqrt p := (Real.le_sqrt (by norm_num) pos.le).mpr (by linarith)
  have room : (powerWindow a p)^2*(powerWindow b p+1)≤p := by
    exact_mod_cast (show (powerWindow a p:ℝ)^2*((powerWindow b p:ℝ)+1)≤p by
      nlinarith only [bound,root,Real.sq_sqrt pos.le,mul_nonneg (sqrt_nonneg (p:ℝ)) (sub_nonneg.mpr two)])
  have qpos : 1≤powerWindow a p := Nat.le_floor (by simpa using Real.one_le_rpow one ha)
  have hpos : 1≤powerWindow b p := Nat.le_floor (by simpa using hb')
  have sq : powerWindow a p≤(powerWindow a p)^2 := by nlinarith only [qpos,Nat.mul_le_mul_left (powerWindow a p) qpos]
  have weaker := (Nat.mul_le_mul_right (powerWindow b p+1) sq).trans room
  have qh := Nat.mul_le_mul_left (powerWindow a p) hpos
  rw [Nat.mul_add_one] at weaker
  exact ⟨by omega,by omega,room⟩

/-- The reduced odd pairs used in the half-denominator family inject into the full Farey set. -/
theorem farey_quadratic (Q : ℕ) : (Q/4)^2≤36*(farey Q).card := by
  let F (z : ℕ × ℕ) : Σ _ : ℕ,ℕ := ⟨2*(2*z.2+1),2*z.1+1⟩
  have maps (z : ℕ × ℕ) (mz : z∈orderedFractions (Q/4)) : F z∈farey Q := by
    obtain ⟨m,ij⟩ := mem_filter.mp mz
    obtain ⟨box,red⟩ := mem_filter.mp m
    have j := mem_range.mp (mem_product.mp box).2
    have odd : (2*z.1+1).Coprime 2 := Nat.coprime_two_right.mpr (by simp)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨by change 2≤2*(2*z.2+1);omega,
      by change 2*(2*z.2+1)≤Q;omega⟩,mem_filter.mpr ⟨mem_range.mpr (by change 2*z.1+1<2*(2*z.2+1);omega),
      (odd.mul_right red).symm⟩⟩
  have inj : Function.Injective F := by
    intro z t eq
    have fst : 2*(2*z.2+1)=2*(2*t.2+1) := congrArg Sigma.fst eq
    have snd : 2*z.1+1=2*t.1+1 := congrArg (fun u : Σ _ : ℕ,ℕ => u.2) eq
    exact Prod.ext (by omega) (by omega)
  exact (ordered_fraction_count _).trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn F maps inj.injOn))

#print axioms separated_powers
#print axioms farey_quadratic
end
end Erdos478.WeightedOverlaps
