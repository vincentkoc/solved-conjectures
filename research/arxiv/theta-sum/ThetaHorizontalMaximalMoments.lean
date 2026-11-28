import ThetaHorizontalHighMoments
import ThetaHorizontalThinClasses

/-! Uniform prefix and multiplier counting with a moment of arbitrary even order. -/
namespace Arxiv.«2501.03234».ThetaHorizontalMaximalMoments
open Finset ThetaHorizontalHighMoments ThetaReciprocalTupleEnergy ThetaHorizontalLiftEnergy
open ThetaHorizontalFourthMoment ThetaHorizontalCollisions ThetaHorizontalBlockMoment ThetaHorizontalUnitWave
open ThetaHorizontalGridExceptions ThetaAdditiveReciprocity
noncomputable section

theorem lifts {L j D k : ℕ} (hL : 0<L) (hD : 0<D) {x : Fin k → ℕ}
    (hx : ∀ i,D<x i) (hd : ∀ i,4*x i∣L) : raw L j x/L<k*j/D+1 := by
  apply Nat.lt_succ_of_le
  apply (Nat.le_div_iff_mul_le hD).mpr
  apply Nat.le_of_mul_le_mul_right (c:=L) _ hL
  have hf (i : Fin k) : freq L j (x i)*D≤j*L :=
    (Nat.mul_le_mul_left _ (show D≤4*x i by have := hx i;omega)).trans_eq (ThetaHorizontalCollisions.clear (hd i))
  calc
    _ = (raw L j x/L*L)*D := by ring
    _ ≤ raw L j x*D := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = ∑ i,freq L j (x i)*D := by rw [raw,sum_mul]
    _ ≤ ∑ _i : Fin k,j*L := sum_le_sum (fun i _ => hf i)
    _ = _ := by simp [mul_assoc]

theorem units {L j D R : ℕ} [NeZero L] (k : ℕ) (hj : 0<j) (hD : 0<D)
    (s : Finset ℕ) (hs : s⊆Ioc D R) (hd : ∀ d∈s,4*d∣L) :
    (∑ u : (ZMod L)ˣ,‖wave s j (parameter u)‖^(2*k))≤
      (L:ℝ)*(k*j/D+1:ℕ)*(divisorMax (R^k)^(2*k)*R^k:ℕ) := by
  have hsub : (∑ u : (ZMod L)ˣ,‖wave s j (parameter u)‖^(2*k))≤∑ t : ZMod L,‖wave s j t‖^(2*k) := by
    rw [←sum_image (f:=fun t : ZMod L => ‖wave s j t‖^(2*k)) (g:=parameter) injective.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
  apply hsub.trans
  apply (moment (s:=s) (k:=k) (L:=L) (j:=j) (K:=k*j/D+1) ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (energy (L:=L) (k:=k) hj (fun d h => mem_Ioc.mpr
      ⟨hD.trans (mem_Ioc.mp (hs h)).1,(mem_Ioc.mp (hs h)).2⟩) hd)
  · intro x hx
    exact lifts (NeZero.pos _) hD (fun i => (mem_Ioc.mp (hs (Fintype.mem_piFinset.mp hx i))).1)
      (fun i => hd _ (Fintype.mem_piFinset.mp hx i))

theorem finite {L D R J : ℕ} [NeZero L] (k : ℕ) (hD : 0<D) (hd : ∀ d∈Ioc 0 R,4*d∣L)
    {T : ℝ} (hT : 0≤T) :
    ((exceptional L D R J T).card:ℝ)*T^(2*k) ≤ ((R/D+1:ℕ):ℝ)*J*
      ((L:ℝ)*(k*J/D+1:ℕ)*(divisorMax (R^k)^(2*k)*R^k:ℕ)) := by
  let g := range (R/D+1) ×ˢ Icc 1 J
  have sub : exceptional L D R J T ⊆ g.biUnion (fun a => site L D a T) := by
    classical
    intro u hu
    obtain ⟨N,hN,j,hj,hJ,hs⟩ := (mem_filter.mp hu).2
    have h := ThetaHorizontalPrefixGrid.round hD (mem_Icc.mp hN).1 (fun d h =>
      hd (d+1) (mem_Ioc.mpr ⟨by omega,by have := mem_range.mp h;have := (mem_Icc.mp hN).2;omega⟩)) u j
    refine mem_biUnion.mpr ⟨(N/D,j.natAbs),mem_product.mpr ⟨mem_range.mpr ?_,mem_Icc.mpr ⟨?_,hJ⟩⟩,?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hN).2)
    · exact Int.natAbs_pos.mpr hj
    · exact mem_filter.mpr ⟨mem_univ _,by dsimp;linarith⟩
  have hcount : (exceptional L D R J T).card≤∑ a∈g,(site L D a T).card :=
    (card_le_card sub).trans card_biUnion_le
  have site_bound (a : ℕ×ℕ) (ha : a∈g) :
      ((site L D a T).card:ℝ)*T^(2*k)≤(L:ℝ)*(k*J/D+1:ℕ)*(divisorMax (R^k)^(2*k)*R^k:ℕ) := by
    classical
    obtain ⟨hm,hj⟩ := mem_product.mp ha
    have hi : a.1*D≤R := (Nat.mul_le_mul_right D (Nat.le_of_lt_succ (mem_range.mp hm))).trans (Nat.div_mul_le_self ..)
    let s := Ioc D (a.1*D)
    have hs : s⊆Ioc D R := fun d h => mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hi⟩
    calc
      _ = ∑ _u∈site L D a T,T^(2*k) := by simp
      _ ≤ ∑ u∈site L D a T,‖wave s a.2 (parameter u)‖^(2*k) :=
        sum_le_sum (fun u h => pow_le_pow_left₀ hT (mem_filter.mp h).2.le _)
      _ ≤ ∑ u : (ZMod L)ˣ,‖wave s a.2 (parameter u)‖^(2*k) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
      _ ≤ _ := (units k (mem_Icc.mp hj).1 hD s hs (fun d h => hd d (mem_Ioc.mpr
        ⟨hD.trans (mem_Ioc.mp h).1,(mem_Ioc.mp (hs h)).2⟩))).trans (by
          gcongr
          exact (mem_Icc.mp hj).2)
  calc
    _ ≤ (∑ a∈g,((site L D a T).card:ℝ))*T^(2*k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcount
    _ = ∑ a∈g,((site L D a T).card:ℝ)*T^(2*k) := sum_mul ..
    _ ≤ _ := (sum_le_sum site_bound).trans_eq (by simp [g])

#print axioms units
#print axioms finite
end
end Arxiv.«2501.03234».ThetaHorizontalMaximalMoments
