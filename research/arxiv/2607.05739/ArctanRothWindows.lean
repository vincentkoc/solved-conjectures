import Mathlib

/-! Bounded windows in a set with no recurring fixed-step three-term progression. -/
noncomputable section
open scoped Classical Topology
open Finset Filter Asymptotics
namespace Arxiv.«2607.05739».PhaseDeterminant

def prefixCount (S : Set ℕ) (N : ℕ) := ((range N).filter (·∈S)).card

theorem bounded_windows {S : Set ℕ}
    (no : ∀ d : ℕ,0<d → ∀ᶠ j in atTop,¬(j∈S ∧ j+d∈S ∧ j+2*d∈S)) (K : ℕ) :
    ∃ J : ℕ,∀ a≥J,((Ico a (a+K)).filter (·∈S)).card ≤ rothNumberNat K := by
  have all : ∀ᶠ j in atTop,∀ d∈Icc 1 K,¬(j∈S ∧ j+d∈S ∧ j+2*d∈S) :=
    (eventually_all_finset _).mpr (fun d hd => no d (mem_Icc.mp hd).1)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp all
  refine ⟨J,fun a ha => ?_⟩
  let W := (Ico a (a+K)).filter (·∈S)
  have free : ThreeAPFree (W : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz he
    have mem (w : ℕ) (hw : w∈W) : (a≤w ∧ w<a+K) ∧ w∈S := by simpa [W] using hw
    obtain ⟨bx,sx⟩ := mem _ hx
    obtain ⟨by',sy⟩ := mem _ hy
    obtain ⟨bz,sz⟩ := mem _ hz
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · let d := y-x
      have d' : d∈Icc 1 K := mem_Icc.mpr ⟨by dsimp [d];omega,by dsimp [d];omega⟩
      exact hJ x (by omega) d d' ⟨sx,by simpa [show x+d=y by dsimp [d];omega] using sy,
        by simpa [show x+2*d=z by dsimp [d];omega] using sz⟩
    · let d := y-z
      have d' : d∈Icc 1 K := mem_Icc.mpr ⟨by dsimp [d];omega,by dsimp [d];omega⟩
      exact hJ z (by omega) d d' ⟨sz,by simpa [show z+d=y by dsimp [d];omega] using sy,
        by simpa [show z+2*d=x by dsimp [d];omega] using sx⟩
  have b := free.le_addRothNumber (filter_subset (·∈S) (Ico a (a+K)))
  simpa [addRothNumber_Ico,W] using b

theorem prefixCount_mono (S : Set ℕ) : Monotone (prefixCount S) :=
  fun _ _ h => card_le_card (filter_subset_filter _ (range_mono h))

theorem count_blocks (S : Set ℕ) (J K R : ℕ) (bound : ∀ a≥J,((Ico a (a+K)).filter (·∈S)).card≤R)
    (q : ℕ) : prefixCount S (J+q*K)≤J+q*R := by
  induction q with
  | zero => simpa [prefixCount] using (card_filter_le (s:=range J) (p:=(·∈S)))
  | succ q ih =>
    let a := J+q*K
    have inc : prefixCount S (a+K)≤prefixCount S a+R := by
      have union : range (a+K)=range a ∪ Ico a (a+K) := by ext j;simp;omega
      unfold prefixCount
      rw [union,filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (bound a (by dsimp [a];omega)) _)
    rw [Nat.succ_mul,Nat.succ_mul]
    simpa only [a,Nat.add_assoc] using inc.trans (Nat.add_le_add_right ih R)

theorem zero_density {S : Set ℕ}
    (no : ∀ d : ℕ,0<d → ∀ᶠ j in atTop,¬(j∈S ∧ j+d∈S ∧ j+2*d∈S)) :
    (fun N : ℕ => (prefixCount S N : ℝ)) =o[atTop] (fun N : ℕ => (N:ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  -- A fixed window has at most its Roth number of hits beyond a finite prefix.
  have small := rothNumberNat_isLittleO_id.bound (show 0<ε/2 by linarith)
  obtain ⟨K,hsmall,kpos⟩ := (small.and (eventually_gt_atTop (0:ℕ))).exists
  simp only [Real.norm_natCast] at hsmall
  obtain ⟨J,hJ⟩ := bounded_windows no K
  let R := rothNumberNat K
  have cutoff := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((J+R:ℕ)/(ε/2))
  filter_upwards [cutoff] with N hn
  simp only [Real.norm_natCast]
  have q := N/K
  have cap : N≤J+(N/K+1)*K := by
    have := Nat.mod_lt N kpos
    have := Nat.div_add_mod N K
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/K)]
    omega
  have count := ((prefixCount_mono S) cap).trans (count_blocks S J K R hJ (N/K+1))
  have c : (prefixCount S N:ℝ) ≤ (J:ℝ)+(((N/K:ℕ):ℝ)+1)*R := by exact_mod_cast count
  have qn : (((N/K:ℕ):ℝ)*(K:ℝ))≤(N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N K
  have rest : ((J:ℝ)+R)≤(N:ℝ)*(ε/2) := by
    rw [←div_le_iff₀ (show 0<ε/2 by linarith)]
    simpa using hn
  have rle : (R:ℝ)≤ε/2*(K:ℝ) := hsmall
  nlinarith only [c,rest,mul_le_mul_of_nonneg_left rle (Nat.cast_nonneg (N/K)),
    mul_le_mul_of_nonneg_left qn (show 0≤ε/2 by linarith)]

end Arxiv.«2607.05739».PhaseDeterminant
end

#print axioms Arxiv.«2607.05739».PhaseDeterminant.bounded_windows
#print axioms Arxiv.«2607.05739».PhaseDeterminant.prefixCount_mono
#print axioms Arxiv.«2607.05739».PhaseDeterminant.count_blocks
#print axioms Arxiv.«2607.05739».PhaseDeterminant.zero_density
