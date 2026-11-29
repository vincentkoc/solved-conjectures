import Erdos478PhaseProgressionSamples

/-! # Two full residue classes compared through a common sample of factorial indices -/
namespace Erdos478.SpacedPhases
open Finset Real WeightedInformation SampleEntropy
noncomputable section

/-- Every offset up to one whole period fits in the same window on these starts. -/
theorem period_hits {b h m a j : ℕ} (ha : a<m) (hj : j≤m) {n : ℕ}
    (hn : n∈progression (b+a) m (h/m-1)) :
    n+j∈part (Ico b (b+h)) (fun x => x%m) ((b+a+j)%m) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  have lt := mem_range.mp hi
  have hi2 : i+2≤h/m := by omega
  have fit := (Nat.mul_le_mul_right m hi2).trans (Nat.div_mul_le_self h m)
  rw [Nat.add_mul,two_mul] at fit
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  change (b+a+i*m+j)%m=(b+a+j)%m
  rw [show b+a+i*m+j=(b+a+j)+i*m by omega,Nat.add_mul_mod_self_right]

/-- The entropy cost is multiplicative in the actual number of missing boundary points. -/
theorem sample_bound {X Y : Type*} [DecidableEq Y] {S I : Finset X} (f : X → Y)
    (sub : S⊆I) (pos : 0<S.card) {k : ℕ} (cap : I.card≤k) :
    S.card*entropy S f≤(k:ℝ)*entropy I f := by
  have sp : (0:ℝ)<S.card := by exact_mod_cast pos
  have ip : (0:ℝ)<I.card := by exact_mod_cast pos.trans_le (card_le_card sub)
  have nonneg : 0≤totalInfo I f/I.card := div_nonneg (totalInfo_nonneg ..) ip.le
  change (S.card:ℝ)*(totalInfo S f/S.card)≤(k:ℝ)*(totalInfo I f/I.card)
  calc
    _ = totalInfo S f := by field_simp
    _ ≤ totalInfo I f := totalInfo_mono sub f
    _ = (I.card:ℝ)*(totalInfo I f/I.card) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) nonneg

/-- Count-weighted entropy on the shifted common progression compared with the full class. -/
theorem period_entropy {Y : Type*} [DecidableEq Y] (f : ℕ → Y) {b h m a j : ℕ}
    (hm : 0 < m) (ha : a<m) (hj : j≤m) (big : 2≤h/m) :
    let k := h/m-1
    let J := progression (b+a) m k
    let I := part (Ico b (b+h)) (fun x => x%m) ((b+a+j)%m)
    (k:ℝ)*entropy J (fun n => f (n+j))≤(k+2:ℕ)*entropy I f := by
  let k := h/m-1
  let J := progression (b+a) m k
  let shift (n : ℕ) := n+j
  let S := J.image shift
  have inj : Function.Injective shift := fun _ _ e => Nat.add_right_cancel e
  have count : S.card=k := (card_image_of_injective J inj).trans (progression_card _ _ hm)
  let I := part (Ico b (b+h)) (fun x => x%m) ((b+a+j)%m)
  have sub : S⊆I := by
    rintro _ hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact period_hits ha hj hn
  have cap : I.card≤k+2 := (phase_class_card ..).trans (by dsimp [k];omega)
  have key := sample_bound f sub (by rw [count];dsimp [k];omega) cap
  have eq : entropy S f=entropy J (fun n => f (n+j)) := by
    change totalInfo S f/S.card=totalInfo J (fun n => f (n+j))/J.card
    rw [show S=J.image shift from rfl,totalInfo_image J shift inj,card_image_of_injective _ inj]
  rw [count,eq] at key
  exact key

#print axioms period_hits
#print axioms sample_bound
#print axioms period_entropy
end
end Erdos478.SpacedPhases
