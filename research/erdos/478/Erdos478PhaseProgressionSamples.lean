import Erdos478PhaseClassCounts

/-! # A common progression of starts inside three neighboring window classes -/
namespace Erdos478.WeightedInformation
open Finset Real SampleEntropy
noncomputable section

def progression (b m k : ℕ) := (range k).image (fun i => b+i*m)

theorem progression_card (b k : ℕ) {m : ℕ} (hm : 0 < m) : (progression b m k).card=k := by
  have inj : Function.Injective (fun i : ℕ => b+i*m) := by
    intro x y eq
    exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel eq)
  simp only [progression,card_image_of_injective _ inj,card_range]

theorem quotient_real_bounds {h m : ℕ} (hh : 2≤h) (hm : 0 < m) :
    let k := (h-2)/m
    (k:ℝ)≤(h:ℝ)/m ∧ (h:ℝ)/m≤k+3 := by
  let k := (h-2)/m
  have cm : (0:ℝ) < m := by exact_mod_cast hm
  have dec := Nat.mod_add_div (h-2) m
  have rm := Nat.mod_lt (h-2) hm
  have nat : h≤k*m+3*m := by dsimp [k];rw [Nat.mul_comm m] at dec;omega
  constructor
  · calc (((h-2)/m:ℕ):ℝ)≤((h-2:ℕ):ℝ)/m := Nat.cast_div_le
         _ ≤ _ := by gcongr;exact Nat.sub_le ..
  · apply (div_le_iff₀ cm).mpr
    rw [add_mul]
    exact_mod_cast nat

theorem progression_hits {b h m a j : ℕ} (ha : a < m) (small : j≤2) {n : ℕ}
    (hn : n∈progression (b+a) m ((h-2)/m)) :
    n+j∈part (Ico b (b+h)) (fun x => x % m) ((b+a+j)%m) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  have lt := mem_range.mp hi
  have bound := Nat.mul_le_mul_right m lt
  have fit := Nat.div_mul_le_self (h-2) m
  change (i+1)*m≤_ at bound
  rw [Nat.add_mul,one_mul] at bound
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  change (b+a+i*m+j)%m=(b+a+j)%m
  rw [show b+a+i*m+j=(b+a+j)+i*m by omega,Nat.add_mul_mod_self_right]

theorem totalInfo_image {X X' Y : Type*} [DecidableEq X'] [DecidableEq Y] (J : Finset X)
    (e : X → X') (he : Function.Injective e) (f : X' → Y) :
    totalInfo (J.image e) f=totalInfo J (fun x => f (e x)) := by
  unfold totalInfo
  rw [sum_image (fun _ _ _ _ eq => he eq)]
  apply sum_congr rfl
  intro _ _
  simp only [information,freq,filter_image,card_image_of_injective _ he]

theorem sample_within_four {X Y : Type*} [DecidableEq Y] {J I : Finset X} (f : X → Y)
    (sub : J⊆I) (big : 4≤J.card) (cap : I.card≤J.card+4) :
    entropy J f≤entropy I f+8 := by
  have jp : (0:ℝ)<J.card := by exact_mod_cast (by omega : 0<J.card)
  have hi : I.Nonempty := (card_pos.mp (by omega : 0<J.card)).mono sub
  have ip : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hi
  have a := (uniform I hi).entropy_le_source f
  rw [uniform_entropy,uniform_source] at a
  have e : totalInfo I f/I.card≤I.card := a.trans (by linarith only [log_le_sub_one_of_pos ip])
  have eq : I.card*(totalInfo I f/I.card)=totalInfo I f := by field_simp
  have pos : 0≤totalInfo I f/I.card := div_nonneg (totalInfo_nonneg ..) ip.le
  have c : (I.card:ℝ)≤J.card+4 := by exact_mod_cast cap
  have large : (4:ℝ)≤J.card := by exact_mod_cast big
  have prod := mul_le_mul_of_nonneg_right c pos
  have bd := totalInfo_mono sub f
  change totalInfo J f/J.card≤totalInfo I f/I.card+8
  apply (div_le_iff₀ jp).mpr
  rw [eq] at prod
  linarith only [bd,prod,e,c,large]

#print axioms progression_hits
#print axioms sample_within_four
end
end Erdos478.WeightedInformation
