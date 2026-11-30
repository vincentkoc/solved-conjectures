import Green51SidonForcedLabels

/-! # Counting the doubles of Sidon subsets -/

open scoped Pointwise

open Finset
namespace Green51SidonThinning
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]

theorem subset_unique {A S : Finset G} (h : unique_pairs S) (sub : A⊆S) : unique_pairs A :=
  fun a ha b hb c hc d hd => h a (sub ha) b (sub hb) c (sub hc) d (sub hd)

theorem pair_image_size {A : Finset G} (unique : unique_pairs A) : A.card.choose 2≤(A+A).card := by
  classical
  let f (T : Finset G) := ∑ x∈T,x
  have pair {T : Finset G} (h : T∈A.powersetCard 2) : ∃ a∈A,∃ b∈A,a≠b ∧ T={a,b} := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp sz
    exact ⟨a,sub (by simp),b,sub (by simp),ab,rfl⟩
  have inj : Set.InjOn f (↑(A.powersetCard 2):Set _) := by
    intro T hT U hU eq
    obtain ⟨a,ha,b,hb,ab,rfl⟩ := pair hT
    obtain ⟨c,hc,d,hd,cd,rfl⟩ := pair hU
    have sums : a+b=c+d := by simpa [f,ab,cd] using eq
    rcases unique a ha b hb c hc d hd ab sums with rfl|rfl
    · have := add_left_cancel sums
      simp [this]
    · rw [add_comm c a] at sums
      have := add_left_cancel sums
      simp [this,Finset.pair_comm]
  have incl : (A.powersetCard 2).image f⊆A+A := by
    intro z hz
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hz
    obtain ⟨a,ha,b,hb,ne,rfl⟩ := pair hT
    simpa [f,ne] using add_mem_add ha hb
  simpa [card_image_iff.mpr inj] using card_le_card incl

theorem density_floor {A : Finset G} {m : ℕ} (unique : unique_pairs A)
    (hm : 1≤ m) (size : A.card=2^m) : 2^(2*m) ≤ 4*(A+A).card := by
  have low := pair_image_size unique
  rw [size,Nat.choose_two_right] at low
  let v := 2^(m-1)
  have pv : 0<v := by dsimp [v];positivity
  have even : 2^m=2*v := by
    dsimp [v]
    conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
    ring
  rw [even,show 2*v*(2*v-1)=v*(2*v-1)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)] at low
  have pay : v≤2*v-1 := by omega
  rw [two_mul,pow_add,even]
  nlinarith only [low,Nat.mul_le_mul_left v pay]

end Green51SidonThinning

#print axioms Green51SidonThinning.subset_unique
#print axioms Green51SidonThinning.pair_image_size
#print axioms Green51SidonThinning.density_floor
