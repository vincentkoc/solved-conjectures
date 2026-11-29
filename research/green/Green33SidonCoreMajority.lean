import Green33SidonCoreHalf

/-! Finite cost of retaining a Sidon majority, and balance when a critical
basis is covered by two Sidon sets. -/
namespace Green33SidonCore
open Finset Filter
open scoped Pointwise Topology

/-- The first parenthesis on the right is twice the ordinary unordered-pair
excess. A Sidon majority requires a linear combination of excess and holes. -/
theorem majority_cost {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A I : Finset G) (si : IsSidon (I : Set G)) (inside : I⊆A) (big : 3≤A.card)
    (majority : (A\I).card<I.card) :
    A.card ≤ 1+3*(A.card^2+A.card-2*(A+A).card)+2*(univ\(A+A)).card := by
  have ne : I.Nonempty := card_pos.mp (by omega)
  have fin := finite_holes A I si ne inside
  have size := card_sdiff_add_card_eq_card inside
  have full := card_sdiff_add_card_eq_card (subset_univ (A+A))
  rw [card_univ] at full
  have waste := Nat.sub_add_cancel (Green33SidonLayerRepairs.sum_upper A)
  have product : 0≤((A.card:ℤ)-2*(A\I).card-1)*(A.card+2*((A\I).card:ℤ)-3) :=
    mul_nonneg (by omega) (by omega)
  zify at fin full size waste ⊢
  nlinarith only [fin,full,size,waste,product]

/-- If two Sidon subsets together cover a critical almost-basis, both occupy
half its labels in the limit and their intersection has negligible size. -/
theorem two_piece_balance {N : ℕ→ℕ+} (grow : Tendsto (fun i => (N i:ℕ)) atTop atTop)
    (A : ∀ i,Finset (ZMod (N i)))
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt ((N i:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((N i:ℕ):ℝ)) atTop (𝓝 0))
    {ε : ℝ} (ep : 0<ε) : ∀ᶠ i in atTop,∀ I J : Finset (ZMod (N i)),
      I∪J=A i → IsSidon (I : Set (ZMod (N i))) → IsSidon (J : Set (ZMod (N i))) →
      |(I.card:ℝ)-(A i).card/2|≤ε*(A i).card ∧ |(J.card:ℝ)-(A i).card/2|≤ε*(A i).card ∧
        ((I∩J).card:ℝ)≤2*ε*(A i).card := by
  filter_upwards [critical_half grow A size cover ep] with i all I J eq si sj
  have hi := all I (eq ▸ subset_union_left) si
  have hj := all J (eq ▸ subset_union_right) sj
  have count := card_union_add_card_inter I J
  rw [eq] at count
  have cast : ((A i).card:ℝ)+((I∩J).card:ℝ)=I.card+J.card := by exact_mod_cast count
  have pos : (0:ℝ)≤(I∩J).card := by positivity
  rw [abs_le,abs_le]
  constructor
  · constructor <;> linarith
  · constructor
    · constructor <;> linarith
    · linarith

#print axioms majority_cost
#print axioms two_piece_balance
end Green33SidonCore
