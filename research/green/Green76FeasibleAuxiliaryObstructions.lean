import Green76BalancedRectangleSeeds
import Green76RectangleNetRemainders

/-! At every size there are feasible half-size weak-net instances. For large
sizes, every half-size weak net on these very inputs uses linearly many
points outside the input. -/

namespace Green76FeasibleAuxiliaryObstructions

open Finset Green76 Green76TranslatedRectangleNets Green76DiagonalNetSums
  Green76LinearAuxiliarySites Green76BalancedRectangleSeeds

theorem copies {k b : ℕ} (hb : 2 ≤ b) (seed : Block k b (2*b) (b+1) (b-1)) (t : ℕ) :
    0 < t → Block k b (t*(2*b)) (t*(b+1)) (t*b-1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro _
    rcases t.eq_zero_or_pos with rfl|pos
    · simpa using seed
    · have h := combine (ih pos) seed
      have mulpos : 0 < t*b := Nat.mul_pos pos (by omega)
      simpa only [Nat.succ_mul,show t*b+b-1=(t*b-1)+(b-1)+1 by omega] using h

theorem fill {k b : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ b) (seed : Block k b (2*b) (b+1) (b-1))
    (n : ℕ) : Block k b n (n/(2*b)*(b+1)) (n/2) := by
  let t := n/(2*b)
  let r := n%(2*b)
  have total : t*(2*b)+r=n := by dsimp [t,r]; rw [Nat.mul_comm,Nat.div_add_mod]
  rcases t.eq_zero_or_pos with zero|pos
  · change Block k b n (t*(b+1)) (n/2)
    rw [zero,Nat.zero_mul]
    exact Green76RectangleNetRemainders.chain hk b n
  · have h := combine (copies hb seed t pos) (Green76RectangleNetRemainders.chain hk b r)
    have mulpos := Nat.mul_pos pos (show 0 < b by omega)
    have e : t*(2*b)=2*(t*b) := by ring
    have upper : t*b-1+r/2+1 = n/2 := by omega
    simpa only [Nat.add_zero,upper,total,t] using h

/-- The same configuration both admits a half-size weak net and forces
the displayed finite inequality for every possible weak net. -/
theorem feasible (noStrong : StrongObstruction) {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ n, ∃ A : Finset Point, A.card=n ∧
      (∃ Y : Finset Point, Y.card ≤ n/2 ∧ HitsRichRectangles k A Y) ∧
      ∀ B : Finset Point, HitsRichRectangles k A B →
        (n/(2*b)*(b+1) ≤ B.card + b*(B \ A).card) ∧
        (4*(2*b)*(2*b+1) ≤ n → 2*B.card ≤ n+n/(8*b) → n ≤ 8*b*b*(B \ A).card) := by
  obtain ⟨b,hb,seed⟩ := balanced noStrong hk
  refine ⟨b,hb,?_⟩
  intro n
  obtain ⟨A,size,forced,feas⟩ := fill hk hb seed n
  refine ⟨A,size,feas,?_⟩
  intro B hit
  have finite := forced B hit
  refine ⟨finite,?_⟩
  have exactHalf : (2*b)/2=b := by omega
  have eq : 4*(2*b)=8*b := by ring
  have lb := linear_cost (n := n) (m := 2*b) (b := B.card) (e := (B \ A).card)
    (by omega) (by simpa only [exactHalf,cost] using finite)
  simpa only [exactHalf,eq] using lb

/-- At threshold two the four-ray seed gives an explicit coefficient without
any external extremal input. -/
theorem threshold_two (n : ℕ) :
    ∃ A : Finset Point, A.card=n ∧
      (∃ Y : Finset Point, Y.card ≤ n/2 ∧ HitsRichRectangles 2 A Y) ∧
      ∀ B : Finset Point, HitsRichRectangles 2 A B →
        n/4*3 ≤ B.card + 2*(B \ A).card := by
  have seed : Block 2 2 4 3 1 :=
    Green76FourRayNetGap.block (s := 1) (by decide) (by decide) (by decide)
  obtain ⟨A,size,low,ok⟩ := fill (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) seed n
  exact ⟨A,size,ok,low⟩

/-- At richness one every single input point must belong to the net. -/
theorem singleton_threshold {A B : Finset Point} (hit : HitsRichRectangles 1 A B) : A ⊆ B := by
  classical
  intro x hx
  have inside : x ∈ A.filter (fun z => z ∈ Set.Icc x x) := mem_filter.mpr ⟨hx,le_rfl,le_rfl⟩
  obtain ⟨p,hp,lo,hi⟩ := hit x x (card_pos.mpr ⟨x,inside⟩)
  exact (le_antisymm hi lo) ▸ hp

end Green76FeasibleAuxiliaryObstructions

#print axioms Green76FeasibleAuxiliaryObstructions.copies
#print axioms Green76FeasibleAuxiliaryObstructions.fill
#print axioms Green76FeasibleAuxiliaryObstructions.feasible
#print axioms Green76FeasibleAuxiliaryObstructions.singleton_threshold
#print axioms Green76FeasibleAuxiliaryObstructions.threshold_two
