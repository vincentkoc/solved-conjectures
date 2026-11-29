import Erdos478OddDivisorSquareSum

/-! # Quadratically many reduced proper fractions in one positive valuation class -/
namespace Erdos478.AnchorQuotients
open Finset
open scoped Classical
noncomputable section

def primitiveSquare (n : ℕ) := ((range n) ×ˢ range n).filter fun z => (2*z.1+1).Coprime (2*z.2+1)

def orderedFractions (n : ℕ) := (primitiveSquare n).filter (fun z => z.1≤z.2)

private def multiples (n k : ℕ) := (range (2*n)).filter fun i => k∣i+1

private theorem divisible_pairs (n j : ℕ) :
    ((((range n) ×ˢ range n).filter (fun z : ℕ × ℕ => (2*j+3)∣2*z.1+1 ∧ (2*j+3)∣2*z.2+1)).card:ℝ)
      ≤(2*(n:ℝ))^2*(1/(2*(j:ℝ)+3)^2) := by
  let k := 2*j+3
  let f (z : ℕ × ℕ) := (2*z.1,2*z.2)
  have inj : Function.Injective f := by
    intro x y eq
    have e : 2*x.1=2*y.1 := congrArg Prod.fst eq
    have e' : 2*x.2=2*y.2 := congrArg Prod.snd eq
    exact Prod.ext (by omega) (by omega)
  have maps (z : ℕ × ℕ) (m : z∈((range n) ×ˢ range n).filter (fun z : ℕ × ℕ => k∣2*z.1+1 ∧ k∣2*z.2+1)) :
      f z∈multiples n k ×ˢ multiples n k := by
    obtain ⟨box,dx,dy⟩ := mem_filter.mp m
    obtain ⟨x,y⟩ := mem_product.mp box
    have xx := mem_range.mp x
    have yy := mem_range.mp y
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by change 2*z.1<2*n;omega),dx⟩,
      mem_filter.mpr ⟨mem_range.mpr (by change 2*z.2<2*n;omega),dy⟩⟩
  have cap := card_le_card_of_injOn f maps inj.injOn
  rw [card_product,show (multiples n k).card=2*n/k from Nat.card_multiples ..] at cap
  have kp : 0<k := by dsimp [k];omega
  have div : ((2*n/k:ℕ):ℝ)≤(2*(n:ℝ))/k := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr kp)).mpr
    exact_mod_cast Nat.div_mul_le_self (2*n) k
  apply (Nat.cast_le.mpr cap).trans
  rw [Nat.cast_mul]
  calc _≤(2*(n:ℝ)/k)^2 := by rw [pow_two];gcongr
       _=_ := by simp only [k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,one_mul,mul_pow,inv_pow]

theorem primitive_square_lower (n : ℕ) : (n:ℝ)^2≤18*(primitiveSquare n).card := by
  let box := (range n) ×ˢ range n
  let bad := box \ primitiveSquare n
  let L (j : ℕ) := box.filter (fun z => (2*j+3)∣2*z.1+1 ∧ (2*j+3)∣2*z.2+1)
  have cover : bad⊆(range n).biUnion L := by
    intro z m
    obtain ⟨inside,out⟩ := mem_sdiff.mp m
    have non : ¬(2*z.1+1).Coprime (2*z.2+1) := fun c => out (mem_filter.mpr ⟨inside,c⟩)
    obtain ⟨p,hp,px,py⟩ := Nat.Prime.not_coprime_iff_dvd.mp non
    have odd : p%2=1 := hp.eq_two_or_odd.resolve_left (fun eq => by subst p;omega)
    have bound := Nat.le_of_dvd (by omega : 0<2*z.1+1) px
    have zlt := mem_range.mp (mem_product.mp inside).1
    have two := hp.two_le
    let j := (p-3)/2
    have key : 2*j+3=p := by dsimp [j];omega
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨inside,key ▸ px,key ▸ py⟩⟩
  have sum : (bad.card:ℝ)≤∑ j∈range n,(2*(n:ℝ))^2*(1/(2*(j:ℝ)+3)^2) := by
    have count := (card_le_card cover).trans card_biUnion_le
    apply (Nat.cast_le.mpr count).trans
    rw [Nat.cast_sum]
    exact sum_le_sum fun j _ => divisible_pairs n j
  rw [←mul_sum] at sum
  have limit := sum.trans (mul_le_mul_of_nonneg_left (odd_square_sum n) (sq_nonneg _))
  have sub : primitiveSquare n⊆box := filter_subset ..
  have eq : bad.card+(primitiveSquare n).card=n^2 := by
    rw [←show box.card=n^2 by simp [box,pow_two]]
    exact card_sdiff_add_card_eq_card sub
  have er : (bad.card:ℝ)+(primitiveSquare n).card=(n:ℝ)^2 := by exact_mod_cast eq
  linarith only [limit,er]

/-- Each pair and its reversal give a single fraction with numerator at most its half-denominator. -/
theorem ordered_fraction_count (n : ℕ) : n^2≤36*(orderedFractions n).card := by
  have cover : primitiveSquare n⊆orderedFractions n ∪ (orderedFractions n).image Prod.swap := by
    rintro ⟨i,j⟩ m
    rcases le_total i j with ij | ji
    · exact mem_union_left _ (mem_filter.mpr ⟨m,ij⟩)
    · obtain ⟨box,red⟩ := mem_filter.mp m
      obtain ⟨hi,hj⟩ := mem_product.mp box
      exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,red.symm⟩,ji⟩,rfl⟩)
  have cap := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have cr : (primitiveSquare n).card≤2*(orderedFractions n).card := by omega
  have u := primitive_square_lower n
  have v : ((primitiveSquare n).card:ℝ)≤2*(orderedFractions n).card := by exact_mod_cast cr
  exact_mod_cast (show (n:ℝ)^2≤36*(orderedFractions n).card by linarith)

#print axioms primitive_square_lower
#print axioms ordered_fraction_count
end
end Erdos478.AnchorQuotients
