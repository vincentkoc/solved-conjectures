import Mathlib

/-! Finite prefixes of the classical ternary digit set with digits zero and
one. Ordinary sums fill the interval, and doubled labels have unique sums. -/
namespace Green33DiagonalLift
open Finset

def digits : ℕ → Finset ℕ
  | 0 => {0}
  | r+1 => (digits r ×ˢ range 2).image fun v => 3*v.1+v.2

theorem digit_succ (r x : ℕ) :
    x ∈ digits (r+1) ↔ ∃ a∈digits r, ∃ i<2, 3*a+i=x := by
  constructor
  · intro h
    obtain ⟨⟨a,i⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp mem).1,i,mem_range.mp (mem_product.mp mem).2,eq⟩
  · rintro ⟨a,ha,i,hi,rfl⟩
    exact mem_image.mpr ⟨(a,i),mem_product.mpr ⟨ha,mem_range.mpr hi⟩,rfl⟩

theorem digit_bound (r : ℕ) : ∀ x∈digits r, 2*x<3^r := by
  induction r with
  | zero => simp [digits]
  | succ r ih =>
    intro x hx
    obtain ⟨a,ha,i,hi,rfl⟩ := (digit_succ ..).mp hx
    have h := ih a ha
    rw [pow_succ]
    omega

theorem digit_card (r : ℕ) : (digits r).card=2^r := by
  induction r with
  | zero => simp [digits]
  | succ r ih =>
    have inj : Set.InjOn (fun v : ℕ × ℕ => 3*v.1+v.2) (digits r ×ˢ range 2 : Finset _) := by
      rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
      have hi := mem_range.mp (mem_product.mp ha).2
      have hj := mem_range.mp (mem_product.mp hb).2
      change 3*a+i=3*b+j at eq
      exact Prod.ext (by omega) (by omega)
    rw [digits,card_image_of_injOn inj,card_product,card_range,ih,pow_succ]

theorem digit_split (r : ℕ) : ∀ x<3^r, ∃ a∈digits r, ∃ b∈digits r, a+b=x := by
  induction r with
  | zero =>
    intro x hx
    have eq : x=0 := by simpa using hx
    exact ⟨0,by simp [digits],0,by simp [digits],by omega⟩
  | succ r ih =>
    intro x hx
    have below : x/3<3^r := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hx)
    obtain ⟨a,ha,b,hb,sum⟩ := ih _ below
    let i := min (x%3) 1
    let j := x%3-i
    have hi : i<2 := by dsimp only [i];omega
    have hj : j<2 := by dsimp only [i,j];omega
    refine ⟨3*a+i,(digit_succ ..).mpr ⟨a,ha,i,hi,rfl⟩,3*b+j,(digit_succ ..).mpr ⟨b,hb,j,hj,rfl⟩,?_⟩
    dsimp only [i,j]
    omega

theorem digit_diagonal (r : ℕ) : ∀ a∈digits r, ∀ b∈digits r, ∀ c∈digits r, a+b=c+c → a=c ∧ b=c := by
  induction r with
  | zero => simp [digits]
  | succ r ih =>
    rintro _ ha _ hb _ hc sum
    obtain ⟨a,haBase,i,hi,rfl⟩ := (digit_succ ..).mp ha
    obtain ⟨b,hbBase,j,hj,rfl⟩ := (digit_succ ..).mp hb
    obtain ⟨c,hcBase,u,hu,rfl⟩ := (digit_succ ..).mp hc
    obtain ⟨rfl,rfl⟩ := ih a haBase b hbBase c hcBase (by omega)
    constructor <;> omega

#print axioms digit_bound
#print axioms digit_card
#print axioms digit_split
#print axioms digit_diagonal
end Green33DiagonalLift
