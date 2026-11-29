import Green51TwoWordCosts

/-! # A two-layer bound for arbitrary binary vertex labels -/

namespace Green51TwoLayerWords
open Finset
open scoped Classical
variable {X I:Type*} [Fintype X] [Fintype I]

theorem mixed_plotkin (eight:Fintype.card X=8) (f g:X → I → ZMod 2) (t a:ℕ)
    (off:∀ x y,x≠y → (univ.filter (fun i => f x i=g y i)).card≤t)
    (onDiag:∀ x,(univ.filter (fun i => f x i≠g x i)).card≤a) :
    3*Fintype.card I≤7*t+3*a := by
  classical
  let S (x y:X) := (univ.filter (fun i => f x i=g y i)).card
  let D (x:X) := (univ.filter (fun i => f x i≠g x i)).card
  have diag (x:X) : S x x+D x=Fintype.card I := by
    simpa [S,D] using card_filter_add_card_filter_not (s:=(univ:Finset I)) (fun i => f x i=g x i)
  let A (i:I) := ∑ x:X,∑ y:X,if f x i=g y i then (1:ℕ) else 0
  let M (i:I) := (univ.filter (fun x:X => f x i≠g x i)).card
  have lower : (∑ _i:I,32)≤∑ i:I,(A i+4*M i) :=
    sum_le_sum (fun i _ => cross_count eight (fun x => f x i) (fun x => g x i))
  have swapA : (∑ i,A i)=∑ x,∑ y,S x y := by
    unfold A
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => by simp [S])
  have swapM : (∑ i,M i)=∑ x,D x := by
    have term (i) : M i=∑ x:X,if f x i≠g x i then (1:ℕ) else 0 := by rw [←sum_filter];simp [M]
    simp_rw [term]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => by rw [←sum_filter];simp [D])
  have localUpper (x:X) : (∑ y,S x y)+4*D x≤Fintype.card I+7*t+3*a := by
    rw [←add_sum_erase _ _ (mem_univ x)]
    have b : (∑ y∈univ.erase x,S x y)≤∑ _y∈(univ.erase x:Finset X),t :=
      sum_le_sum (fun y hy => off x y (Ne.symm (mem_erase.mp hy).1))
    have right : (∑ _y∈(univ.erase x:Finset X),t)=7*t := by
      simp [card_erase_of_mem (mem_univ x),eight]
    have d := diag x
    have l : D x≤a := onDiag x
    omega
  have upper := sum_le_sum (s:=(univ:Finset X)) (fun x _ => localUpper x)
  rw [sum_add_distrib,←mul_sum,swapA,swapM] at lower
  rw [sum_add_distrib,←mul_sum] at upper
  simp only [sum_const,card_univ,nsmul_eq_mul,eight] at upper lower
  have lo : Fintype.card I*32 ≤ (∑ x,∑ y,S x y)+4*(∑ x,D x) := by simpa using lower
  have hi : (∑ x,∑ y,S x y)+4*(∑ x,D x)≤8*(Fintype.card I+7*t+3*a) := by simpa using upper
  omega
end Green51TwoLayerWords

#print axioms Green51TwoLayerWords.mixed_plotkin
