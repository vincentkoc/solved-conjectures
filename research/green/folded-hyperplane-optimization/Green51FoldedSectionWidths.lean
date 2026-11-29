import Green51FoldedCircuitRelabellings

/-! # Bounding each column range by the smaller colour class -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green53ParityThreshold
open scoped Classical
namespace Green51FoldedBalance

theorem complement_count {h : ℕ} (A : Finset (Cube h)) (v : Cube h) :
    2^h+(representatives A v).card=2*A.card+(representatives Aᶜ v).card := by
  let f (x : Cube h) := if x∈A then 1 else 0
  have shift : (∑ x : Cube h,f (v+x))=A.card := by
    calc _ = ∑ x,f x := Fintype.sum_equiv (Equiv.addLeft v) _ _ (fun _ => rfl)
         _ = _ := by simp [f]
  have single : (∑ x : Cube h,f x)=A.card := by simp [f]
  have pt (x : Cube h) : 1+(if x∈representatives A v then 1 else 0 : ℕ)=
      f x+f (v+x)+(if x∈representatives Aᶜ v then 1 else 0 : ℕ) := by
    by_cases mem : x∈A <;> by_cases hv : v+x∈A <;> simp [representatives,f,mem,hv]
  have eq := sum_congr (s₁:=univ) rfl fun x _ => pt x
  simpa [sum_add_distrib,shift,single,two_mul,Green50Downsets.Cube] using eq

theorem width {h : ℕ} (A : Finset (Cube h)) (v w : Cube h) :
    (representatives A v).card≤(representatives A w).card+min A.card (2^h-A.card) := by
  have upper : (representatives A v).card≤A.card := card_filter_le ..
  have upper' : (representatives Aᶜ v).card≤Aᶜ.card := card_filter_le ..
  have size : Aᶜ.card=2^h-A.card := by simp [card_compl,Green50Downsets.Cube,Green53ParityThreshold.F]
  have eq := complement_count A v
  have eq' := complement_count A w
  omega

end Green51FoldedBalance

#print axioms Green51FoldedBalance.complement_count
#print axioms Green51FoldedBalance.width
