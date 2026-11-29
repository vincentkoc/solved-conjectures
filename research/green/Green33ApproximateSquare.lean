import Green33IntegralTraceBounds

/-! An order-four quotient constrains the reflection center and places
the size near an integer square. -/
namespace Green33TwelveGap
open Finset Green33ReflectionRigidity Green33CoreSpectrum
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def parity (x:ZMod 4):ℤ:=if x=0 ∨ x=2 then 1 else -1
private def cosine (x:ZMod 4):ℤ:=if x=0 then 1 else if x=2 then -1 else 0

private theorem parity_test (A:Finset G) (c:G) (f:G→+ZMod 4) (onto:Function.Surjective f) (w:ZMod 4) :
    let h:=∑ a∈A,parity (f a-w)
    |(h:ℝ)^2+A.card-(A.card:ℝ)*parity (f c)|≤∑ s:G,|signedError A c s| := by
  let v (s:G):=parity (f s)
  let t (a:G):=parity (f a-w)
  have mean:(∑ x:ZMod 4,parity x)=0 := by decide
  have small (x:ZMod 4):|parity x|≤1 := by decide +revert
  have mult (x y z:ZMod 4):parity (x-z)*parity (y-z)=parity (x+y) := by decide +revert
  have dbl (x:ZMod 4):parity (x+x)=1 := by decide +revert
  have prod (a b:G):t a*t b=v (a+b) := by simpa only [v,t,map_add] using mult (f a) (f b) w
  have sq:(∑ a∈A,t a)^2=∑ z∈A ×ˢ A,v (z.1+z.2) := calc
    _ = ∑ a∈A,∑ b∈A,t a*t b := by simp [sq,mul_sum,sum_mul,mul_comm]
    _ = _ := by simp only [prod,sum_product]
  have diag:(∑ a∈A,v (a+a))=A.card := by simp [v,map_add,dbl]
  have raw:=trace_bound A c v 1 (quotient_weight_zero f onto parity mean) (fun s=>by exact_mod_cast small (f s))
  rw [←sq,diag,one_mul] at raw
  push_cast at raw
  simpa only [t,v,Int.cast_sum] using raw

/-- Either the order-two character sees error at least twice the size,
or the order-four character places the size within B+√B of a square. -/
theorem square_window (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (f:G→+ZMod 4) (onto:Function.Surjective f) {B:ℝ}
    (bound:(∑ s:G,|signedError A c s|)≤B) :
    2*(A.card:ℝ)≤B ∨ ∃ v:ℤ,|(v:ℝ)^2-A.card|≤B+Real.sqrt B := by
  have choice (s:ZMod 4):parity s= -1 ∨ ∃ w:ZMod 4,w+w=s ∧ parity s=1 := by decide +revert
  rcases choice (f c) with odd|⟨w,half,even⟩
  · left
    have raw:=(parity_test A c f onto 0).trans bound
    rw [odd] at raw
    have h:=(abs_le.mp raw).2
    push_cast at h
    nlinarith only [h,sq_nonneg ((∑ a∈A,parity (f a-0)):ℝ)]
  right
  let h:=∑ a∈A,parity (f a-w)
  have parityBound:|(h:ℝ)|≤Real.sqrt B := by
    have raw:=(parity_test A c f onto w).trans bound
    rw [even] at raw
    change |(h:ℝ)^2+A.card-(A.card:ℝ)*(1:ℤ)|≤B at raw
    norm_num at raw
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt raw
  let v (s:G):=2*cosine (f s-f c)
  let t (a:G):=2*cosine (f a-w)
  let z:=∑ a∈A,cosine (f a-w)
  have mean (b:ZMod 4):(∑ x:ZMod 4,2*cosine (x-b))=0 := by decide +revert
  have small (b:ZMod 4):|2*cosine b|≤2 := by decide +revert
  have mult (x y b:ZMod 4):(2*cosine (x-b))*(2*cosine (y-b))=
      2*cosine (x+y-(b+b))+2*cosine (x+(b+b-y)-(b+b)) := by decide +revert
  have dbl (x b:ZMod 4):2*cosine (x+x-(b+b))=2*parity (x-b) := by decide +revert
  have sq:=trace_square A c stable t v (fun a b=>by simpa only [v,t,map_add,map_sub,←half] using mult (f a) (f b) w)
  have center:v c=2 := by simp [v,cosine]
  have twice:(∑ a∈A,t a)=2*z := by simp only [t,z,mul_sum]
  have diag:(∑ a∈A,v (a+a))=2*h := by
    dsimp only [h];rw [mul_sum]
    exact sum_congr rfl (fun a _=>by simpa only [v,map_add,←half] using dbl (f a) w)
  rw [twice] at sq
  have total:(∑ s:G,v s)=0 := quotient_weight_zero f onto (fun x=>2*cosine (x-f c)) (mean _)
  have raw:=trace_bound A c v 2 total (fun s=>by exact_mod_cast small (f s-f c))
  rw [diag,center] at raw
  have id:(∑ b∈A ×ˢ A,v (b.1+b.2))+2*h-(A.card:ℤ)*2=2*(z^2+h-A.card) := by nlinarith only [sq]
  rw [id] at raw
  push_cast at raw
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at raw
  have err:|(z:ℝ)^2+h-A.card|≤B := by linarith only [raw,bound]
  refine ⟨z,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [(abs_le.mp err).1,(abs_le.mp err).2,(abs_le.mp parityBound).1,(abs_le.mp parityBound).2]

#print axioms square_window
end Green33TwelveGap
