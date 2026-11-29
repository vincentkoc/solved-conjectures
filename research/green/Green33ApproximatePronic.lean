import Green33IntegralTraceBounds

/-! The order-three quotient places the size of a reflected set near a
product of two consecutive integers, allowing holes and repeated sums. -/
namespace Green33TwelveGap
open Finset Green33ReflectionRigidity Green33CoreSpectrum
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def tr3 (x:ZMod 3):ℤ:=if x=0 then 2 else -1
private def digit (x:ZMod 3):ℤ:=if x=0 then 1 else if x=1 then -1 else 0

/-- An order-three quotient supplies an integer u with |u(u+1)-k|
at most the total variation of the signed representation error. -/
theorem pronic_window (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (f:G→+ZMod 3) (onto:Function.Surjective f) :
    ∃ u:ℤ,|(u:ℝ)^2+u-A.card|≤∑ s:G,|signedError A c s| := by
  let v (s:G):=tr3 (f s-f c)
  let t (a:G):=tr3 (f a+f c)
  let d (a:G):=digit (f a+f c)
  let u:=∑ a∈A,d a
  have product (x y z:ZMod 3):tr3 (x+z)*tr3 (y+z)=tr3 (x+y-z)+tr3 (x+(z-y)-z) := by decide +revert
  have diag (x z:ZMod 3):tr3 (x+x-z)=tr3 (x+z) := by decide +revert
  have halves (x z:ZMod 3):digit (x+z)+digit (z-x+z)=tr3 (x+z) := by decide +revert
  have mean (z:ZMod 3):(∑ t:ZMod 3,tr3 (t-z))=0 := by decide +revert
  have small (z:ZMod 3):|tr3 z|≤2 := by decide +revert
  have sq:=trace_square A c stable t v (fun a b=>by simpa only [t,v,map_add,map_sub] using product (f a) (f b) (f c))
  have split:(∑ a∈A,t a)=2*u := by
    have half (a:G):t a=d a+d (c-a) := by simpa only [t,d,map_sub] using (halves (f a) (f c)).symm
    simp only [half,sum_add_distrib,reflected_sum_eq A c stable d,two_mul,u]
  have diag':(∑ a∈A,v (a+a))=2*u := by
    rw [←split];exact sum_congr rfl (fun a _=>by simpa only [v,t,map_add] using diag (f a) (f c))
  have center:v c=2 := by simp [v,tr3]
  have total:(∑ s:G,v s)=0 := quotient_weight_zero f onto (fun x=>tr3 (x-f c)) (mean _)
  have raw:=trace_bound A c v 2 total (fun s=>by exact_mod_cast small (f s-f c))
  rw [split] at sq
  rw [diag',center] at raw
  have id:(∑ z∈A ×ˢ A,v (z.1+z.2))+2*u-(A.card:ℤ)*2=2*(u^2+u-A.card) := by nlinarith only [sq]
  rw [id] at raw
  push_cast at raw
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at raw
  exact ⟨u,by linarith only [raw]⟩

#print axioms pronic_window
end Green33TwelveGap
