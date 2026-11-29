import CunninghamRoughSuccessorClasses

/-! Counting multiples of a sifting divisor reduces to one reduced
prime progression of modulus five times that divisor. -/
namespace CunninghamChain.LinearPrefix
open Finset
open scoped Classical
noncomputable section

def seeds (first : Bool) (x : ℕ) :=
  (range (x+1)).filter fun p : ℕ => p.Prime ∧ (p:ZMod 5)=five first

def images (first : Bool) (x : ℕ) := (seeds first x).image (next first)

private theorem next_injOn (first : Bool) (x : ℕ) :
    Set.InjOn (next first) (seeds first x : Set ℕ) := by
  intro a ha b hb eq
  have hpa := (mem_filter.mp ha).2.1.pos
  have hpb := (mem_filter.mp hb).2.1.pos
  cases first <;> simp [next] at eq <;> omega

theorem sum_images (first : Bool) (x : ℕ) (f : ℕ→ℝ) :
    ∑ n∈images first x,f n=∑ p∈seeds first x,f (next first p) :=
  sum_image (fun _ ha _ hb => next_injOn first x ha hb)

#print axioms sum_images
end
end CunninghamChain.LinearPrefix
