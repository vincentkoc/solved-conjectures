import Green33GrowingPrimeWindows
import Green33CyclicMaximumDeficit

/-! At-most-size budgets and the ordinary Graham–Sloane maximum at a fixed odd divisor. -/
namespace Green33UniformSizeWindows
open Finset Green33AbelianDefect Green33MaximalOrders
open scoped Pointwise Classical

def primeBudget (H p k:ℕ):Prop:=∃ a≤k,∃ q,witness H a q ∧ k^2≤2*q+H ∧ p∣q

/-- Every admissible non-full budget satisfies the sharper cutoff 2k ≤ H+3. -/
theorem nonfull_cutoff {a k q H:ℕ} (w:witness H a q) (lt:a<k) (cap:k^2≤2*q+H) : 2*k≤H+3 := by
  obtain ⟨G,g,f,d,A,full,sz,ord,_⟩:=w
  have order:=Green33ReflectionRigidity.order_bound A full
  rw [sz,ord] at order
  have step:a+1≤k:=lt
  have gap:=Nat.mul_le_mul_left (a+1) step
  have gap':=Nat.mul_le_mul_right k step
  nlinarith only [gap,gap',order,cap]

theorem growing_budget (p:ℕ) (prime:p.Prime) (odd:Odd p) : GrowingWindows (fun H=>primeBudget H p) := by
  apply (growing_union (growing_initial 4) (growing_prime p prime odd)).mono
  rintro H k ⟨a,le,q,w,cap,dv⟩
  rcases lt_or_eq_of_le le with small|rfl
  · exact Or.inl (by nlinarith only [nonfull_cutoff w small cap])
  · exact Or.inr ⟨q,w,dv⟩

/-- When a fixed odd prime divides the largest attainable ordinary cyclic
order, the same bound holds for the literal at-most-k Graham–Sloane maximum. -/
theorem growing_cyclic_maximum (p:ℕ) (prime:p.Prime) (odd:Odd p) : GrowingWindows (fun H k=>
    k^2≤2*maxOrder false k+H ∧ p∣maxOrder false k) := by
  apply (growing_union (growing_initial 2) (growing_budget p prime odd)).mono
  rintro H k ⟨near,dv⟩
  rcases ordinary_maximum_attained k with empty|⟨N,ord,A,le,covers⟩
  · rw [empty,mul_zero,zero_add] at near
    have low:k≤k^2:=Nat.le_self_pow (by decide) k
    exact Or.inl (by nlinarith only [near,low])
  rw [←ord] at near dv
  exact Or.inr ⟨A.card,le,N.val,⟨ZMod N,inferInstance,inferInstance,inferInstance,A,covers_false_iff.mp covers,
    rfl,ZMod.card _,(Nat.pow_le_pow_left le 2).trans near⟩,near,dv⟩

#print axioms nonfull_cutoff
#print axioms growing_budget
#print axioms growing_cyclic_maximum
end Green33UniformSizeWindows
