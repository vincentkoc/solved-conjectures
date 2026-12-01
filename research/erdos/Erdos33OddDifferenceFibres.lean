import Erdos33SquareRootWeights

/-! Modulo an odd integer, a difference of squares factors bijectively.
For a prime, the zero product is the only exceptional fibre. -/

open Finset Erdos33SquareRootWeights

namespace Erdos33OddDifferenceFibres

noncomputable def changeVars (q : ℕ) (odd : Odd q) : ZMod q×ZMod q ≃ ZMod q×ZMod q := by
  have unit : IsUnit (2:ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr odd.coprime_two_left
  let u := unit.exists_right_inv.choose
  have hu : (2:ZMod q)*u=1 := unit.exists_right_inv.choose_spec
  refine ⟨fun z => (z.2-z.1,z.2+z.1),fun w => ((w.2-w.1)*u,(w.1+w.2)*u),?_,?_⟩
  · rintro ⟨b,t⟩
    exact Prod.ext (by dsimp;linear_combination b*hu) (by dsimp;linear_combination t*hu)
  · rintro ⟨x,y⟩
    exact Prod.ext (by dsimp;linear_combination x*hu) (by dsimp;linear_combination y*hu)

theorem product_row {q : ℕ} [NeZero q] (odd : Odd q) (i a : ZMod q) :
    row i a=∑ x : ZMod q,∑ y : ZMod q,if i+x*y=a then 1 else 0 := by
  classical
  let g := fun z : ZMod q×ZMod q => if i+z.1*z.2=a then (1:ℕ) else 0
  have each (b t : ZMod q) :
      (if i+t^2=a+b^2 then (1:ℕ) else 0)=g ((changeVars q odd) (b,t)) := by
    change _ = if i+(t-b)*(t+b)=a then 1 else 0
    congr 1
    apply propext;constructor <;> intro eq <;> linear_combination eq
  calc
    _ = ∑ b : ZMod q,∑ t : ZMod q,if i+t^2=a+b^2 then (1:ℕ) else 0 := by
      simp only [row,roots,card_eq_sum_ones,sum_filter]
    _ = ∑ z : ZMod q×ZMod q,g ((changeVars q odd) z) := by
      rw [Fintype.sum_prod_type];simp_rw [each]
    _ = ∑ z : ZMod q×ZMod q,g z := Equiv.sum_comp (changeVars q odd) g
    _ = _ := Fintype.sum_prod_type _

theorem weighted_row {q : ℕ} [NeZero q] (odd : Odd q) (f : ZMod q → ℝ) (i : ZMod q) :
    (∑ a : ZMod q,(row i a:ℝ)*f a)=∑ x : ZMod q,∑ y : ZMod q, f (i+x*y) := by
  simp only [product_row odd,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,
    ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp

theorem prime_row {p : ℕ} [hp : Fact p.Prime] (odd : Odd p) (i a : ZMod p) :
    row i a=p-1+(if a=i then p else 0) := by
  classical
  rw [product_row odd]
  have one (x : ZMod p) (hx : x≠0) :
      (∑ y : ZMod p,if i+x*y=a then (1:ℕ) else 0)=1 := by
    let e := (Equiv.mulLeft₀ x hx).trans (Equiv.addLeft i)
    have eq := Equiv.sum_comp e (fun z => if z=a then (1:ℕ) else 0)
    change (∑ y : ZMod p,if e y=a then (1:ℕ) else 0)=1
    rw [eq];simp
  rw [←add_sum_erase univ _ (mem_univ (0:ZMod p))]
  have c : (∑ x∈univ.erase (0:ZMod p),∑ y : ZMod p,if i+x*y=a then (1:ℕ) else 0)=p-1 := by
    rw [sum_congr rfl (fun x hx => one x (mem_erase.mp hx).1)]
    simp [ZMod.card]
  rw [c]
  by_cases eq : i=a
  · simp [eq,ZMod.card,add_comm]
  · simp [eq,Ne.symm eq]

end Erdos33OddDifferenceFibres
