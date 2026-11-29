import Green33FifthElimination

/-! The first moment in class zero and the quadratic moment in class
one give incompatible costs under the predicted modulo-five residues. -/
namespace Green33FifthDeficit
open scoped Classical

def bit (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

def charge (r n : ℕ) : ℝ := if r=0 then n else (n:ℝ)^2-5*n

def model (r:ℕ) (x y:ℝ) : ℝ :=
  if r=0 then 3-2*(x+y)+5*x*y else -6*(x+y)+8*x*y

private theorem floor_charge (n:ℕ) : -6≤(n:ℝ)^2-5*n:=by
  by_cases h:n≤4
  · interval_cases n <;> norm_num
  have high:(5:ℝ)≤n:=by exact_mod_cast (show 5≤n by omega)
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr high)]

private theorem correct (r n x y:ℕ) (lo:r≤1) (hx:x=r ∨ x=r+3)
    (hy:y=r ∨ y=r+3) (res:n%5=(3+x+y)%5) :
    model r (bit (x=r+3)) (bit (y=r+3))≤charge r n:=by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> subst x <;> subst y <;>
    interval_cases r <;> norm_num [model,charge,bit] at *
  all_goals by_cases h:n≤6
  all_goals first
    | omega
    | (interval_cases n <;> norm_num at *)
    | (have hi:(7:ℝ)≤n:=by exact_mod_cast (show 7≤n by omega)
       nlinarith only [hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0≤(n:ℝ)-5 by linarith)])

/-- A wrong residue or an off-pattern input costs at most six in the
lower bound. This also covers arbitrarily large values of the output. -/
theorem point_cost (r n x y:ℕ) (lo:r≤1) :
    model r (bit (x=r+3)) (bit (y=r+3)) ≤ charge r n+
      6*(bit (x≠r ∧ x≠r+3)+bit (y≠r ∧ y≠r+3)+bit (n%5≠(3+x+y)%5)) := by
  have bn (p:Prop) [Decidable p] : 0≤bit p:=by dsimp [bit];split_ifs <;> norm_num
  by_cases good: (x=r ∨ x=r+3) ∧ (y=r ∨ y=r+3) ∧ n%5=(3+x+y)%5
  · exact (correct r n x y lo good.1 good.2.1 good.2.2).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (bn _) (bn _)) (bn _))))
  have error:1≤bit (x≠r ∧ x≠r+3)+bit (y≠r ∧ y≠r+3)+bit (n%5≠(3+x+y)%5):=by
    simp only [bit];split_ifs <;> norm_num <;> grind
  have basic:model r (bit (x=r+3)) (bit (y=r+3))≤charge r n+6:=by
    have h:=floor_charge n
    interval_cases r <;> simp only [model,charge,bit] <;>
      split_ifs <;> nlinarith only [h,Nat.cast_nonneg (α:=ℝ) n]
  linarith only [basic,error]

#print axioms point_cost
end Green33FifthDeficit
