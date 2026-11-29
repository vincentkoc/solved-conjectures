import Green33OptimalProfileRows

/-! Perturbing an indicator by a mean-zero function changes its ordered sum
rows. Both the support size and the number of omitted labels bound the
linear term. -/
namespace Green33SupportStability
open Finset Green33SupportProfile
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def bit (S:Finset G) (x:G):ℝ := if x∈S then 1 else 0
def cross (f g:G→ℝ) (z:G):ℝ := ∑ x,f x*g (z-x)

omit [DecidableEq G] in
theorem reflect_sum (f:G→ℝ) (z:G) : (∑ x,f (z-x))=∑ x,f x := by
  let e:G≃G:=⟨fun x=>z-x,fun x=>z-x,sub_sub_cancel z,sub_sub_cancel z⟩
  exact Equiv.sum_comp e f

omit [DecidableEq G] in
theorem cross_comm (f g:G→ℝ) (z:G) : cross f g z=cross g f z := by
  have eq:=reflect_sum (fun x=>g x*f (z-x)) z
  simpa [cross,mul_comm] using eq

omit [DecidableEq G] in
theorem cross_square (f g:G→ℝ) (z:G) :
    (cross f g z)^2≤(∑ x,f x^2)*∑ x,g x^2 := by
  have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset G) f (fun x=>g (z-x))
  simpa only [cross,reflect_sum (fun x=>g x^2) z] using h

omit [AddCommGroup G] in
theorem bit_energy (S:Finset G) : (∑ x,bit S x^2)=(S.card:ℝ) := by simp [bit]

omit [AddCommGroup G] in
theorem residual_moments (S:Finset G) (w:G→ℝ) (onS:∀ x∉S,w x=0)
    (mass:(∑ x,w x)=(S.card:ℝ)) :
    (∑ x,(w x-bit S x))=0 ∧ (∑ x,(w x-bit S x)^2)=(∑ x,w x^2)-S.card := by
  have prod (x:G) : w x*bit S x=w x := by
    by_cases h:x∈S
    · simp [bit,h]
    · simp [bit,h,onS x h]
  have expand (x:G) : (w x-bit S x)^2=w x^2-2*(w x*bit S x)+bit S x^2 := by ring
  constructor
  · simp [sum_sub_distrib,mass,bit]
  · simp only [expand,prod,sum_add_distrib,sum_sub_distrib,←mul_sum,mass,bit_energy];ring

theorem signed_cross (S:Finset G) (e:G→ℝ) (zero:(∑ x,e x)=0) (z:G) :
    cross (bit Sᶜ) e z= -cross (bit S) e z := by
  have one (x:G) : bit Sᶜ x+bit S x=1 := by by_cases h:x∈S <;> simp [bit,h]
  have h : cross (bit Sᶜ) e z+cross (bit S) e z=0 := by
    simp only [cross,←sum_add_distrib,←add_mul,one,one_mul,reflect_sum,zero]
  linarith

theorem mask_cross_square (S:Finset G) (e:G→ℝ) (zero:(∑ x,e x)=0) (z:G) :
    (cross (bit S) e z)^2≤(min S.card Sᶜ.card:ℕ)*∑ x,e x^2 := by
  have a:=cross_square (bit S) e z
  have b:=cross_square (bit Sᶜ) e z
  rw [bit_energy] at a b
  rw [signed_cross S e zero,neg_sq] at b
  rcases le_total S.card Sᶜ.card with h|h
  · simpa only [min_eq_left h] using a
  · simpa only [min_eq_right h] using b

theorem row_perturbation (S:Finset G) (w:G→ℝ) (z:G) :
    let e:=fun x=>w x-bit S x
    row w z=(reflectedRow S z).card+2*cross (bit S) e z+cross e e z := by
  intro e
  have h:=uniform_row_count S (bit S) 1 (fun x hx=>by simp [bit,hx]) (fun x hx=>by simp [bit,hx]) z
  simp only [one_pow,mul_one] at h
  rw [←h,←cross_comm e (bit S) z]
  have eq : row w z=row (bit S) z+cross (bit S) e z+cross e (bit S) z+cross e e z := by
    simp only [row,cross,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    dsimp only [e]
    ring
  rw [cross_comm (bit S) e z] at eq
  linarith only [eq]

#print axioms reflect_sum
#print axioms cross_comm
#print axioms cross_square
#print axioms bit_energy
#print axioms residual_moments
#print axioms signed_cross
#print axioms mask_cross_square
#print axioms row_perturbation
end Green33SupportStability
