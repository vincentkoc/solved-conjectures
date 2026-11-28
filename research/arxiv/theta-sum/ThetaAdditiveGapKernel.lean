import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite additive correlations of a centered table of arithmetic
progression means. A multiplicative character coefficient bounds both signs. -/
namespace Arxiv.«2501.03234».ThetaAdditiveGapKernel
open Finset
noncomputable section

def kernel {G : Type*} [AddCommGroup G] [Fintype G] (u : G → ℝ) (d : G) :=
  ∑ a : G,u a*u (a+d)

theorem even {G : Type*} [AddCommGroup G] [Fintype G] (u : G → ℝ) (d : G) :
    kernel u (-d)=kernel u d := by
  have h := Equiv.sum_comp (Equiv.addRight d) (fun a : G => u a*u (a-d))
  simpa [kernel,sub_eq_add_neg,mul_comm] using h.symm

theorem mass {G : Type*} [AddCommGroup G] [Fintype G] (u : G → ℝ) :
    ∑ d : G,kernel u d=(∑ a : G,u a)^2 := by
  unfold kernel
  rw [sum_comm]
  simp_rw [←mul_sum]
  have h (a : G) : (∑ d : G,u (a+d))=∑ d : G,u d := by
    simpa only [Equiv.coe_addLeft] using Equiv.sum_comp (Equiv.addLeft a) u
  simp_rw [h]
  rw [←sum_mul,pow_two]

theorem zero {G : Type*} [AddCommGroup G] [Fintype G] (u : G → ℝ) : kernel u 0=∑ a : G,(u a)^2 := by
  simp [kernel,pow_two]

theorem quadratic {G : Type*} [AddCommGroup G] [Fintype G] (u c : G → ℝ) :
    (∑ a : G,c a*u a)^2≤(∑ a : G,(c a)^2)*kernel u 0 := by
  rw [zero];exact sum_mul_sq_le_sq_mul_sq univ c u

theorem opposite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {u : G → ℝ}
    (h₀ : ∑ a : G,u a=0) (hG : 1<Fintype.card G) :
    ∃ d : G,d≠0 ∧ ((Fintype.card G:ℝ)-1)*kernel u d≤ -kernel u 0 := by
  let I := (univ : Finset G).erase 0
  have hc : I.card=Fintype.card G-1 := by simp [I]
  have hn : I.Nonempty := card_pos.mp (by rw [hc];omega)
  obtain ⟨d,hd,hmin⟩ := exists_min_image I (kernel u) hn
  refine ⟨d,(mem_erase.mp hd).1,?_⟩
  have hh := sum_le_sum (s:=I) (fun a ha => hmin a ha)
  simp only [sum_const,nsmul_eq_mul] at hh
  have he := sum_erase_add (s:=univ) (f:=kernel u) (mem_univ (0:G))
  change (∑ a∈I,kernel u a)+kernel u 0=_ at he
  rw [mass,h₀,zero_pow (by decide : 2≠0)] at he
  rw [hc,Nat.cast_sub (by omega),Nat.cast_one] at hh
  linarith only [hh,he]

#print axioms opposite
#print axioms quadratic
end
end Arxiv.«2501.03234».ThetaAdditiveGapKernel
