import ThetaPrimitiveHardyInjection

/-! The total coordinate error on primitive hyperbola labels is quadratic in the cutoff. -/
open Finset
namespace Arxiv.«2501.03234».ThetaHardySignedTailGeometry
open ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection

private lemma slice (H u : ℕ) (hu : 0<u) :
    (∑ b∈Icc 1 H,if u*b≤H then u else 0)≤H := by
  rw [←sum_filter]
  have eq : (Icc 1 H).filter (fun b => u*b≤H)=Icc 1 (H/u) := by
    ext b
    simp only [mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨lo,_⟩,prod⟩
      exact ⟨lo,(Nat.le_div_iff_mul_le hu).mpr (by simpa [Nat.mul_comm] using prod)⟩
    · rintro ⟨lo,hi⟩
      exact ⟨⟨lo,hi.trans (Nat.div_le_self H u)⟩,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hi⟩
  rw [eq,sum_const,Nat.card_Icc]
  simpa [nsmul_eq_mul] using Nat.div_mul_le_self H u

private lemma box (H : ℕ) :
    (∑ u∈Icc 1 H,∑ b∈Icc 1 H,if u*b≤H then u else 0)≤H^2 := by
  have h := sum_le_sum (s:=Icc 1 H) (fun u hu => slice H u (mem_Icc.mp hu).1)
  simpa [Nat.card_Icc,nsmul_eq_mul,pow_two] using h

theorem cost (H : ℕ) : (∑ z∈labels H,(2*(z.1+z.2)+2))≤6*H^2 := by
  classical
  have first : (∑ z∈labels H,z.1)≤H^2 := by
    rw [labels,sum_filter,sum_product]
    apply le_trans _ (box H)
    exact sum_le_sum fun u _ => sum_le_sum fun b _ => by dsimp only;split_ifs <;> omega
  have second : (∑ z∈labels H,z.2)≤H^2 := by
    rw [labels,sum_filter,sum_product,sum_comm]
    apply le_trans _ (box H)
    exact sum_le_sum fun b _ => sum_le_sum fun u _ => by simp only [Nat.mul_comm b u];split_ifs <;> omega
  calc
    (∑ z∈labels H,(2*(z.1+z.2)+2)) ≤ ∑ z∈labels H,(4*z.1+2*z.2) := by
      apply sum_le_sum
      rintro ⟨u,b⟩ hz
      have := (spec.mp hz).1.1
      dsimp
      omega
    _ = 4*(∑ z∈labels H,z.1)+2*(∑ z∈labels H,z.2) := by rw [sum_add_distrib,mul_sum,mul_sum]
    _ ≤ 6*H^2 := by omega

end Arxiv.«2501.03234».ThetaHardySignedTailGeometry
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailGeometry.cost
