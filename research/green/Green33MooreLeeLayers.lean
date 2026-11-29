import Green33MooreFiniteCertificate

/-! Saturation of the convex third-power bound determines the two
exceptional site classes and the two generic values. -/
namespace Green33FiniteMoore
open Finset
open scoped Classical

private def penalty (r a b f : ℤ) : ℤ :=
  (f-r)*(f-r-3) + 2*(a+b) - (2+2*r)*(a*b)

private theorem local_layer (r a b f : ℤ) (rr : r=0 ∨ r=1) (aa : a=0 ∨ a=1)
    (bb : b=0 ∨ b=1) (pos : b≤f) (both : a=1 → b=1 → f=1)
    (law : f%3=(r+(2-r)*a-b)%3) :
    0≤penalty r a b f ∧ (penalty r a b f=0 →
      if a=1 then f=(if b=1 then 1 else 2) else if b=1 then f=2+r else f=r ∨ f=r+3) := by
  by_cases large : 5≤f
  · have pr : 0<(f-r)*(f-r-3) := mul_pos (by omega) (by omega)
    have w : 0≤2*(a+b)-(2+2*r)*(a*b) := by
      rcases rr with rfl|rfl <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> decide
    have p : 0<penalty r a b f := by dsimp [penalty];linarith
    exact ⟨p.le,fun eq=>(p.ne' eq).elim⟩
  have lo : 0≤f := by omega
  rcases rr with rfl|rfl <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
    interval_cases f <;> norm_num [penalty] at *

variable {I : Type} [Fintype I]

theorem layer_distribution (m r : ℤ) (a b f : I→ℤ) (rr : r=0 ∨ r=1)
    (aa : ∀ z,a z=0 ∨ a z=1) (bb : ∀ z,b z=0 ∨ b z=1)
    (pos : ∀ z,b z≤f z) (both : ∀ z,a z=1 → b z=1 → f z=1)
    (law : ∀ z,(f z)%3=(r+(2-r)*a z-b z)%3)
    (am : (∑ z,a z)=2*m+1) (bm : (∑ z,b z)=2*m+1)
    (ab : (∑ z,a z*b z)=1)
    (q : (Fintype.card I:ℤ)=2*m^2+2*m+1)
    (mass : (∑ z,f z)=(2*m+1)^2)
    (energy : (∑ z,(f z)^2)=3*(2*m+1)^2-4*(2*m+1)+2) :
    ∃ n : ℤ, ∀ stat : ℤ→ℤ→ℤ, (∑ z,stat (f z) (a z))=layers m n r (2+r) stat := by
  let p z := penalty r (a z) (b z) (f z)
  have localInfo (z:I) := local_layer r (a z) (b z) (f z) rr (aa z) (bb z) (pos z) (both z) (law z)
  have ps : (∑ z,p z)=0 := by
    have e (z:I) : p z=(f z)^2-(2*r+3)*f z+(r^2+3*r)+2*(a z+b z)-(2+2*r)*(a z*b z) := by
      dsimp [p,penalty];ring
    simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
      nsmul_eq_mul,q,energy,mass,am,bm,ab]
    rcases rr with rfl|rfl <;> ring
  have ze (z:I) : p z=0 := (sum_eq_zero_iff_of_nonneg (fun j _=>(localInfo j).1)).mp ps z (mem_univ z)
  let high (z:I) : ℤ := if a z=0 ∧ b z=0 ∧ f z=r+3 then 1 else 0
  refine ⟨∑ z,high z,fun stat=>?_⟩
  have pt (z:I) : stat (f z) (a z) =
      stat r 0 + (a z)*(stat 2 1-stat r 0) + (b z)*(stat (2+r) 0-stat r 0) +
        (a z*b z)*(stat 1 1-stat 2 1-stat (2+r) 0+stat r 0) +
        high z*(stat (r+3) 0-stat r 0) := by
    have sh := (localInfo z).2 (ze z)
    rcases aa z with az|az <;> rcases bb z with bz|bz <;> simp [az,bz] at sh
    · rcases sh with eq|eq <;> simp [high,az,bz,eq]
    all_goals simp [high,az,bz,sh] <;> ring
  simp only [pt,sum_add_distrib,←sum_mul,am,bm,ab,sum_const,card_univ,nsmul_eq_mul,q,layers]
  ring

#print axioms layer_distribution
end Green33FiniteMoore
