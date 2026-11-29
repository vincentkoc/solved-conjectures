import Green33CollisionDifferenceBudget
import Green33FifthMaskTransport
import Green33WeightedIncidenceMatrix

/-! Cauchy--Schwarz with the actual multiplicities of the doubled
labels gives a near-unit diagonal coefficient even for large kernels. -/
namespace Green33QuadraticDeficit
open Finset Green33DilatedProfile Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TorsionDeficit Green33CrossDilation
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem weighted_charge (D:Finset G) (c:G) (st:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (a:G→ℝ) (an:∀ z,0≤a z)
    (P M:ℝ) (pp:0≤P) (mp:0≤M) (cap:∀ z,a z≤M) (peak:∀ z,(distinctInputs D (doubled D) z:ℝ)≤P):
    let A:=∑ z:G,a z
    let E:=∑ z:G,(a z)^2
    let W:=∑ z:G,a z*dilated D z
    W^2≤(D.card+2*((twoTorsion G).card:ℝ)+H+4)*(P*E+2*A^2+M*A*(H+4)):=by
  let X:=doubled D
  let A:=∑ z:G,a z
  let E:=∑ z:G,(a z)^2
  let m (x:G):ℝ:=diagonalReps D x
  let V (x:G):=∑ z:G,a z*incidence D x z
  have form (z:G):(dilated D z:ℝ)=∑ x∈X,m x*incidence D x z:=by
    have v:=sum_fiberwise_of_maps_to' (s:=D) (t:=X) (g:=fun y:G=>y+y)
      (fun y hy=>mem_image_of_mem (fun v:G=>v+v) hy) (fun x:G=>incidence D x z)
    simp only [sum_const,nsmul_eq_mul] at v
    dsimp only [m,diagonalReps]
    rw [v,dilated_input_card]
    simp only [incidence,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have W:(∑ z:G,a z*dilated D z)=∑ x∈X,m x*V x:=by
    simp_rw [form]
    simp only [V,mul_sum]
    rw [sum_comm];apply sum_congr rfl;intro x _
    exact sum_congr rfl (fun z _=>by ring)
  have cs:=sum_mul_sq_le_sq_mul_sq X m V
  have a0:0≤A:=sum_nonneg (fun z _=>an z)
  have e0:0≤E:=sum_nonneg (fun z _=>sq_nonneg (a z))
  have sub:(∑ x∈X,(m x)^2)≤∑ x:G,(m x)^2:=sum_le_univ_sum_of_nonneg (fun x=>sq_nonneg _)
  have wb:=sub.trans (weights_bound D c st full H bd)
  obtain ⟨mass,off⟩:=surplus_budget D c st full H bd
  have er:=incidence_energy D X a (surplus D c) P M an (fun z=>abs_nonneg _) peak cap
    (fun t ne=>by simpa only [if_neg ne,add_zero] using off t)
  have vm:(∑ x∈X,(V x)^2)≤P*E+2*A^2+M*A*(H+4):=by
    apply er.trans
    change P*E+2*A^2+M*A*(∑ t:G,surplus D c t)≤_
    linarith only [mul_le_mul_of_nonneg_left mass (mul_nonneg mp a0)]
  change (∑ z:G,a z*dilated D z)^2≤_
  rw [W]
  exact cs.trans (mul_le_mul wb vm (sum_nonneg (fun x _=>sq_nonneg _)) (by positivity))

#print axioms weighted_charge
end Green33QuadraticDeficit
