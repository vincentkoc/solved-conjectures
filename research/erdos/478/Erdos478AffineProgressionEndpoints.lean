import Erdos478AffineCoefficientBudget

/-! Three distinct endpoints in one modular progression supply bounded integer
coefficients. The stride and offset can depend arbitrarily on the prime. -/
namespace Erdos478.ProgressionErasures
open Finset LocalSpacing
noncomputable section

def InProgression (p H : ℕ) (W : Finset ℕ) : Prop :=
  ∃ start step : ZMod p, ∀ x∈W, ∃ j≤H, (x:ZMod p)=start+(j:ZMod p)*step

theorem three_indices {p H : ℕ} {W : Finset ℕ} (ap : InProgression p H W)
    {x y z : ℕ} (hx : x∈W) (hy : y∈W) (hz : z∈W) (different : (x:ZMod p)≠y) :
    ∃ a b : ℤ,a.natAbs≤H ∧ b.natAbs≤H ∧ a+b≠0 ∧
      (a:ZMod p)*x+b*y=((a:ZMod p)+b)*z := by
  obtain ⟨s,d,positions⟩ := ap
  obtain ⟨i,hi,xi⟩ := positions _ hx
  obtain ⟨j,hj,yj⟩ := positions _ hy
  obtain ⟨k,hk,zk⟩ := positions _ hz
  have ne : i≠j := by rintro rfl;exact different (xi.trans yj.symm)
  refine ⟨(j:ℤ)-k,(k:ℤ)-i,by omega,by omega,by omega,?_⟩
  push_cast
  rw [xi,yj,zk]
  ring

/-- For arbitrary endpoint indices chosen from a single progression, three
degree-separated gap types force an exceptional prime for its coefficient box. -/
theorem progression_obstructed {p H : ℕ} [Fact p.Prime] {W : Finset ℕ} (ap : InProgression p H W)
    (s u v : EndpointType) {x y z : ℕ} (hx : x∈W) (hy : y∈W) (hz : z∈W)
    (ne : (x:ZMod p)≠y) (rx : (s.poly (ZMod p)).IsRoot x) (ry : (u.poly (ZMod p)).IsRoot y)
    (rz : (v.poly (ZMod p)).IsRoot z) : Obstructed (certificate s u v) p H := by
  obtain ⟨a,b,ha,hb,nz,lin⟩ := three_indices ap hx hy hz ne
  exact ⟨a,b,ha,hb,nz,certificate_divides s u v p a b rx ry rz lin⟩

def allRelations (S : Finset (EndpointType × EndpointType × EndpointType)) : BinaryForm :=
  ∏ w∈S, certificate w.1 w.2.1 w.2.2

theorem all_restricted (S : Finset (EndpointType × EndpointType × EndpointType))
    (separated : ∀ w∈S,w.2.1.length*w.1.length<w.2.2.length) : Restricted (allRelations S) := by
  classical
  intro a b nz
  rw [allRelations,map_prod]
  exact prod_ne_zero_iff.mpr (fun w hw => certificate_nonzero _ _ _ (separated w hw) a b nz)

theorem all_obstructed {S : Finset (EndpointType × EndpointType × EndpointType)}
    {s u v : EndpointType} (mem : (s,u,v)∈S) {p H : ℕ}
    (bad : Obstructed (certificate s u v) p H) : Obstructed (allRelations S) p H := by
  obtain ⟨a,b,ha,hb,nz,dv⟩ := bad
  refine ⟨a,b,ha,hb,nz,dv.trans ?_⟩
  rw [allRelations,map_prod]
  let F (w : EndpointType × EndpointType × EndpointType) :=
    MvPolynomial.eval ![a,b] (certificate w.1 w.2.1 w.2.2)
  obtain ⟨q,eq⟩ := dvd_prod_of_mem F mem
  change (F (s,u,v)).natAbs ∣ (∏ w∈S,F w).natAbs
  exact ⟨q.natAbs,by rw [eq,Int.natAbs_mul]⟩

#print axioms three_indices
#print axioms progression_obstructed
#print axioms all_restricted
#print axioms all_obstructed
end
end Erdos478.ProgressionErasures
