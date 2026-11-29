import Erdos722LabelledSubgroupLimits

/-! # Reading subgroup index and minimum edits from a profile in fixed dimension modulo four -/

namespace Erdos722.SlopeLimit
open SlopeCensus FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
attribute [local instance] cubeOrder cubeDec

abbrev Statistic := ℤ × ℕ

/-- Rank and edit cost are centered as (3d−2r, 2m−r), where the index is 2^r. -/
def statistic (j : ℕ) (z : Parts) : Statistic :=
  let (k,t,u,v,w) := z
  let p := ((j%4+4-used z%4)%4)/2
  (-(k:ℤ)+3*t+u+v+w,if k=0 then (u+p)%2+(v+p)%2+(w+p)%2 else (u+v+w+p)%2)

theorem profile_statistic {d : ℕ} {q : Key} (nz : SlopeCensus.multiplicity d q≠0) :
    statistic d (offsets d q)=(3*(d:ℤ)-2*(rankKey q:ℤ),2*costKey q-rankKey q) := by
  rcases q with ⟨k,a,b,c,h⟩
  obtain ⟨hk,ha,hb,hc,hs⟩ := feasible nz
  let t := d-k-(a+b+c-h)
  let u := a-h
  let v := b-h
  let w := c-h
  have size : d=k+t+u+v+w+2*h := by dsimp [t,u,v,w];omega
  have a' : a=u+h := by dsimp [u];omega
  have b' : b=v+h := by dsimp [v];omega
  have c' : c=w+h := by dsimp [w];omega
  have bit : ((d%4+4-(k+t+u+v+w)%4)%4)/2=h%2 := by omega
  change statistic d (k,t,u,v,w)=_
  unfold statistic
  dsimp only [used]
  rw [bit]
  simp only [rankKey,costKey,Prod.mk.injEq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor
  · omega
  · split_ifs <;> omega

theorem dimension_residue (n j : ℕ) (z : Parts) : statistic (4*n+j) z=statistic j z := by
  rcases z with ⟨k,t,u,v,w⟩
  simp [statistic,Nat.add_mod]

theorem labelled_statistic {d : ℕ} (hd : 3≤d) (g : Gauge d) (o : BlockOffsets (cubeRule d))
    (H : Attainable hd g o) :
    ∃ r m : ℕ, H.1.relIndex (automorphisms (design d hd (cosets g o)))=2^r ∧ IsLeast (editNumbers hd g o H) m ∧
      statistic d (offsets d (groupKey hd g o H))=(3*(d:ℤ)-2*(r:ℤ),2*m-r) := by
  obtain ⟨index,cost⟩ := group_geometry hd g o H
  exact ⟨_,_,index,cost,profile_statistic (occupied hd g o H)⟩

#print axioms labelled_statistic
end
end Erdos722.SlopeLimit