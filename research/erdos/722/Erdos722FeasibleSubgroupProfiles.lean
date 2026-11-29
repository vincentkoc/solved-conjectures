import Erdos722SubgroupFrameFactors

/-! # Feasible dimensions in a positive subgroup stratum -/

namespace Erdos722.SlopeLimit
open Finset SlopeCensus
noncomputable section

theorem frame_eq_zero {n r : ℕ} (hr : n<r) : frameCount n r=0 :=
  prod_eq_zero (mem_univ (⟨n,hr⟩ : Fin r)) (Nat.sub_self _)

theorem feasible {d k a b c h : ℕ} (nonzero : SlopeCensus.multiplicity d (k,a,b,c,h)≠0) :
    k≤d ∧ h≤a ∧ h≤b ∧ h≤c ∧ a+b+c-h≤d-k := by
  have eq := multiplicity_times_bases d k a b c h
  have positive (r : ℕ) : basisCount r≠0 := (basisCount_pos _).ne'
  have lhs := mul_ne_zero nonzero (mul_ne_zero (positive k) (mul_ne_zero (positive h)
    (mul_ne_zero (positive a) (mul_ne_zero (positive b) (positive c)))))
  rw [eq] at lhs
  refine ⟨?_,?_,?_,?_,?_⟩ <;> by_contra! no <;> simp [frame_eq_zero no] at lhs

abbrev Parts := ℕ × ℕ × ℕ × ℕ × ℕ

def offsets (d : ℕ) (q : Key) : Parts :=
  let (k,a,b,c,h) := q
  (k,d-k-(a+b+c-h),a-h,b-h,c-h)

def used (z : Parts) := z.1+z.2.1+z.2.2.1+z.2.2.2.1+z.2.2.2.2

def fits (d : ℕ) (z : Parts) : Prop := used z≤d ∧ (d-used z)%2=0

def relationDim (d : ℕ) (z : Parts) := (d-used z)/2

def decode (d : ℕ) (z : Parts) : Key :=
  let (k,_,u,v,w) := z
  let h := relationDim d z
  (k,u+h,v+h,w+h,h)

theorem offsets_decode (d : ℕ) (z : Parts) (ok : fits d z) :
    offsets d (decode d z)=z := by
  rcases z with ⟨k,t,u,v,w⟩
  obtain ⟨lo,even⟩ := ok
  dsimp [used] at lo even
  have size : d=k+t+u+v+w+2*((d-(k+t+u+v+w))/2) := by omega
  dsimp [offsets,decode,relationDim,used]
  simp only [Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_⟩ <;> omega

theorem decode_offsets {d : ℕ} {q : Key} (nz : SlopeCensus.multiplicity d q≠0) :
    fits d (offsets d q) ∧ decode d (offsets d q)=q := by
  rcases q with ⟨k,a,b,c,h⟩
  obtain ⟨hk,ha,hb,hc,hs⟩ := feasible nz
  dsimp [fits,used,offsets,decode,relationDim]
  have span : a+b+c=(a+b+c-h)+h := by omega
  have gap : d=k+(d-k-(a+b+c-h))+(a-h)+(b-h)+(c-h)+2*h := by omega
  have rel : (d-(k+(d-k-(a+b+c-h))+(a-h)+(b-h)+(c-h)))/2=h := by omega
  refine ⟨⟨by omega,by omega⟩,?_⟩
  simp only [Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_⟩ <;> omega

#print axioms decode_offsets
end
end Erdos722.SlopeLimit