import Green68ShearedParabolaChords

/-! At most one sheared parabola can contribute a double intersection to a fixed nonvertical line. -/
namespace Green68SlopeIntervalSeparation
open Finset Green68ShearedParabolaChords

def sectionAt (p M i : ℕ) (a b : ZMod p) : Finset ℕ :=
  (Icc 1 M).filter fun x => ordinate ((2*M*i:ℕ):ZMod p) (x:ZMod p)=a*x+b

theorem cast_injective {p M x y : ℕ} (mp : M < p) (xm : x ≤ M) (ym : y ≤ M)
    (eqn : (x:ZMod p)=y) : x=y := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp eqn
  change x%p=y%p at h
  rwa [Nat.mod_eq_of_lt (xm.trans_lt mp),Nat.mod_eq_of_lt (ym.trans_lt mp)] at h

theorem at_most_two {p M : ℕ} [Fact p.Prime] (mp : M < p) (i : ℕ) (a b : ZMod p) :
    (sectionAt p M i a b).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp h
  obtain ⟨xm,xe⟩ := mem_filter.mp hx
  obtain ⟨ym,ye⟩ := mem_filter.mp hy
  obtain ⟨zm,ze⟩ := mem_filter.mp hz
  have X := (mem_Icc.mp xm).2
  have Y := (mem_Icc.mp ym).2
  have Z := (mem_Icc.mp zm).2
  exact yz (cast_injective mp Y Z (third (fun h => xy (cast_injective mp X Y h))
    (fun h => xz (cast_injective mp X Z h)) xe ye ze))

theorem double_index {p M s i j : ℕ} [Fact p.Prime] (mp : M < p) (budget : 2*M*s < p)
    (hi : i < s) (hj : j < s) {a b : ZMod p}
    (di : 1 < (sectionAt p M i a b).card) (dj : 1 < (sectionAt p M j a b).card) : i=j := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp di
  obtain ⟨v,hv,w,hw,vw⟩ := one_lt_card.mp dj
  obtain ⟨hx,xe⟩ := mem_filter.mp hx
  obtain ⟨hy,ye⟩ := mem_filter.mp hy
  obtain ⟨hv,ve⟩ := mem_filter.mp hv
  obtain ⟨hw,we⟩ := mem_filter.mp hw
  obtain ⟨x1,xM⟩ := mem_Icc.mp hx
  obtain ⟨y1,yM⟩ := mem_Icc.mp hy
  obtain ⟨v1,vM⟩ := mem_Icc.mp hv
  obtain ⟨w1,wM⟩ := mem_Icc.mp hw
  have h₁ := secant (fun h => xy (cast_injective mp xM yM h)) xe ye
  have h₂ := secant (fun h => vw (cast_injective mp vM wM h)) ve we
  apply band_unique budget hi hj x1 y1 v1 w1 xM yM vM wM
  simpa only [Nat.cast_add] using h₁.symm.trans h₂

theorem total {p M s : ℕ} [Fact p.Prime] (mp : M < p) (budget : 2*M*s < p) (a b : ZMod p) :
    ∑ i ∈ range s,(sectionAt p M i a b).card ≤ s+1 := by
  by_cases ex : ∃ i ∈ range s, 1 < (sectionAt p M i a b).card
  · obtain ⟨i,hi,di⟩ := ex
    have each (j : ℕ) (hj : j∈range s) :
        (sectionAt p M j a b).card ≤ 1+(if j=i then 1 else 0) := by
      split_ifs with h
      · exact at_most_two mp j a b
      · by_contra! d
        exact h (double_index mp budget (mem_range.mp hj) (mem_range.mp hi) (by simpa using d) di)
    exact (sum_le_sum each).trans_eq (by simp [sum_add_distrib,hi])
  · push Not at ex
    exact (sum_le_sum ex).trans (by simp)

#print axioms Green68SlopeIntervalSeparation.sectionAt
#print axioms Green68SlopeIntervalSeparation.cast_injective
#print axioms Green68SlopeIntervalSeparation.at_most_two
#print axioms Green68SlopeIntervalSeparation.double_index
#print axioms Green68SlopeIntervalSeparation.total
end Green68SlopeIntervalSeparation
