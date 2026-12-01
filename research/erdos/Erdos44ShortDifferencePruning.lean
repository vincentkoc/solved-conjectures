import FormalConjectures.ErdosProblems.«44»

/-! Initial differences forbid at most one ordered pair of distinct new
elements per nonzero signed difference. Removing one endpoint suffices. -/

open Finset

namespace Erdos44ShortDifferencePruning

def forbidden (A S : Finset ℕ) : Finset (ℕ×ℕ) :=
  S.offDiag.filter (fun v => ∃ a∈A, ∃ b∈A, a+v.1=b+v.2)

def badEnds (A S : Finset ℕ) : Finset ℕ := (forbidden A S).image Prod.fst

theorem count_forbidden (A S : Finset ℕ) (sid : IsSidon (S:Set ℕ)) :
    (forbidden A S).card ≤ A.card^2 := by
  classical
  let X := forbidden A S
  have pick (v : ℕ×ℕ) (h : v∈X) : ∃ w : ℕ×ℕ, w∈A×ˢA ∧ w.1+v.1=w.2+v.2 := by
    obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp h).2
    exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,eq⟩
  let f := fun v : ℕ×ℕ => if h : v∈X then (pick v h).choose else (0,0)
  have spec (v : ℕ×ℕ) (h : v∈X) : f v∈A×ˢA ∧ (f v).1+v.1=(f v).2+v.2 := by
    simpa only [f,dif_pos h] using (pick v h).choose_spec
  have h : X.card ≤ (A×ˢA).card := by
    apply card_le_card_of_injOn f (fun v hv => (spec v hv).1)
    intro v hv w hw eq
    have vdata := mem_offDiag.mp (mem_filter.mp hv).1
    have wdata := mem_offDiag.mp (mem_filter.mp hw).1
    have vo := (spec v hv).2
    have wo := (spec w hw).2
    rw [eq] at vo
    have ed : v.1+w.2=w.1+v.2 := by omega
    rcases sid _ vdata.1 _ wdata.1 _ wdata.2.1 _ vdata.2.1 ed with ⟨a,b⟩ | ⟨a,_⟩
    · exact Prod.ext a b.symm
    · exact (vdata.2.2 a).elim
  simpa only [card_product,sq] using h

theorem count_bad (A S : Finset ℕ) (sid : IsSidon (S:Set ℕ)) : (badEnds A S).card≤A.card^2 :=
  card_image_le.trans (count_forbidden A S sid)

theorem mixed_unique (A S : Finset ℕ) {a b x y : ℕ} (ha : a∈A) (hb : b∈A)
    (hx : x∈S\badEnds A S) (hy : y∈S\badEnds A S) (eq : a+x=b+y) : a=b ∧ x=y := by
  by_cases e : x=y
  · exact ⟨by omega,e⟩
  · exfalso
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,e⟩,a,ha,b,hb,eq⟩,rfl⟩)

end Erdos44ShortDifferencePruning
