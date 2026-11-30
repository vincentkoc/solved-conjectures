import Green39TranslatedMaskLaw
import Green39SparseWindowRate

/-! # Padding an unrestricted cover window to a common size -/

open Finset Real Green39PackedOffsetShadows Green39ThinExpansionHoles Green39TranslatedMaskLaw
open Green39WeightedSubsetAverage Green39IndependentSliceProbability Green39SparseWindowMass
open scoped Classical Pointwise

namespace Green39RegularWindowAbsence

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def survives (W J : Finset G) (r : ℕ) := passes W (W \ J) r

theorem pad (A W V J : Finset G) (sub : W⊆V) (r : ℕ) :
    survives W J r A → survives V J r A := by
  intro all y sparseV
  apply all y
  have near : centres A W y ⊆ centres A V y := inter_subset_inter_left (image_subset_image sub)
  refine ⟨?_,(card_le_card near).trans sparseV.2⟩
  intro a ha
  have mem := (lens_iff.mp (sparseV.1 (near ha)))
  exact lens_iff.mpr (mem_sdiff.mpr ⟨lens_iff.mp (mem_inter.mp ha).2,(mem_sdiff.mp mem).2⟩)

theorem bound [Fintype G] (W J : Finset G) {l c r k : ℕ} (small : W.card≤l)
    (space : l≤Fintype.card G) (lp : 0<l) (cost : J.card≤c)
    {s t η : ℝ} (sp : 0<s) (tp : 0<t) (norm : s+t=1)
    (mean : (Fintype.card G:ℝ)*s=k) (fit : k≤Fintype.card G)
    (mass : η ≤ ((l-c).choose r:ℝ)*s^r*t^(l-r)) :
    chance (survives W J r) k ≤ ((Fintype.card G:ℝ)+1)*exp (-η*((Fintype.card G:ℝ)/l)) := by
  classical
  obtain ⟨V,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ W) small (by simpa using space)
  have cap : l-c ≤ (V \ J).card := (Nat.sub_le_sub_left cost l).trans (eq ▸ le_card_sdiff J V)
  have lo : η ≤ (((V \ J).card.choose r:ℕ):ℝ)*s^r*t^(V.card-r) := by
    rw [eq]
    apply mass.trans
    gcongr
  have per := regular V (V \ J) (eq ▸ lp) sdiff_subset r sp tp norm lo
  rw [eq] at per
  have up := Green39BernoulliSliceComparison.compare (survives V J r) (p:=s) (q:=t) sp tp norm mean fit
  exact (Green39TypicalDifferenceSet.chance_mono k (fun A => pad A W V J sub r)).trans
    (up.trans (mul_le_mul_of_nonneg_left per (by positivity)))

#print axioms pad
#print axioms bound

end Green39RegularWindowAbsence
