import Green51BinaryPowerOrbitSections
import Green51FrobeniusOmissionMinimum

/-! # the sharp common omission count and rigidity at every Frobenius exponent -/

open scoped Pointwise

open Green51FibreBalance Green51FrobeniusCubicOrbit
open scoped Classical

namespace Green51PowerOrbitOptima

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [DecidableEq K]

theorem missing_periodic {I : Type*} [Fintype I] (m e : ℕ) (card : Fintype.card K=2^m)
    (u b z : I → K) : missing u b z (e+m)=missing u b z e := by
  unfold missing
  simp_rw [periodic m e card]

theorem counts_periodic (m e k : ℕ) (card : Fintype.card K=2^m) : counts K k (e+m)=counts K k e := by
  unfold counts
  simp_rw [missing_periodic m e card]

theorem original_minimum {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m) (k e : ℕ) :
    IsLeast (counts K k e)
      (bestSection K (2^(e+m)-3) k*(2^(e+m)-3).gcd (2^m-1)*2^(m-1)) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  let j := e+m-2
  have idx : j+2=e+m := by dsimp [j];omega
  have h := minimum dim odd k j
  rw [best_factor K (degree_pos j),card] at h
  simpa only [degree,idx,counts_periodic m e k card] using h

theorem original_anchor {m : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m) (k e : ℕ) :
    ∃ b : Option (Fin k) → K,IsLeast (counts K k e) (missing (fun _ => 1) b 0 e) := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  let j := e+m-2
  have idx : j+2=e+m := by dsimp [j];omega
  simpa only [idx,counts_periodic m e k card,missing_periodic m e card] using anchored_optimum dim odd k j

theorem original_leading {m k : ℕ} (dim : Module.finrank F K=m) (hm : 2 ≤ m) (odd : Odd m)
    (u b z : Option (Fin k) → K) (nu : ∀ i,u i≠0) (e : ℕ) (positive : 0 < missing u b z e)
    (opt : IsLeast (counts K k e) (missing u b z e)) (a b' : Option (Fin k)) : u a=u b' := by
  have card : Fintype.card K=2^m := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  let j := e+m-2
  have idx : j+2=e+m := by dsimp [j];omega
  apply necessary_leading dim odd u b z nu j _ _ a b'
  · simpa only [idx,missing_periodic m e card] using positive
  · simpa only [idx,counts_periodic m e k card,missing_periodic m e card] using opt

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.missing_periodic
#print axioms Green51PowerOrbitOptima.counts_periodic
#print axioms Green51PowerOrbitOptima.original_minimum
#print axioms Green51PowerOrbitOptima.original_anchor
#print axioms Green51PowerOrbitOptima.original_leading
