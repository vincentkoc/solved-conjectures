import Green51CircuitSignPatterns
import Green51AffineHyperplaneFibres
import Green51RoundedAddressInputs

/-! # Detection of every linear hyperplane by an embedded odd circuit -/

open scoped Pointwise

open Finset Green50Downsets Green51GirthFrame Green51PopularHyperplanes Green53ParityThreshold Module
open scoped Classical
namespace Green51FoldedBalance

theorem hits {n h : ℕ} {C : Finset (Cube h)} (c : ShortestOddCircuit C C) (e : Cube h →ₗ[F] Cube n)
    (H : Submodule F (Cube n)) (high : n≤finrank F H+1) : ∃ v∈C,e v∈H := by
  have cap := Submodule.finrank_le H
  rw [finrank_fin_fun] at cap
  have some : C.Nonempty := by obtain ⟨j,odd⟩ := c.2.1;apply card_pos.mp;omega
  by_cases eq : finrank F H=n
  · have top := Submodule.eq_top_of_finrank_eq (show finrank F H=finrank F (Cube n) by rw [finrank_fin_fun,eq])
    obtain ⟨v,hv⟩ := some
    exact ⟨v,hv,by rw [top];trivial⟩
  · obtain ⟨f,_,ker⟩ := Green51BoundaryPairs.codimension_one_form H (by rw [finrank_fin_fun];change finrank F H+1=n;omega)
    obtain ⟨j,odd⟩ := odd_zeros c (f.comp e)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<(zeros C (f.comp e)).card by omega)
    obtain ⟨mem,zero⟩ := mem_filter.mp hv
    exact ⟨v,mem,ker ▸ (show e v∈f.ker from LinearMap.mem_ker.mpr zero)⟩

end Green51FoldedBalance

#print axioms Green51FoldedBalance.hits
