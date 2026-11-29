import Green51IntegerDirectionLoads
import Green51QuotientCircuitCoordinates
import Green51CircuitCosetSections
import Green51DominantCircuitDirections

/-! # A dyadic integrality obstruction for all odd circuits of rare directions -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularHyperplanes Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51CircuitQuantization

theorem coset_loads {n h t : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n)
    (A : Finset (Cube n)) {B : Finset (Cube h)} (cb : ShortestOddCircuit B B)
    (full : Submodule.span F (B : Set (Cube h))=⊤) {L : ℕ}
    (cap : ∀ d∈B, (errors A (e (0,d)) 1).card≤L) :
    ∃ f : Cube t → B, (2:ℝ)^h*∑ d : B, |(B.card:ℝ)*(bucket f d).card-(2:ℝ)^t| ≤
      5*B.card*((B.card:ℝ)*L-(2:ℝ)^t*2^h) := by
  classical
  let a (y : Cube t) (d : B) : ℝ := (errors (sectionAt e A y) d.val 1).card
  have choose (y : Cube t) : ∃ d : B, 5*(2^h:ℝ)≤3*(∑ i:B, a y i)+2*a y d := by
    obtain ⟨d,hd,big⟩ := dominant (sectionAt e A y) cb full
    refine ⟨⟨d,hd⟩,?_⟩
    have eq : (∑ i:B, a y i)=(total (sectionAt e A y) B:ℝ) := by
      change (∑ i:B, ((errors (sectionAt e A y) i.val 1).card:ℝ))=_
      rw [sum_coe_sort B (fun x => ((errors (sectionAt e A y) x 1).card:ℝ))]
      simp [total]
    rw [eq]
    dsimp only [a]
    exact_mod_cast big
  choose f hf using choose
  have columns (d : B) : ∑ y,a y d ≤ L := by
    have h := (section_errors e A d.val).trans_le (cap _ d.property)
    dsimp [a]
    exact_mod_cast h
  have row (y : Cube t) (i : B) : a y i≤2^h := by
    have cnt := card_le_univ (errors (sectionAt e A y) i.val 1)
    have lo : (errors (sectionAt e A y) i.val 1).card≤2^h := by simpa [Green50Downsets.Cube,Green53ParityThreshold.F] using cnt
    dsimp [a]
    exact_mod_cast lo
  have z := loads f a (S:=(2:ℝ)^h) (L:=(L:ℝ)) (by positivity)
    (fun _ _ => Nat.cast_nonneg _) row columns hf
  refine ⟨f,?_⟩
  simpa [Green50Downsets.Cube,Green53ParityThreshold.F] using z

theorem circuit_loads {n : ℕ} (A : Finset (Cube n)) {C D : Finset (Cube n)} (c : ShortestOddCircuit D C)
    {L : ℕ} (cap : ∀ d∈C, (errors A d 1).card≤L) :
    ∃ h t : ℕ, h+1=C.card ∧ t+h=n ∧ ∃ B : Finset (Cube h), B.card=C.card ∧
      ∃ f : Cube t → B, (2:ℝ)^h*∑ d : B, |(C.card:ℝ)*(bucket f d).card-(2:ℝ)^t| ≤
        5*C.card*((C.card:ℝ)*L-(2:ℝ)^n) := by
  obtain ⟨h,t,rank,dims,e,B,cb,top,image⟩ := coordinates c
  have size : B.card=C.card := by rw [←image,card_map]
  have bound (d : Cube h) (hd : d∈B) : (errors A (e (0,d)) 1).card≤L :=
    cap _ (image ▸ mem_map.mpr ⟨d,hd,rfl⟩)
  obtain ⟨f,hf⟩ := coset_loads e A cb top bound
  refine ⟨h,t,rank,dims,B,size,f,?_⟩
  rw [←size,←dims,pow_add]
  exact hf

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.coset_loads
#print axioms Green51CircuitQuantization.circuit_loads
