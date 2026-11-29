import Green53ThreeZeroHammingWindow
import Green53MaskTrialMass

/-! # A successful closed mask produces a whole fibre in the actual sumset -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53ExactMedianCaps Green53MedianAffineBlocking Green53MedianQuotientThreshold Green53ThreeZeroHammingWindow
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem two_zero_word {n : ℕ} (x : Cube n) (two : (zeros x).card≤2) :
    x=1 ∨ (∃ j,x=1+unit_word j) ∨ ∃ i j,x=1+unit_word i+unit_word j := by
  classical
  by_cases one : (zeros x).card≤1
  · exact (small_zero_word x one).elim Or.inl (fun e => Or.inr (Or.inl e))
  obtain ⟨i,j,ne,eqn⟩ := card_eq_two.mp (show (zeros x).card=2 by omega)
  right; right; refine ⟨i,j,funext fun a => ?_⟩
  have bin : ∀ z:F,z=0 ∨ z=1 := by decide
  by_cases ai : a=i
  · subst a
    have hx : i∈zeros x := by simp [eqn]
    simpa [unit_word,Pi.single_apply,ne,ne.symm,ZModModule.add_self] using (mem_filter.mp hx).2
  by_cases aj : a=j
  · subst a
    have hx : j∈zeros x := by simp [eqn]
    simpa [unit_word,Pi.single_apply,ne,ne.symm,ZModModule.add_self] using (mem_filter.mp hx).2
  have nz : x a≠0 := fun h => by
    have hx : a∈zeros x := mem_filter.mpr ⟨mem_univ _,h⟩
    simpa [eqn,ai,aj] using hx
  simpa [unit_word,Pi.single_apply,ai,aj,Ne.symm ai,Ne.symm aj] using (bin _).resolve_left nz

theorem mask_flat {K n R d l : ℕ} (S : Fin K→Finset (Cube d)) (w : Cube d)
    (zero : ∀ i,0∈S i) (away : ∀ i,∀ ⦃x⦄,x∈S i → ∀ y∈S i,x+y≠w)
    (e : Cube n≃ₗ[F] Cube d×Cube l) (f : Fin l→Cube d) (b : Fin K→Frame n) (ok : frame_test S e f b)
    (good : exact_caps b) (rad : 2*(R+1)≤n+3) (admitted : R≤n/2+n/cap_scale K)
    (c : Fin K→Cube n) (T : Finset (Cube n)) (few : 2*T.card<2^(n/4)) : n-d≤radius_dimension b c R T := by
  let Q := (channel f).comp e.toLinearMap
  rw [radius_dimension,←omitted_complement]
  apply missing_dimension
  intro blocks
  obtain ⟨y,hy,read⟩ := blocks Q ((channel_onto f).comp e.surjective) w
  apply (mem_filter.mp hy).2
  apply (exact_sumset good c R admitted T few y).mpr
  intro i
  by_contra! bad
  have short : (zeros (b i y)).card≤2 := by omega
  have antipode : Q ((b i).symm 1)=0 := by rw [←sum_columns,map_sum]; exact (ok i).2.1
  have hit (j : Fin n) : Q (column (b i) j)∈S i := (ok i).1 j
  rcases two_zero_word (b i y) short with h|⟨j,h⟩|⟨j,k,h⟩
  · have r : y=(b i).symm 1 := by simpa using congrArg (b i).symm h
    rw [r,antipode] at read
    exact away i (zero i) 0 (zero i) (by simpa using read)
  · have r : y=(b i).symm 1+column (b i) j := by apply (b i).injective; simpa [column] using h
    rw [r,map_add,antipode,zero_add] at read
    exact away i (zero i) _ (hit j) (by simpa using read)
  · have r : y=(b i).symm 1+column (b i) j+column (b i) k := by apply (b i).injective; simpa [column] using h
    rw [r,map_add,map_add,antipode,zero_add] at read
    exact away i (hit j) _ (hit k) read

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.two_zero_word
#print axioms Green53CriticalPairCodimension.mask_flat
