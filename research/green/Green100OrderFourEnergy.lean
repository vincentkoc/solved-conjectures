import Green100ExponentialGraphExpansion
import FormalConjectures.GreensOpenProblems.«100»

/-! The original order-four witness is a function. Its fourth iterate
supplies a two-sided inverse and the same function has low graph energy.
This gives an equivalent strengthening of the pinned implication. -/

open Finset Green100DifferenceLabels Green100GraphDifferenceEnergy
  Green100EndomorphismErrors Green100ExponentialGraphExpansion

namespace Green100OrderFourEnergy

def fourEquiv {n : ℕ} (f : ZMod n → ZMod n) (four : ∀ x,f (f (f (f x)))=x) :
    ZMod n ≃ ZMod n :=
  ⟨f,fun x => f (f (f x)),four,four⟩

def twice {n : ℕ} : ZMod n →+ ZMod n := AddMonoidHom.id _ + AddMonoidHom.id _

theorem error_count {n : ℕ} [NeZero n] (f : ZMod n ≃ ZMod n) :
    (errors (shift f) twice).card + Set.ncard {x | f (x+1)=2*f x}=n := by
  classical
  let bad : Finset (ZMod n) := univ.filter (fun x => f (x+1)≠2*f x)
  have eb : bad.card=(errors (shift f) twice).card := by
    apply card_equiv f
    intro x
    simp [bad,errors,shift,twice,two_mul]
  have hz : {x | f (x+1)=2*f x}=(↑(badᶜ) : Set (ZMod n)) := by
    ext x
    simp [bad]
  rw [←eb,hz,Set.ncard_coe_finset,card_compl,ZMod.card]
  have h := card_le_univ bad
  rw [ZMod.card] at h
  omega

theorem witness_energy {n : ℕ} [NeZero n] (hn : 1 < n) (ε : ℝ) (f : ZMod n ≃ ZMod n)
    (good : (1-ε)*n ≤ (Set.ncard {x | f (x+1)=2*f x}:ℝ)) :
    ((graph f).addEnergy (graph f):ℝ) ≤ 3*ε*(n:ℝ)^3 := by
  have cap := graph_energy_defects hn f twice
  have ec := error_count f
  have b : ((errors (shift f) twice).card:ℝ) ≤ ε*n := by
    have eqr : ((errors (shift f) twice).card:ℝ) + (Set.ncard {x | f (x+1)=2*f x}:ℝ) = n := by exact_mod_cast ec
    linarith
  have upper : (graph f).addEnergy (graph f) ≤ 3*(errors (shift f) twice).card*n^2 := by omega
  have ur : ((graph f).addEnergy (graph f):ℝ) ≤ 3*((errors (shift f) twice).card:ℝ)*(n:ℝ)^2 := by
    exact_mod_cast upper
  calc
    _ ≤ _ := ur
    _ ≤ 3*(ε*n)*(n:ℝ)^2 := by gcongr
    _ = _ := by ring

theorem canonical_iff : (type_of% @Green100.green_100.variants.helfgott_juschenko) ↔
    (Green100.IsSofic Green100.HigmanGroup → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) [NeZero n],
      N≤n → n.Coprime 2 → ∃ f : ZMod n ≃ ZMod n,
        (1-ε)*n ≤ Set.ncard {x | f (x+1)=2*f x} ∧
        (∀ x,f (f (f (f x)))=x) ∧
        ((graph f).addEnergy (graph f):ℝ) ≤ 3*ε*(n:ℝ)^3) := by
  constructor
  · intro source sofic ε hp
    obtain ⟨N,hN⟩ := source sofic ε hp
    refine ⟨max N 2,?_⟩
    intro n _ hn odd
    have hn' : 1 < n := by omega
    obtain ⟨f,hf,h4⟩ := hN n (by omega) odd
    exact ⟨fourEquiv f h4,hf,h4,witness_energy hn' ε (fourEquiv f h4) hf⟩
  · intro strong sofic ε hp
    obtain ⟨N,hN⟩ := strong sofic ε hp
    refine ⟨N,?_⟩
    intro n hn odd
    let _ : NeZero n := ⟨fun hz => by subst n; norm_num at odd⟩
    obtain ⟨f,hf,h4,_⟩ := hN n hn odd
    exact ⟨f,hf,h4⟩

end Green100OrderFourEnergy
