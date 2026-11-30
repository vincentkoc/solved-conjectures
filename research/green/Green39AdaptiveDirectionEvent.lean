import Green39PrimeDirectionTails

/-! # Relating a successful direction to Green's adaptive predicate -/

open Finset Filter Topology Real Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39AdaptiveProgressionFraction Green39ExceptionalWindowPairs Green39DirectedGapMarks
open Green39SliceExtensions Green39IndependentSliceProbability Green39PrimeDirectionTails
open Green39DirectionFrequency
open scoped Classical Pointwise

namespace Green39AdaptiveDirectionEvent

def wins {p : ℕ} [NeZero p] (m : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ d : ZMod p, d≠0 ∧ A+progression d m=univ

theorem increasing {p : ℕ} [NeZero p] (m : ℕ) {A B : Finset (ZMod p)} (sub : A⊆B) :
    wins m A → wins m B := by
  rintro ⟨d,nz,full⟩
  exact ⟨d,nz,eq_univ_of_forall (fun x =>
    (add_subset_add sub (Subset.rfl : progression d m⊆progression d m)) (full ▸ mem_univ x))⟩

theorem positive {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {m : ℕ} (h : 0<covers m A) :
    wins m A := by
  by_contra no
  have zero : hits (directions p) (fun d S => S+progression d m=univ) A=0 := by
    apply sum_eq_zero
    intro d hd
    have fails : A+progression d m≠univ := fun eq => no ⟨d,(mem_erase.mp hd).1,eq⟩
    simp [Green39IndependentHitting.mark,fails]
  simp [covers,zero] at h

noncomputable def probability (γ c : ℝ) (p : Prime) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (wins (p:=p.val) (width γ c p)) (K p)

private theorem push {X : Type*} [Fintype X] (k : ℕ) {P Q : Finset X → Prop}
    (h : ∀ A,P A → Q A) : chance P k≤chance Q k := by
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show good P k⊆good Q k from fun A ha =>
    mem_good.mpr ⟨(mem_good.mp ha).1,h A (mem_good.mp ha).2⟩)

theorem transfer (γ c : ℝ) (x : Prime → ℝ) (pos : ∀ p,0<x p) (p : Prime) :
    selected γ c x p≤probability γ c p ∧
    probability γ c p≤(Green39.proportionCoverable p.val (K p) (width γ c p):ℝ) ∧
    (Green39.proportionCoverable p.val (K p) (width γ c p):ℝ)≤1 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have fit : K p≤p.val := Nat.sqrt_le_self _
  rw [source_proportion fit]
  constructor
  · apply push
    intro A le;exact positive ((pos p).trans_le le)
  constructor
  · apply push
    rintro A ⟨d,_,full⟩
    exact ⟨progression d _,(card_image_le.trans_eq (card_range _)),full⟩
  · let P := fun A : Finset (ZMod p.val) => ∃ T : Finset (ZMod p.val), T.card≤width γ c p ∧ A+T=univ
    have legal : K p≤Fintype.card (ZMod p.val) := by rwa [ZMod.card]
    have sum := Green39SharpAffineHoles.complement_chance legal P
    have non : 0≤chance (fun A => ¬P A) (K p) := by unfold chance;positivity
    change chance P (K p)≤1
    linarith only [non,sum]

#print axioms transfer

end Green39AdaptiveDirectionEvent
