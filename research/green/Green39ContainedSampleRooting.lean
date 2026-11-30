import Green39AdaptivePrivateBins

/-! # Rooted transfer for subcovers selected from a prescribed support -/

open Finset Green39CompositionPolyaStep Green39SliceExtensions Green39TranslationRooting
open Green39CyclicGapLaw Green39IndependentSliceProbability Green39DirectedGapMarks
open scoped Classical Pointwise

namespace Green39ContainedSampleRooting

def within {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (B : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ T ⊆ S, T.card ≤ B ∧ A+T=univ

theorem invariant {p : ℕ} [NeZero p] (S : Finset (ZMod p)) (B : ℕ) (z : ZMod p) (A : Finset (ZMod p))
    (h : within S B A) : within S B (shift z A) := by
  obtain ⟨T,sub,small,cover⟩ := h
  refine ⟨T,sub,small,eq_univ_of_forall fun x => ?_⟩
  have hx : x-z ∈ A+T := cover ▸ mem_univ _
  obtain ⟨a,ha,t,ht,e⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨a+z,mem_image.mpr ⟨a,ha,rfl⟩,t,ht,by linear_combination e⟩

theorem invariant_bound {p k : ℕ} [NeZero p] (kp : 0<k) (fit : k≤p) (E : Finset (ZMod p) → Prop)
    (preserved : ∀ z A, E A → E (shift z A))
    (P : (Fin k →₀ ℕ) → Prop)
    (necessary : ∀ A : {A : Finset (ZMod p) // A.card=k ∧ 0∈A},
      E A.1 → P (coordinates fit A).1) :
    chance E k ≤
      (((layer (Fin k) (p-k)).filter P).card:ℝ)/(layer (Fin k) (p-k)).card := by
  classical
  let R := good (fun A : Finset (ZMod p) => E A ∧ 0∈A) k
  let S := (layer (Fin k) (p-k)).filter P
  let root (A : R) : {A : Finset (ZMod p) // A.card=k ∧ 0∈A} :=
    ⟨A.1,(mem_good.mp A.2).1,(mem_good.mp A.2).2.2⟩
  let read (A : R) : S := ⟨(coordinates fit (root A)).1,mem_filter.mpr
    ⟨(coordinates fit (root A)).2,necessary (root A) (mem_good.mp A.2).2.1⟩⟩
  have inj : Function.Injective read := by
    intro x y eq
    have coords := congrArg (fun z : S => z.1) eq
    have e : coordinates fit (root x)=coordinates fit (root y) := Subtype.ext coords
    have samples := congrArg (fun z : {A : Finset (ZMod p) // A.card=k ∧ 0∈A} => z.1)
      ((coordinates fit).injective e)
    exact Subtype.ext samples
  have card : R.card ≤ S.card := card_le_card_of_injective inj
  have count := root_count E k preserved
  rw [ZMod.card] at count
  change _=p*R.card at count
  have pop := Green39CyclicPunctureFrequency.population kp fit
  change p.choose k * k = p*(layer (Fin k) (p-k)).card at pop
  have : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  rw [chance,ZMod.card,div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos fit)
    (by exact_mod_cast pos (I:=Fin k) (p-k))]
  suffices cross : (good E k).card*(layer (Fin k) (p-k)).card ≤ S.card*p.choose k by
    exact_mod_cast cross
  apply (Nat.mul_le_mul_right_iff kp).mp
  calc
    _ = (p*R.card)*(layer (Fin k) (p-k)).card := by rw [←count]; ring
    _ ≤ (p*S.card)*(layer (Fin k) (p-k)).card := by gcongr
    _ = S.card*(p.choose k*k) := by rw [pop]; ring
    _ = _ := by ring


#print axioms invariant
#print axioms invariant_bound

end Green39ContainedSampleRooting
