import Green39UniformListProfile
import Green39MinimumProfileBounds

/-! # Simultaneous bounds for every order above a fixed cutoff -/

open Real Filter Topology Finset Green39MinimumProfileBounds Green39ListExpansionMinimum
open Green39UniformListProfile Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39SimultaneousOrderProfile

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def within (ε : ℝ) (h k : ℕ) (A : Finset G) : Prop :=
  ∀ r : ℕ, h≤r → (1-ε)*k*log k < minimum k r A ∧
    (minimum k r A:ℝ) ≤ min (Fintype.card G:ℝ) ((1+ε)*k*log k+(r:ℝ)*(k-1:ℕ))

def primeWithin {p : ℕ} [NeZero p] (ε : ℝ) (h k : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ r : ℕ, h≤r → min (p:ℝ) ((1-ε)*k*log k+(r:ℝ)*(k-1:ℕ)) ≤ minimum k r A ∧
    (minimum k r A:ℝ) ≤ min (p:ℝ) ((1+ε)*k*log k+(r:ℝ)*(k-1:ℕ))

private theorem nonempty_of_cover {A T : Finset G} (cov : A+T=univ) : A.Nonempty := by
  by_contra! empty
  have contains : (0:G)∈A+T := cov.symm ▸ mem_univ _
  simp [empty] at contains

private theorem budget {h k : ℕ} {ε : ℝ} (kp : 0<k) (ep : 0<ε)
    (save : (h+8:ℝ)≤(ε/4)*log k) :
    (⌈(1+ε/2)*k*log k⌉₊:ℝ)+6*k ≤ (1+ε)*k*log k ∧
    (1-ε)*k*log k+(h:ℝ)*(k-1:ℕ) ≤ (1-ε/4)*k*log k := by
  have ko : (1:ℝ)≤k := by exact_mod_cast kp
  have kr : (0:ℝ)≤k := by positivity
  have zpos := log_nonneg ko
  have ceil := Nat.ceil_lt_add_one (show 0≤(1+ε/2)*k*log k by positivity)
  have ample := mul_le_mul_of_nonneg_right save kr
  have hn := Nat.cast_nonneg (α:=ℝ) h
  have hk := mul_nonneg hn kr
  have hm : ((k-1:ℕ):ℝ)≤k := by exact_mod_cast Nat.sub_le k 1
  have hc := mul_le_mul_of_nonneg_left hm hn
  constructor <;> nlinarith only [ceil,ample,hk,ko,hc,mul_nonneg (mul_nonneg ep.le kr) zpos]

theorem all_of_regular {A : Finset G} {h k : ℕ} {ε : ℝ} (three : 3≤k) (ep : 0<ε)
    (save : (h+8:ℝ)≤(ε/4)*log k) (eq : (Fintype.card G).sqrt=k)
    (ok : regular h k (1-ε/4) (1+ε/2) A) : within ε h k A := by
  obtain ⟨clean,T,U,cov,ku,sz⟩ := ok
  have kp : 0<k := by omega
  have ne := nonempty_of_cover cov
  have fit : k≤Fintype.card G := eq ▸ Nat.sqrt_le_self _
  have lo := base_lower ne fit clean
  have hi := (budget kp ep save).1
  intro r hr
  have inc := monotone_order kp fit ne hr
  have raw := upper three eq cov ku sz r
  constructor
  · have z0 := log_nonneg (show (1:ℝ)≤k by exact_mod_cast kp)
    apply lt_of_le_of_lt _ (lo.trans_le (by exact_mod_cast inc))
    nlinarith only [mul_nonneg (mul_nonneg ep.le (Nat.cast_nonneg (α:=ℝ) k)) z0]
  · have cap1 := (le_min_iff.mp raw).1
    have cap2 := (le_min_iff.mp raw).2
    apply le_min (by exact_mod_cast cap1)
    have cast : (minimum k r A:ℝ) ≤ (⌈(1+ε/2)*k*log k⌉₊:ℝ)+(r:ℝ)*(k-1:ℕ)+6*k := by exact_mod_cast cap2
    linarith only [cast,hi]

theorem prime_of_regular {p k h : ℕ} [NeZero p] {A : Finset (ZMod p)} {ε : ℝ}
    (prime : p.Prime) (three : 3≤k) (ep : 0<ε) (save : (h+8:ℝ)≤(ε/4)*log k) (eq : p.sqrt=k)
    (ok : regular h k (1-ε/4) (1+ε/2) A) : primeWithin ε h k A := by
  have kp : 0<k := by omega
  have fit : k≤p := eq ▸ Nat.sqrt_le_self _
  obtain ⟨clean,T,U,cov,ku,sz⟩ := ok
  have ne := nonempty_of_cover cov
  intro r hr
  refine ⟨prime_lower prime kp fit ne hr clean (budget kp ep save).2,?_⟩
  simpa using (all_of_regular three ep save (by simpa using eq) ⟨clean,T,U,cov,ku,sz⟩ r hr).2

theorem uniform_profiles {ε η : ℝ} (ep : 0<ε) (small : ε<1) (positive : 0<η) :
    ∃ h : ℕ, 0<h ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G], (Fintype.card G).sqrt=k →
        chance (fun A : Finset G => ¬within ε h k A) k < η := by
  obtain ⟨h,hp,law⟩ := parameters ep small positive
  refine ⟨h,hp,?_⟩
  filter_upwards [law] with k event
  obtain ⟨three,save,prob⟩ := event
  intro G _ _ _ eq
  apply lt_of_le_of_lt (Green39TypicalDifferenceSet.chance_mono k ?_) (prob G eq)
  intro A bad good
  exact bad (all_of_regular three ep save eq good)

theorem uniform_prime_profiles {ε η : ℝ} (ep : 0<ε) (small : ε<1) (positive : 0<η) :
    ∃ h : ℕ, 0<h ∧ ∀ᶠ k : ℕ in atTop,
      ∀ p : ℕ, [NeZero p] → p.Prime → p.sqrt=k →
        chance (fun A : Finset (ZMod p) => ¬primeWithin ε h k A) k < η := by
  obtain ⟨h,hp,law⟩ := parameters.{0} ep small positive
  refine ⟨h,hp,?_⟩
  filter_upwards [law] with k event
  obtain ⟨three,save,prob⟩ := event
  intro p _ prime eq
  apply lt_of_le_of_lt (Green39TypicalDifferenceSet.chance_mono k ?_) (prob (ZMod p) (by simpa using eq))
  intro A bad good
  exact bad (prime_of_regular prime three ep save eq good)

#print axioms all_of_regular
#print axioms prime_of_regular
#print axioms uniform_profiles
#print axioms uniform_prime_profiles

end Green39SimultaneousOrderProfile
