import Green47NonsquareProgressions
import Green47FiniteOutlierCertificates
import Green47LocalSquareDeficit

/-! A strict majority of fixed nonsquare labels forces a deficit on every
large prime in one reduced progression. -/

namespace Green47ProgressionDeficits

open Filter Finset Green47NonsquareProgressions Green47FiniteOutlierCertificates
  Green47LocalSquareDeficit

def capped (S : Set ℤ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, (@footprint S p ⟨hp.ne_zero⟩).card ≤ (p+1)/2

def meets (S : Set ℤ) (h : ℕ) : Prop :=
  ∀ M r : ℕ, 0 < M → r.Coprime M → ∀ N : ℕ, ∃ p > N, ∃ hp : p.Prime,
    p ≡ r [MOD M] ∧ @missing S p ⟨hp.ne_zero⟩ ≤ h

theorem charge {p : ℕ} [Fact p.Prime] (odd : p≠2) (S : Set ℤ) (B : Finset ℤ)
    (sub : (B:Set ℤ) ⊆ S) (inject : Set.InjOn (fun a : ℤ => (a:ZMod p)) (B:Set ℤ))
    (negative : ∀ a∈B, ¬IsSquare (a:ZMod p))
    (cap : (footprint S p).card ≤ (p+1)/2) : B.card ≤ missing S p+1 := by
  classical
  let R := B.image (fun a : ℤ => (a:ZMod p))
  have cardR : R.card=B.card := card_image_of_injOn inject
  have inside : R ⊆ footprint S p := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_footprint.mpr ⟨a,sub ha,rfl⟩
  have out (x : ZMod p) (hx : x∈R) : ¬IsSquare x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact negative a ha
  simpa only [cardR] using count odd S R inside out cap

theorem obstruction (S : Set ℤ) (cap : capped S) (D : Finset ℤ)
    (sub : (D:Set ℤ) ⊆ S) (ne : D.Nonempty) (ns : ∀ a∈D, ¬IsSquare a) :
    ∃ M r : ℕ, 0 < M ∧ r.Coprime M ∧ ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      p ≡ r [MOD M] → D.card < 2*(@missing S p ⟨hp.ne_zero⟩+1) := by
  classical
  obtain ⟨M,r,hM,hr,B,hB,size,neg⟩ := progression D ne ns
  refine ⟨M,r,hM,hr,?_⟩
  filter_upwards [cap,injective_eventually B,eventually_gt_atTop 2] with p small inject large
  intro pp cls
  let : Fact p.Prime := ⟨pp⟩
  have h := charge (by omega : p≠2) S B (fun _ ha => sub (hB ha)) inject
    (neg p pp cls) (small pp)
  omega

theorem at_most (S : Set ℤ) (h : ℕ) (cap : capped S) (dense : meets S h) :
    {a∈S | ¬IsSquare a}.Finite ∧ {a∈S | ¬IsSquare a}.ncard ≤ 2*h+1 := by
  apply finite_bound
  intro D sub
  by_cases ne : D.Nonempty
  · obtain ⟨M,r,hM,hr,ob⟩ := obstruction S cap D (fun _ ha => (sub ha).1) ne
      (fun _ ha => (sub ha).2)
    obtain ⟨N,bound⟩ := eventually_atTop.mp ob
    obtain ⟨p,hp,pp,cls,small⟩ := dense M r hM hr N
    have strict := bound p hp.le pp cls
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp

theorem meets_of_eventually (S : Set ℤ) (h : ℕ)
    (all : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, @missing S p ⟨hp.ne_zero⟩ ≤ h) :
    meets S h := by
  obtain ⟨N,bound⟩ := eventually_atTop.mp all
  intro M r hm hr K
  obtain ⟨p,hp,pp,cls⟩ := Nat.forall_exists_prime_gt_and_modEq (max K N) hm.ne' hr
  exact ⟨p,(le_max_left ..).trans_lt hp,pp,cls,bound p ((le_max_right ..).trans hp.le) pp⟩

end Green47ProgressionDeficits

#print axioms Green47ProgressionDeficits.capped
#print axioms Green47ProgressionDeficits.meets
#print axioms Green47ProgressionDeficits.charge
#print axioms Green47ProgressionDeficits.obstruction
#print axioms Green47ProgressionDeficits.at_most
#print axioms Green47ProgressionDeficits.meets_of_eventually
