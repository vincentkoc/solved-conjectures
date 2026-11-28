import ThetaTernarySummandApproximation
import ThetaCharacterThree

/-! Exact conductor-three bias for a summand of an ordered ternary representation. -/
namespace Arxiv.«2501.03234».ThetaTernaryThreeBias
open Finset ThetaTernaryIncidence ThetaTernaryDeletion ThetaTernaryPacking ThetaCharacterThree
noncomputable section

private def rot (t : Triple) : Triple := (t.2.1,t.2.2,t.1)

private theorem rot_mem {A : Finset ℕ} {n : ℕ} {t : Triple} (ht : t∈triples A A A n) :
    rot t∈triples A A A n := by
  obtain ⟨ha,hb,hc,hs⟩ := mem.mp ht
  exact mem.mpr ⟨hb,hc,ha,by dsimp [rot];omega⟩

private theorem symmetry (A : Finset ℕ) (n : ℕ) (f : Triple → ℤ) :
    ∑ t∈triples A A A n,f t=∑ t∈triples A A A n,f (rot t) := by
  apply sum_bij' (fun t _ => rot (rot t)) (fun t _ => rot t)
    (fun _ ht => rot_mem (rot_mem ht)) (fun _ ht => rot_mem ht)
  all_goals intros;rfl

private theorem marks {a b c n : ℕ} (ha : a%3≠0) (hb : b%3≠0) (hc : c%3≠0)
    (hs : a+b+c=n) (hn : n%3≠0) : chi a+chi b+chi c=chi n := by
  unfold chi
  split_ifs <;> omega

/-- At a target prime to three, every unit triple has two entries with the target
character and one with its negative. Symmetry makes the mean of the first mark χ(n)/3. -/
theorem first (A : Finset ℕ) (n : ℕ) (hu : ∀ p∈A,p%3≠0) (hn : n%3≠0) :
    3*(∑ t∈triples A A A n,chi t.1)=((triples A A A n).card:ℤ)*chi n := by
  have h₁ := symmetry A n (fun t => chi t.1)
  have h₂ := symmetry A n (fun t => chi t.2.1)
  simp only [rot] at h₁ h₂
  have h : ∑ t∈triples A A A n,(chi t.1+chi t.2.1+chi t.2.2)=
      ∑ _t∈triples A A A n,chi n := by
    apply sum_congr rfl
    intro t ht
    obtain ⟨ha,hb,hc,hs⟩ := mem.mp ht
    exact marks (hu _ ha) (hu _ hb) (hu _ hc) hs hn
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←h₂,←h₁] at h
  linarith only [h]

#print axioms first
end
end Arxiv.«2501.03234».ThetaTernaryThreeBias
