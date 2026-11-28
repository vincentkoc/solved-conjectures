import Erdos478SpacingCertificate

/-! # A single certificate for both gap lengths and every separation scale -/
namespace Erdos478.PrimeSpacing
open Finset
noncomputable section

/-- The weight uses the two actual lengths and the distance between lower endpoints. -/
def pairWeight (k l t : ℕ) := (k*l)^2*(t+1)

def lightPair (p M : ℕ) : Prop :=
  ∃ i j k l : ℕ, Collision p i k ∧ Collision p j l ∧ i≤j ∧
    (i,k)≠(j,l) ∧ pairWeight k l (j-i)≤M

def jointCertificate (M : ℕ) :=
  ∏ k∈Icc 1 M, ∏ l∈Icc 1 M, ∏ t∈range (M/(k*l)^2), factor k l t

theorem jointCertificate_pos (M : ℕ) : 0<jointCertificate M :=
  prod_pos fun _ hk => prod_pos fun _ hl => prod_pos fun _ _ =>
    factor_pos (mem_Icc.mp hk).1 (mem_Icc.mp hl).1 _

theorem lightPair_mono {p M N : ℕ} (le : M≤N) (h : lightPair p M) : lightPair p N := by
  obtain ⟨i,j,k,l,a,b,ij,ne,small⟩ := h
  exact ⟨i,j,k,l,a,b,ij,ne,small.trans le⟩

theorem lightPair_dvd {p M : ℕ} (pr : p.Prime) (h : lightPair p M) : p∣jointCertificate M := by
  obtain ⟨i,j,k,l,a,b,ij,ne,small⟩ := h
  have pk := a.2.1
  have pl := b.2.1
  have pos : 0<(k*l)^2 := pow_pos (Nat.mul_pos pk pl) _
  have kl : k*l≤M := calc
    _≤(k*l)^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right _ (Nat.mul_pos pk pl)
    _≤pairWeight k l (j-i) := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    _≤_ := small
  have km : k∈Icc 1 M := mem_Icc.mpr ⟨pk,(Nat.le_mul_of_pos_right _ pl).trans kl⟩
  have lm : l∈Icc 1 M := mem_Icc.mpr ⟨pl,(Nat.le_mul_of_pos_left _ pk).trans kl⟩
  have tm : j-i∈range (M/(k*l)^2) := by
    apply mem_range.mpr
    apply (Nat.le_div_iff_mul_le pos).mpr
    simpa only [pairWeight,mul_comm] using small
  let row (k l : ℕ) := ∏ t∈range (M/(k*l)^2), factor k l t
  let slab (k : ℕ) := ∏ l∈Icc 1 M, row k l
  have first : p∣row k l := (oriented_divides pr a b ij ne).trans (dvd_prod_of_mem _ tm)
  exact (first.trans (dvd_prod_of_mem (row k) lm)).trans (dvd_prod_of_mem slab km)

#print axioms pairWeight
#print axioms lightPair
#print axioms jointCertificate
#print axioms jointCertificate_pos
#print axioms lightPair_mono
#print axioms lightPair_dvd
end
end Erdos478.PrimeSpacing
