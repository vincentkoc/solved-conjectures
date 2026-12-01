import HosoyaUniversalIndexMasks

/-! For a common residue modulus the entire profile is described by no
hit, or one residue at one divisor of that modulus. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Finset
open scoped Classical
noncomputable section

theorem mask_at_hit {ι : Type*} (F : (ι → ℕ) → ℕ) {m n : ℕ} [NeZero m]
    (hit : m∣lucasFibonacciSum n) (D : ℕ) :
    Mask F D m ↔ Represents F (D.gcd (fibonacciStepRank m 1)) n := by
  let Z := fibonacciStepRank m 1
  have phase (t : ℕ) : m∣lucasFibonacciSum t ↔ t ≡ n [MOD Z] := by
    simpa only [zero_add,one_mul] using upper_divisor_parameter_class (r:=0) (d:=1) (s:=n)
      (by simpa only [zero_add,one_mul] using hit) t
  constructor
  · rintro ⟨t,ht,x,hx⟩
    exact ⟨x,(hx.of_dvd (Nat.gcd_dvd_left D Z)).trans (((phase t).mp ht).of_dvd (Nat.gcd_dvd_right D Z))⟩
  · rintro ⟨x,hx⟩
    let t := Nat.chineseRemainder' hx
    exact ⟨t,(phase _).mpr t.property.2,x,t.property.1.symm⟩

abbrev Label (D : ℕ) := Option ((i : D.divisors) × Fin i.val)

theorem label_count (D : ℕ) : Fintype.card (Label D)=1+∑ i∈D.divisors,i := by
  simp [Label,Fintype.card_sigma,add_comm]
  exact Finset.sum_attach _ (fun i => i)

variable {ι κ : Type*} (F : κ → (ι → ℕ) → ℕ)

def labelProfile {D : ℕ} : Label D → κ → Prop
  | none => fun _ => False
  | some ⟨d,r⟩ => fun j => Represents (F j) d.val r.val

theorem mask_has_label {D p : ℕ} (dp : 0 < D) [NeZero p] :
    ∃ l : Label D,∀ j,Mask (F j) D p ↔ labelProfile F l j := by
  by_cases hit : ∃ n,p∣lucasFibonacciSum n
  · obtain ⟨n,hn⟩ := hit
    let d := D.gcd (fibonacciStepRank p 1)
    have pos : 0 < d := Nat.gcd_pos_of_pos_left _ dp
    let i : D.divisors := ⟨d,Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,dp.ne'⟩⟩
    refine ⟨some ⟨i,⟨n%d,Nat.mod_lt _ pos⟩⟩,fun j => (mask_at_hit (F j) hn D).trans ?_⟩
    change Represents _ d n ↔ Represents _ d (n%d)
    exact exists_congr fun x => ⟨fun h => h.trans (Nat.mod_modEq n d).symm,fun h => h.trans (Nat.mod_modEq n d)⟩
  · refine ⟨none,?_⟩
    intro j
    exact ⟨fun ⟨n,hn,_⟩ => hit ⟨n,hn⟩,False.elim⟩

#print axioms mask_at_hit
#print axioms label_count
#print axioms mask_has_label
end
end Arxiv.«2211.10788».FormIndexSupport
