import Green51CircuitCosetSections
import Green51HalfDensityEdgeCounts
import Green51DominantCircuitDirections

/-! # Mass and direction counts in the sections of a binary cube -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51PopularHyperplanes Green51CircuitQuantization Green51GirthFrame Green53ParityThreshold Module
open scoped Classical
namespace Green51SharpLoss

theorem section_mass {n h t : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) (A : Finset (Cube n)) :
    ∑ y, (sectionAt e A y).card=A.card := by
  let I (x : Cube n) := if x∈A then 1 else 0
  have row (y) : (sectionAt e A y).card = ∑ x : Cube h, I (e (y,x)) := by simp only [sectionAt,card_filter,I]
  simp_rw [row]
  rw [←Fintype.sum_prod_type (fun p : Cube t × Cube h => I (e p))]
  have perm : (∑ p, I (e p))=∑ x, I x := Equiv.sum_comp e.toEquiv I
  rw [perm]
  simp [I]

theorem section_pairs {n h t : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) (A : Finset (Cube n)) (b : Cube h) :
    ∑ y, (representatives (sectionAt e A y) b).card=(representatives A (e (0,b))).card := by
  let I (x : Cube n) := if x∈A ∧ e (0,b)+x∈A then 1 else 0
  have each (y : Cube t) (x : Cube h) : e (y,b+x)=e (0,b)+e (y,x) := by rw [←map_add];simp
  have row (y) : (representatives (sectionAt e A y) b).card=∑ x : Cube h, I (e (y,x)) := by
    simp only [representatives,sectionAt,filter_filter,mem_filter,mem_univ,true_and,card_filter,I,each]
  simp_rw [row]
  rw [←Fintype.sum_prod_type (fun p : Cube t × Cube h => I (e p))]
  have perm : (∑ p, I (e p))=∑ x, I x := Equiv.sum_comp e.toEquiv I
  rw [perm]
  change (∑ x, I x)=_
  have eq : univ.filter (fun x : Cube n => x∈A ∧ e (0,b)+x∈A)=representatives A (e (0,b)) := by
    ext x; simp [representatives]
  calc
    _ = (univ.filter (fun x : Cube n => x∈A ∧ e (0,b)+x∈A)).card := by rw [card_filter]
    _ = _ := congrArg Finset.card eq

theorem total_error_mass {n h t : ℕ} (e : (Cube t × Cube h) ≃ₗ[F] Cube n) (A : Finset (Cube n))
    (B : Finset (Cube h)) {L : ℕ} (cap : ∀ b∈B,(errors A (e (0,b)) 1).card≤L) :
    ∑ y, total (sectionAt e A y) B≤B.card*L := by
  unfold total
  rw [sum_comm]
  simpa [section_errors,nsmul_eq_mul] using
    (sum_le_sum (s:=B) (fun b hb => (section_errors e A b).trans_le (cap b hb)))

theorem coset_capacity {n h t : ℕ} (dims : t+h=n) (e : (Cube t × Cube h) ≃ₗ[F] Cube n) (A : Finset (Cube n))
    {B : Finset (Cube h)} (cb : ShortestOddCircuit B B) (full : Submodule.span F (B : Set (Cube h))=⊤)
    {L : ℕ} (cap : ∀ b∈B,(errors A (e (0,b)) 1).card≤L) : 5*2^n≤(3*B.card+2*2^t)*L := by
  have row (y : Cube t) : 5*2^h≤3*total (sectionAt e A y) B+2*L := by
    obtain ⟨b,hb,near⟩ := dominant (sectionAt e A y) cb full
    have bound := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans_eq (section_errors e A b)
    exact near.trans (by have le := bound.trans (cap b hb);omega)
  have all := sum_le_sum (s:=univ) (fun y _ => row y)
  simp only [sum_const,card_univ,Fintype.card_pi,Finset.prod_const,Fintype.card_fin,ZMod.card,
    sum_add_distrib,←mul_sum,nsmul_eq_mul,Green50Downsets.Cube] at all
  have h := total_error_mass e A B cap
  rw [←dims,pow_add]
  nlinarith only [all,h]

end Green51SharpLoss

#print axioms Green51SharpLoss.section_mass
#print axioms Green51SharpLoss.section_pairs
#print axioms Green51SharpLoss.total_error_mass
#print axioms Green51SharpLoss.coset_capacity
