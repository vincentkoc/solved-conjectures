import Green33RecoveryChecksum
import Green33RecoveryPartners
import Green33RecoveryNormalized
import Green33KernelCoverageError

/-! Finite tests for arbitrary pointwise perturbations in a cyclic kernel. -/
open Finset Green33KernelLaw Green33TranslateOverlap
open scoped BigOperators Pointwise
namespace Green33LiftRecovery
variable {n m : ℕ+}

abbrev baseMap (T : Finset (ZMod n)) : T → ZMod n := Subtype.val

def labelRows (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) :=
  regularRows π (active π T) (baseMap T)

def rowLabels (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) :=
  vertices (active π T) (π ∘ baseMap T)

/-- Every point chooses its own element of the kernel. -/
def phases (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ) :=
  univ.filter fun f : T → π.ker => (allSums (shifted π (baseMap T) f))ᶜ.card≤h

def omissions (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) :=
  T.card+(active π T)ᶜ.card*T.card

def fewRows (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) :=
  (frequent (labelRows π T) (rowLabels π T))ᶜ.card

private theorem base_sums (T : Finset (ZMod n)) : allSums (baseMap T)=T+T := by
  have eq : (univ : Finset T).image (baseMap T)=T := by ext a; simp [baseMap]
  rw [allSums,eq]

theorem zero_phase (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (h : ℕ)
    (bound : (T+T)ᶜ.card≤h) : (0 : T → π.ker) ∈ phases π T h := by
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  have eq : shifted π (baseMap T) 0=baseMap T := by funext a; simp [shifted]
  rwa [eq,base_sums]

theorem physical_row_budget (π : ZMod n →+ ZMod m) (onto : Function.Surjective π) (T : Finset (ZMod n)) :
    (labelRows π T)ᶜ.card+n.val ≤ T.card.choose 2+
      (Fintype.card π.ker+1)*((T+T)ᶜ.card+omissions π T) := by
  have count := regular_budget π onto (active π T) (baseMap T)
  have order := order_product π onto
  rw [ZMod.card] at count order
  rw [Nat.mul_comm (Fintype.card π.ker),←order] at count
  have loss := deletion_cost (active π T) (baseMap T)
  rw [base_sums,Fintype.card_coe,Nat.add_assoc] at loss
  exact count.trans (Nat.add_le_add (Nat.choose_le_choose 2 (by simpa using card_le_univ (active π T)))
    (Nat.mul_le_mul_left _ loss))

theorem row_width (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (c : ZMod m) (hc : c∈labelRows π T) :
    (rowLabels π T c).card=2*Fintype.card π.ker := by
  rw [rowLabels,vertex_count _ _ (active_inj π T),(mem_filter.mp hc).2,Nat.mul_comm]

private theorem degree_bound (π : ZMod n →+ ZMod m) (T : Finset (ZMod n)) (a : T) :
    (incident (labelRows π T) (rowLabels π T) a).card ≤ Fintype.card T :=
  (incident_degree ..).trans (card_le_univ _)

theorem few_budget (π : ZMod n →+ ZMod m) (onto : Function.Surjective π) (T : Finset (ZMod n)) :
    fewRows π T*T.card+4*n.val ≤ 2*T.card^2 + 4*Fintype.card π.ker*(labelRows π T)ᶜ.card := by
  let R := labelRows π T
  have sum := card_add_card_compl R
  rw [ZMod.card] at sum
  have order := order_product π onto
  rw [ZMod.card] at order
  have eq := congrArg (fun a => a*Fintype.card π.ker) sum
  change (R.card+Rᶜ.card)*_ = _ at eq
  rw [Nat.add_mul,←order] at eq
  have deg := degree_deficit R _ (2*Fintype.card π.ker) (row_width π T) (degree_bound π T)
  rw [Fintype.card_coe] at deg
  change fewRows π T*T.card+_≤_ at deg
  change _≤_+_*Rᶜ.card
  nlinarith only [eq,deg]

theorem cyclic_entropy_bound (π : ZMod n →+ ZMod m) (onto : Function.Surjective π) (T : Finset (ZMod n)) (h : ℕ)
    (pk : 0<T.card) (pp : (phases π T h).Nonempty) (q : ℕ+) {z : ℝ} (zp : 0<z) (zu : z≤1) :
    let K := Fintype.card π.ker
    let r := 2*K-1
    let k : ℝ := T.card
    let t := (1/(q:ℝ))^r/4
    Real.log (phases π T h).card/k ≤
      (1/(q:ℝ)+r*((K*(maxDifference T : ℝ))/k)/t^2)*(Real.log K-Real.log z) +
      ((fewRows π T : ℝ)/k+2*((h+omissions π T : ℕ)/k^2)*(r+1)/t)*(-Real.log z) +
      Real.log (1+((K:ℝ)-1)*z) := by
  intro K r k t
  have kp : 0<K := Fintype.card_pos
  have width : r+1=2*K := by dsimp [r]; omega
  let R := labelRows π T
  let E := rowLabels π T
  have weight (c : ZMod m) (hc : c∈R) : (E c).card=r+1 := (row_width _ _ _ hc).trans width.symm
  have deg := degree_bound π T
  have bad (a : T) (c : ZMod m) (hc : c∈incident R E a) :
      clash R E a c ≤ r*(K*maxDifference T) := by
    have bound := clash_bound R (active π T) (π ∘ baseMap T) (active_inj ..) _ (partner_cap π onto _ _) a c hc
    have sub : ((E c).erase a).card=r := by rw [card_erase_of_mem (mem_filter.mp hc).2,weight c (mem_filter.mp hc).1]; omega
    exact sub ▸ bound
  have viol (f : T → π.ker) (hf : f∈phases π T h) :
      (R.filter fun c => ∑ a ∈ E c,f a≠(0:π.ker)).card ≤ h+omissions π T := by
    have loss := checksum_failures π onto (active π T) (baseMap T) (active_inj ..) f
    rw [Fintype.card_coe,Nat.add_assoc] at loss
    exact loss.trans (Nat.add_le_add_right (mem_filter.mp hf).2 _)
  have cap := normalized_entropy (ZMod q) (phases π T h) R E (fun _ => (0:π.ker))
    r (h+omissions π T) (K*maxDifference T) weight deg bad viol (by simpa using pk) pp zp zu
  simpa only [fewRows,R,E,k,t,K,Fintype.card_coe,ZMod.card,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using cap
#print axioms physical_row_budget
#print axioms few_budget
#print axioms cyclic_entropy_bound
end Green33LiftRecovery
