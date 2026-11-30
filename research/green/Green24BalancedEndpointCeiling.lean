import Green24EndpointEquality

/-! # Residue occupancies and the sharp ceiling for balanced sets -/

namespace Green24BalancedEndpointCeiling

open Finset Green24AffineEndpointCount Green24EndpointEquality Green24EndpointProgressions

def fibre (A : Finset ℤ) (r : ℤ) := A.filter fun x => x%3=r

def occupancy (A : Finset ℤ) (r : ℤ) := (fibre A r).card

def residues : Finset ℤ := {0,1,2}

theorem residue_mem (x : ℤ) : x%3 ∈ residues := by
  simp only [residues,mem_insert,mem_singleton]
  omega

theorem total (A : Finset ℤ) :
    A.card=occupancy A 0+occupancy A 1+occupancy A 2 := by
  have h := card_eq_sum_card_fiberwise (s:=A) (t:=residues) (f:=fun x : ℤ => x%3)
    (fun x _ => residue_mem x)
  simpa [residues,occupancy,fibre,add_assoc] using h

theorem endpoint_formula (A : Finset ℤ) :
    (endpoints A).card = ∑ r ∈ residues, (occupancy A r * occupancy A r - occupancy A r) := by
  rw [card_eq_sum_card_fiberwise (s:=endpoints A) (t:=residues) (f:=fun e : ℤ × ℤ => e.1%3)
    (fun e _ => residue_mem e.1)]
  apply sum_congr rfl
  intro r _
  have eq : ((endpoints A).filter fun e => e.1%3=r) = (fibre A r).offDiag := by
    apply Finset.ext
    rintro ⟨x,z⟩
    simp only [endpoints,mem_filter,mem_product,mem_offDiag,fibre]
    constructor
    · rintro ⟨⟨⟨hx,hz⟩,ne,div⟩,colour⟩
      exact ⟨⟨hx,colour⟩,⟨hz,by omega⟩,ne⟩
    · rintro ⟨⟨hx,c⟩,⟨hz,c'⟩,ne⟩
      exact ⟨⟨⟨hx,hz⟩,ne,by omega⟩,c⟩
  rw [eq,offDiag_card]
  rfl

/-- All three residue counts differ from the quotient by zero or one. -/
def Balanced (A : Finset ℤ) : Prop :=
  ∀ r ∈ residues, occupancy A r=A.card/3 ∨ occupancy A r=A.card/3+1

def ceiling (n : ℕ) := 3*(n/3)*(n/3-1) + 2*(n/3)*(n%3)

theorem balanced_ceiling {A : Finset ℤ} (size : 4 ≤ A.card) (bal : Balanced A) :
    (endpoints A).card=ceiling A.card := by
  let q := A.card/3
  have qp : 1 ≤ q := by dsimp [q]; omega
  have part : 3*q+A.card%3=A.card := Nat.div_add_mod A.card 3
  have all := total A
  have occ (r : ℤ) (mem : r ∈ residues) :
      occupancy A r=q ∨ occupancy A r=q+1 := bal r mem
  have term (v : ℕ) (low : v=q ∨ v=q+1) :
      v*v-v = q*(q-1) + 2*q*(v-q) := by
    rcases low with rfl|rfl
    · simp; rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    · rw [Nat.add_sub_cancel_left,Nat.mul_sub_left_distrib,Nat.mul_one]
      have eq := Nat.sub_add_cancel (Nat.le_mul_self q)
      have eq' := Nat.sub_add_cancel (Nat.le_mul_self (q+1))
      nlinarith
  have a := occ 0 (by decide)
  have b := occ 1 (by decide)
  have c := occ 2 (by decide)
  have rem : occupancy A 0-q+(occupancy A 1-q)+(occupancy A 2-q)=A.card%3 := by omega
  rw [endpoint_formula]
  simp only [residues,sum_insert (by decide : (0:ℤ) ∉ ({1,2} : Finset ℤ)),
    sum_insert (by decide : (1:ℤ) ∉ ({2} : Finset ℤ)),sum_singleton,term _ a,term _ b,term _ c]
  change _ = 3*q*(q-1)+2*q*(A.card%3)
  rw [← rem]
  ring

theorem extremizers {A : Finset ℤ} (size : 4 ≤ A.card) (bal : Balanced A) :
    (copies A).card ≤ ceiling A.card ∧
      ((copies A).card=ceiling A.card ↔ ∃ u d : ℤ,
        0 < d ∧ d%3 ≠ 0 ∧ A=progression u d A.card) := by
  rw [← balanced_ceiling size bal]
  exact ⟨by have := count_decomposition A; omega,equality_iff size⟩

end Green24BalancedEndpointCeiling

#print axioms Green24BalancedEndpointCeiling.fibre
#print axioms Green24BalancedEndpointCeiling.occupancy
#print axioms Green24BalancedEndpointCeiling.residues
#print axioms Green24BalancedEndpointCeiling.residue_mem
#print axioms Green24BalancedEndpointCeiling.total
#print axioms Green24BalancedEndpointCeiling.endpoint_formula
#print axioms Green24BalancedEndpointCeiling.Balanced
#print axioms Green24BalancedEndpointCeiling.ceiling
#print axioms Green24BalancedEndpointCeiling.balanced_ceiling
#print axioms Green24BalancedEndpointCeiling.extremizers
