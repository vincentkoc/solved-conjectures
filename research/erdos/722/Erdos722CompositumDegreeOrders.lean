import Erdos722QuadraticPlaneScalarOrders
import Erdos722SublineUniquenessDegree

/-! Scalar containment is divisibility of absolute degrees. The two lattice
operations therefore have the lcm and gcd orders used by the pencil graph. -/
namespace Erdos722.CompositumPencils
open QuadraticCircleRigidity SublineEmbeddings TwoPunctures
variable {K : Type*} [Field K] [Fintype K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

theorem order_degree (S : Subfield K) : ∃ a : ℕ,0<a ∧ Nat.card S=p^a := by
  let := ZMod.algebra S p
  exact ⟨Module.finrank (ZMod p) S,Module.finrank_pos,(FiniteField.pow_finrank_eq_natCard p S).symm⟩

theorem scalar_le_degree (S T : Subfield K) {a b : ℕ} (ha : 0<a) (s : Nat.card S=p^a) (t : Nat.card T=p^b) :
    S≤T ↔ a∣b := by
  classical
  let : Fintype S := Fintype.ofFinite _
  let : Fintype T := Fintype.ofFinite _
  let : Finite (S →+* T) := Finite.of_injective (fun f : S →+* T ↦ (f : S → T)) DFunLike.coe_injective
  have num := prime_degree_hom_count (K:=S) (L:=T) p p (by simpa only [Nat.card_eq_fintype_card] using s)
    (by simpa only [Nat.card_eq_fintype_card] using t)
  constructor
  · intro h
    by_contra nd
    have : Nonempty (S →+* T) := ⟨Subfield.inclusion h⟩
    rw [if_neg (fun x ↦ nd x.2)] at num
    exact (Nat.card_pos (α:=S →+* T)).ne' num
  · intro div
    rw [if_pos ⟨rfl,div⟩] at num
    have pos : 0<Nat.card (S →+* T) := num ▸ ha
    obtain ⟨f⟩ := Nat.card_pos_iff.mp pos |>.1
    let g := T.subtype.comp f
    let : Fintype g.fieldRange := Fintype.ofFinite _
    have same := subfields_same_card g.fieldRange S (Nat.card_congr g.rangeRestrictFieldEquiv.toEquiv).symm
    intro x hx
    obtain ⟨y,rfl⟩ := RingHom.mem_fieldRange.mp (show x∈g.fieldRange from same.symm ▸ hx)
    exact (f y).property

theorem lattice_orders (E F : Subfield K) {a b n : ℕ} (pa : 0<a) (pb : 0<b) (da : a∣n) (db : b∣n)
    (k : Fintype.card K=p^n) (e : Nat.card E=p^a) (f : Nat.card F=p^b) :
    Nat.card (E⊔F : Subfield K)=p^(a.lcm b) ∧ Nat.card (E⊓F : Subfield K)=p^(a.gcd b) := by
  obtain ⟨L,l⟩ := scalar_at_degree p (Nat.lcm_pos pa pb) (Nat.lcm_dvd da db) k
  obtain ⟨G,g⟩ := scalar_at_degree p (Nat.gcd_pos_of_pos_left b pa) ((Nat.gcd_dvd_left a b).trans da) k
  obtain ⟨j,pj,hj⟩ := order_degree p (E⊔F)
  obtain ⟨i,pi,hi⟩ := order_degree p (E⊓F)
  have jl : E⊔F≤L := sup_le ((scalar_le_degree p E L pa e l).mpr (Nat.dvd_lcm_left ..))
    ((scalar_le_degree p F L pb f l).mpr (Nat.dvd_lcm_right ..))
  have gi : G≤E⊓F := le_inf ((scalar_le_degree p G E (Nat.gcd_pos_of_pos_left b pa) g e).mpr (Nat.gcd_dvd_left ..))
    ((scalar_le_degree p G F (Nat.gcd_pos_of_pos_left b pa) g f).mpr (Nat.gcd_dvd_right ..))
  have jeq : j=a.lcm b := Nat.dvd_antisymm ((scalar_le_degree p _ _ pj hj l).mp jl)
    (Nat.lcm_dvd ((scalar_le_degree p E _ pa e hj).mp le_sup_left) ((scalar_le_degree p F _ pb f hj).mp le_sup_right))
  have ieq : i=a.gcd b := Nat.dvd_antisymm
    (Nat.dvd_gcd ((scalar_le_degree p _ E pi hi e).mp inf_le_left) ((scalar_le_degree p _ F pi hi f).mp inf_le_right))
    ((scalar_le_degree p G _ (Nat.gcd_pos_of_pos_left b pa) g hi).mp gi)
  exact ⟨jeq ▸ hj,ieq ▸ hi⟩

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.order_degree
#print axioms Erdos722.CompositumPencils.scalar_le_degree
#print axioms Erdos722.CompositumPencils.lattice_orders
