import Green33FiveClassFiniteFloor
import Green33CyclicDiagonalQuotients
import Green33EightComplementCertificate

/-! Restricting an ordinary cyclic two-basis to three consecutive residues
modulo five gives an exact finite additive-complement budget on the cofactor. -/
namespace Green33MixedKernel
open Finset Green33DiagonalLift
open scoped Pointwise

open scoped Classical
theorem map_mixed_full {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] (e : G ≃+ H) (B C : Finset G) (full : B+C=univ) :
    B.map e.toEmbedding + C.map e.toEmbedding = univ := by
  apply eq_univ_of_forall
  intro x
  have hit : e.symm x∈B+C := by rw [full]; exact mem_univ _
  obtain ⟨b,hb,c,hc,bc⟩ := mem_add.mp hit
  exact mem_add.mpr ⟨e b,mem_map.mpr ⟨b,hb,rfl⟩,e c,mem_map.mpr ⟨c,hc,rfl⟩,
    by rw [←map_add,bc,e.apply_symm_apply]⟩

private theorem map_cost {α β : Type*} (f : α ↪ β) (B C : Finset α) {k : ℕ}
    (cap : 2*B.card+C.card ≤ k) : 2*(B.map f).card+(C.map f).card ≤ k := by
  simpa only [card_map] using cap

theorem cyclic_five_budget (n : ℕ+) (k : ℕ) :
    (∃ A : Finset (ZMod (5*n.val)), A+A=univ ∧ (∀ a∈A,reduction 5 n a∈fiveLabels) ∧ A.card ≤ k) ↔
      ∃ B C : Finset (ZMod n), B+B=univ ∧ B+C=univ ∧ 2*B.card+C.card ≤ k := by
  refine (five_kernel_budget (reduction 5 n) (reduction_onto 5 n) k).trans ?_
  let e := cofactor_equiv 5 n
  constructor
  · rintro ⟨B,C,BB,BC,cap⟩
    exact ⟨B.map e.symm.toEmbedding,C.map e.symm.toEmbedding,mapped_full e.symm B BB,
      map_mixed_full e.symm B C BC,map_cost e.symm.toEmbedding B C cap⟩
  · rintro ⟨B,C,BB,BC,cap⟩
    exact ⟨B.map e.toEmbedding,C.map e.toEmbedding,mapped_full e B BB,
      map_mixed_full e B C BC,map_cost e.toEmbedding B C cap⟩

theorem cyclic_twice_square_strict (n : ℕ+) (t : ℕ) (two : 2 ≤ t) (size : n.val=2*t^2)
    (A : Finset (ZMod (5*n.val))) (full : A+A=univ) (support : ∀ x∈A,reduction 5 n x∈fiveLabels) :
    5*t < A.card := by
  classical
  by_contra! cap
  obtain ⟨B,C,BB,BC,budget⟩ := (cyclic_five_budget n (5*t)).mp ⟨A,full,support,cap⟩
  have order := Green33ReflectionRigidity.order_bound B BB
  have mixed := card_add_le (s:=B) (t:=C)
  rw [BC,card_univ,ZMod.card] at mixed
  rw [ZMod.card] at order
  obtain ⟨b,c⟩ := twice_square_sizes _ _ t (by omega) (by nlinarith only [order,size]) (by nlinarith only [mixed,size]) budget
  have joint := joint_surplus B C BB BC
  rw [b,c,ZMod.card,size,show (2*t)^2=2*(2*t^2) by ring,show 2*t*t=2*t^2 by ring,
    Nat.sub_self,Nat.sub_self] at joint
  have ht : t=2 := by omega
  have hn : n=8 := Subtype.ext (by change n.val=8; rw [size,ht]; decide)
  have hb : B.card=4 := by omega
  have hc : C.card=2 := by omega
  subst n
  exact eight_cost B C hb hc BB BC

theorem cyclic_five_strict (n : ℕ+) (four : 4 ≤ n.val) (A : Finset (ZMod (5*n.val)))
    (full : A+A=univ) (support : ∀ x∈A,reduction 5 n x∈fiveLabels) :
    25*n.val < 2*A.card^2 := by
  classical
  obtain ⟨B,C,BB,BC,budget⟩ := (cyclic_five_budget n A.card).mp ⟨A,full,support,le_rfl⟩
  have order := Green33ReflectionRigidity.order_bound B BB
  rw [ZMod.card] at order
  have mixed := card_add_le (s:=B) (t:=C)
  rw [BC,card_univ,ZMod.card] at mixed
  have weak := five_integer_floor _ _ _ _ four order mixed budget
  by_contra! no
  have eq : 2*A.card^2=25*n.val := le_antisymm no weak
  have dv : 5 ∣ 2*A.card^2 := by rw [eq]; exact dvd_mul_of_dvd_left (by decide : 5∣25) _
  have mul := (Nat.prime_five.dvd_mul.mp dv).resolve_left (by decide : ¬5∣2)
  obtain ⟨t,ht⟩ := Nat.prime_five.dvd_of_dvd_pow mul
  rw [ht] at eq
  have size : n.val=2*t^2 := by nlinarith only [eq]
  have two : 2 ≤ t := by
    by_contra! small
    have h := Nat.pow_le_pow_left (show t ≤ 1 by omega) 2
    nlinarith only [h,four,size]
  have bad := cyclic_twice_square_strict n t two size A full support
  omega

#print axioms cyclic_five_strict

#print axioms map_mixed_full
#print axioms cyclic_five_budget
#print axioms cyclic_twice_square_strict
end Green33MixedKernel
