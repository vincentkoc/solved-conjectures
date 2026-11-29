import Green33BipartiteEnergyCaps

/-! The ordered tail above two is paid for by excess ordinary unordered pairs,
including diagonal pairs. -/
namespace Green33BipartiteEnergy
open Finset Green33Multiplicity
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
private theorem one_diagonal (A : Finset G) {t : G} (hit : t∈A+A) (one : reps A t≤1) :
    1≤(A.filter fun a=>a+a=t).card := by
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
  have first : (a,b)∈(A ×ˢ A).filter (fun p=>p.1+p.2=t) := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,eq⟩
  have flip : (b,a)∈(A ×ˢ A).filter (fun p=>p.1+p.2=t) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,(add_comm ..).trans eq⟩
  have same : (a,b)=(b,a) := card_le_one.mp one _ first _ flip
  have ab : a=b := congrArg Prod.fst same
  subst b
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩

theorem tail_charge (A : Finset G) : tail A+2*(A+A).card≤A.card^2+A.card := by
  let D (t : G) := (A.filter fun a=>a+a=t).card
  have pt (t : G) : reps A t-2 + (if t∈A+A then 2 else 0) ≤ reps A t+D t := by
    split_ifs with hit
    · obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
      have pos : 0<reps A t := card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,eq⟩⟩
      by_cases low : reps A t≤1
      · have := one_diagonal A hit low
        change 1≤D t at this
        omega
      · omega
    · omega
  have dh : ∑ t,D t=A.card := by simpa only [D] using
    (show (∑ t,(A.filter fun a=>a+a=t).card)=A.card by
      simpa using sum_card_fiberwise_eq_card_filter A univ (fun a=>a+a))
  have mass : ∑ t,reps A t=A.card^2 := by simpa only [reps,mixed,pow_two] using mixed_mass A A
  have support : (∑ t : G,if t∈A+A then 2 else 0)=2*(A+A).card := by
    rw [←sum_filter];simp [Nat.mul_comm]
  have sum := sum_le_sum (s:=univ) (fun t _ => pt t)
  simpa only [sum_add_distrib,support,dh,mass,tail] using sum

#print axioms tail_charge
end Green33BipartiteEnergy
