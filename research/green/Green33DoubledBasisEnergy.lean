import Green33ComplementMixedMoments

/-! Doubling can increase the self-energy by at most its maximum fiber size. -/

namespace Green33ComplementEnergy

open Finset Green33Multiplicity Green33ReflectionRigidity
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem doubled_energy (B : Finset G) (k : ℕ)
    (fiber : ∀ z, (univ.filter (fun y : G => y+y=z)).card ≤ k) :
    (doubled B).addEnergy (doubled B) ≤ k * B.addEnergy B := by
  let T := doubled B
  let F (z : G) := univ.filter fun y : G => y+y=z
  let add (p : G×G) := p.1+p.2
  let dbl (p : G×G) := (p.1+p.1,p.2+p.2)
  have bound (z : G) : reps T z ≤ ∑ y ∈ F z, reps B y := by
    let P := (B ×ˢ B).filter fun p => add p ∈ F z
    have hit : (T ×ˢ T).filter (fun p => p.1+p.2=z) ⊆ P.image dbl := by
      rintro ⟨x,y⟩ h
      obtain ⟨hp,hs⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,
        mem_filter.mpr ⟨mem_univ _,?_⟩⟩,rfl⟩
      change (a+b)+(a+b)=z
      change (a+a)+(b+b)=z at hs
      rwa [add_add_add_comm]
    have e : P.card = ∑ y ∈ F z, reps B y :=
      (sum_card_fiberwise_eq_card_filter (B ×ˢ B) (F z) add).symm
    exact ((card_le_card hit).trans card_image_le).trans_eq e
  have one (z : G) : (reps T z)^2 ≤ k * ∑ y ∈ F z, (reps B y)^2 := by
    have cs : (∑ y ∈ F z, reps B y)^2 ≤ (F z).card * ∑ y ∈ F z, (reps B y)^2 :=
      sq_sum_le_card_mul_sum_sq
    exact ((Nat.pow_le_pow_left (bound z) 2).trans cs).trans (Nat.mul_le_mul_right _ (fiber z))
  have all := sum_le_sum (s := univ) fun z _ => one z
  rw [← mul_sum] at all
  have eq : (∑ z, ∑ y ∈ F z, (reps B y)^2) = ∑ y,(reps B y)^2 :=
    sum_fiberwise univ (fun y : G => y+y) (fun y => (reps B y)^2)
  rw [eq] at all
  simpa only [addEnergy_eq_sum_sq, reps, T] using all

theorem basis_energy_budget (B : Finset G) (basis : B+B=univ) (R : ℕ)
    (cap : ∀ z, reps B z ≤ R) :
    B.addEnergy B + 2*R*Fintype.card G ≤ 2*B.card^2+R*(B.card^2+B.card) := by
  have point (z : G) : (reps B z)^2 + 2*R ≤ 2*reps B z+R*(reps B z+diagonalReps B z) := by
    let a := reps B z
    let d := diagonalReps B z
    have h := (cover_counts_le B basis z).2
    change 2 ≤ a+d at h
    change a^2+2*R ≤ 2*a+R*(a+d)
    by_cases low : a ≤ 2
    · nlinarith only [Nat.mul_le_mul_left a low, Nat.mul_le_mul_left R h]
    have h2 : 2 ≤ a := by omega
    have m := Nat.mul_le_mul_right (a-2) (cap z)
    have plus : a-2+2=a := Nat.sub_add_cancel h2
    change a*(a-2) ≤ R*(a-2) at m
    nlinarith only [m,congrArg (a*·) plus,congrArg (R*·) plus,Nat.zero_le (R*d)]
  have all := sum_le_sum (s := univ) fun z _ => point z
  have m : ∑ z,reps B z = B.card^2 := by
    simpa [reps,sq] using sum_card_fiberwise_eq_card_filter (B ×ˢ B) univ (fun p : G×G => p.1+p.2)
  have d : ∑ z,diagonalReps B z = B.card := by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter B univ (fun x : G => x+x)
  have en : ∑ z,(reps B z)^2 = B.addEnergy B := (addEnergy_eq_sum_sq B B).symm
  simp only [sum_add_distrib, ← mul_sum, m,d,en,sum_const,card_univ,nsmul_eq_mul] at all
  simpa only [Nat.cast_id,mul_comm (Fintype.card G),mul_assoc] using all

#print axioms doubled_energy
#print axioms basis_energy_budget
end Green33ComplementEnergy
