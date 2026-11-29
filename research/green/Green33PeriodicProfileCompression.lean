import Green33TwoHoleProfileWitness

/-! Sum the weights over quotient fibers to compress convolution floors.
A constant lift supplies the converse on unions of full fibers. -/
namespace Green33SupportStability
open Finset Green33SupportProfile Green33ForcedCycles Green33ForcedLift
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] {M : ℕ+}

theorem fiber_row (π : G →+ ZMod M) (w : G → ℝ) (z : ZMod M) :
    row (projectWeight π w) z = projectWeight π (row w) z := by
  rw [row, integrate_weights]
  calc
    _ = ∑ i, ∑ j, if π (j+i)=z then w i*w j else 0 := by
      simp only [projectWeight,mul_sum,mul_ite,mul_zero,map_add,eq_sub_iff_add_eq]
    _ = ∑ i, ∑ y, if π y=z then w i*w (y-i) else 0 := by
      apply sum_congr rfl
      intro i _
      simpa [Equiv.addRight] using
        Equiv.sum_comp (Equiv.addRight i) (fun y=>if π y=z then w i*w (y-i) else 0)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      by_cases h : π y=z <;> simp [h,row]

theorem push_floor (π : G →+ ZMod M) (w : G → ℝ) (t : ℝ)
    (floor : ∀ x,t ≤ row w x) (z : ZMod M) :
    (part π univ z).card*t ≤ row (projectWeight π w) z := by
  rw [fiber_row]
  have h := sum_le_sum (s:=part π univ z) (fun x _=>floor x)
  simpa [part,projectWeight,sum_filter] using h

theorem pull_sum (π : G →+ ZMod M) (P : ℕ) (fibers : ∀ z,(part π univ z).card=P)
    (f : ZMod M → ℝ) : (∑ x,f (π x)) = P*∑ z,f z := by
  have mass (z : ZMod M) : projectWeight π (fun _=>1) z=(P:ℝ) := by
    rw [←fibers z]
    simp [projectWeight,part]
  have h := integrate_weights π (fun _=>1) f
  simpa only [mass,←mul_sum,one_mul] using h.symm

theorem pull_row (π : G →+ ZMod M) (P : ℕ) (fibers : ∀ z,(part π univ z).card=P)
    (w : ZMod M → ℝ) (x : G) :
    row (fun y=>w (π y)) x = P*row w (π x) := by
  simpa only [row,map_sub] using pull_sum π P fibers (fun z=>w z*w (π x-z))

#print axioms fiber_row
#print axioms push_floor
#print axioms pull_sum
#print axioms pull_row
end Green33SupportStability
