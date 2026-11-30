import Green39SampledCentreMaps

/-! # Averaging forbidden loops and hole probabilities over the target group -/

open Finset Green39SliceExtensions Green39IndependentSliceProbability Green39SampledCentreMaps
open scoped Classical Pointwise

namespace Green39SampledHoleMeans

variable {G : Type*} [Fintype G] [AddCommGroup G] {c : ℕ}

private noncomputable def values (F : Fin c → G ≃ G) (a : G) :=
  univ.image fun i => a+F i a

theorem total_loops (F : Fin c → G ≃ G) :
    ∑ x : G, (loops F x).card ≤ Fintype.card G*c := by
  classical
  calc
    _ = ∑ x : G, ∑ a : G, if x∈values F a then 1 else 0 := by
      simp only [loops,Finset.card_filter]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro a _
      simp [values]
    _ = ∑ a : G, (values F a).card := by rw [sum_comm]; simp
    _ ≤ ∑ _a : G, c := sum_le_sum fun a _ => card_image_le.trans_eq (by simp)
    _ = _ := by simp

noncomputable def regular (F : Fin c → G ≃ G) (h : ℕ) :=
  univ.filter fun x => (loops F x).card ≤ h

theorem regular_fraction (F : Fin c → G ≃ G) {h : ℕ} (hp : 0<h) :
    1-(c:ℝ)/h ≤ ((regular F h).card:ℝ)/Fintype.card G := by
  classical
  let E := (regular F h)ᶜ
  have lower : E.card*h ≤ Fintype.card G*c := calc
    _ = ∑ _x ∈ E, h := by simp
    _ ≤ ∑ x ∈ E, (loops F x).card := sum_le_sum fun x hx => by
      have : ¬(loops F x).card ≤ h := by simpa [E,regular] using hx
      omega
    _ ≤ ∑ x : G, (loops F x).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ ≤ _ := total_loops F
  have rem : (E.card:ℝ)+(regular F h).card=Fintype.card G := by exact_mod_cast card_compl_add_card (regular F h)
  have budget : (E.card:ℝ)*h ≤ (Fintype.card G:ℝ)*c := by exact_mod_cast lower
  have order : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0<(h:ℝ) := by exact_mod_cast hp
  apply (le_div_iff₀ order).mpr
  rw [sub_mul,one_mul]
  rw [div_mul_eq_mul_div]
  have bound : (E.card : ℝ) ≤ c*Fintype.card G/h := (le_div_iff₀ hpos).mpr (by simpa only [mul_comm (Fintype.card G:ℝ) c] using budget)
  linarith

noncomputable def meanHoles (F : Fin c → G ≃ G) (k : ℕ) : ℝ :=
  (∑ A ∈ (univ : Finset G).powersetCard k, ((A+images F A)ᶜ.card : ℝ)) /
    ((Fintype.card G).choose k : ℝ)

theorem mean_as_sum (F : Fin c → G ≃ G) (k : ℕ) :
    meanHoles F k = ∑ x : G, chance (fun A => x∉A+images F A) k := by
  classical
  unfold meanHoles chance
  rw [←sum_div]
  congr 1
  let X := (univ : Finset G).powersetCard k
  let r := fun (A : Finset G) (x : G) => x∉A+images F A
  have above (A : Finset G) : univ.bipartiteAbove r A = (A+images F A)ᶜ := by
    ext x
    simp [bipartiteAbove,r]
  have below (x : G) : X.bipartiteBelow r x = good (fun A => x∉A+images F A) k := by
    ext A
    simp [bipartiteBelow,X,r]
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=X) (t:=univ) r
  simp only [above,below] at count
  exact_mod_cast count

#print axioms total_loops
#print axioms regular_fraction
#print axioms mean_as_sum

end Green39SampledHoleMeans
