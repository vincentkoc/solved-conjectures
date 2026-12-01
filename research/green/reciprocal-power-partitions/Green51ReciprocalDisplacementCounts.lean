import Green51ReciprocalPowerCorrelation

/-! # Two-colour displacement counts and their second moments -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes
open scoped Classical BigOperators Pointwise

namespace Green51ReciprocalPowers

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def bit (j : ℕ) (c x : K) : F := Algebra.trace F K (c*x⁻¹^j)

def cell (j : ℕ) (c : K) (b : F) : Set K := {x | bit j c x=b}

noncomputable def row (j : ℕ) (c h : K) : ℤ :=
  ∑ x : K, additive (c*x⁻¹^j)*additive (c*(x+h)⁻¹^j)

noncomputable def bias (j : ℕ) (c : K) : ℤ := ∑ x : K,additive (c*x⁻¹^j)

noncomputable def pairs (j : ℕ) (c h : K) (a b : F) : ℕ :=
  (univ.filter (fun x => x∈cell j c a ∧ x+h∈cell j c b)).card

theorem pairs_iff (j : ℕ) (c h : K) (a b : F) :
    0 < pairs j c h a b ↔ h ∈ cell j c a+cell j c b := by
  classical
  rw [pairs,card_pos]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,v⟩ := (mem_filter.mp hx).2
    exact Set.mem_add.mpr ⟨x,u,x+h,v,by rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx,by rwa [←add_assoc,CharTwo.add_self_eq_zero,zero_add]⟩⟩

theorem four_pairs (j : ℕ) (c h : K) (a b : F) :
    4*(pairs j c h a b:ℤ)=(Fintype.card K:ℤ)+(sign a+sign b)*bias j c+sign a*sign b*row j c h := by
  classical
  have table (v w a b : F) : (if v=a ∧ w=b then (4:ℤ) else 0)=
      1+sign a*sign v+sign b*sign w+(sign a*sign b)*(sign v*sign w) := by decide +revert
  have e (x : K) : (if x∈cell j c a ∧ x+h∈cell j c b then (4:ℤ) else 0)=
      1+sign a*additive (c*x⁻¹^j)+sign b*additive (c*(x+h)⁻¹^j)+
      (sign a*sign b)*(additive (c*x⁻¹^j)*additive (c*(x+h)⁻¹^j)) := by
    have tab := table (bit j c x) (bit j c (x+h)) a b
    by_cases both : bit j c x=a ∧ bit j c (x+h)=b
    · rw [if_pos (show x∈cell j c a ∧ x+h∈cell j c b from both)]
      rw [if_pos both] at tab
      exact tab
    · rw [if_neg (show ¬(x∈cell j c a ∧ x+h∈cell j c b) from both)]
      rw [if_neg both] at tab
      exact tab
  have translate : (∑ x : K,additive (c*(x+h)⁻¹^j))=bias j c :=
    Equiv.sum_comp (Equiv.addRight h) (fun y : K => additive (c*y⁻¹^j))
  calc _ = ∑ x : K,if x∈cell j c a ∧ x+h∈cell j c b then (4:ℤ) else 0 := by
             simp [pairs,sum_ite,mul_comm]
       _ = _ := by
             simp_rw [e]
             simp only [sum_add_distrib,←mul_sum,translate,sum_const,card_univ,nsmul_eq_mul,mul_one]
             dsimp [row,bias]
             ring

theorem row_squares (j : ℕ) (c : K) :
    (∑ h : K,(row j c h)^2)=powerMoment j 2 c := by
  rw [←cube_mass,cube_mean_squares]
  let e : (Fin 1 → K) ≃ K := Equiv.funUnique _ _
  exact (e.sum_comp (fun h => (row j c h)^2)).symm

end Green51ReciprocalPowers

#print axioms Green51ReciprocalPowers.pairs_iff
#print axioms Green51ReciprocalPowers.four_pairs
#print axioms Green51ReciprocalPowers.row_squares
