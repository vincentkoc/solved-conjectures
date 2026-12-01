import Green51IndependentTraceRows
import Green51OneSidedMomentSandwich

/-! # counting the surviving power values and vertical coordinates -/

open scoped Pointwise

open Finset Green51FibreBalance Green51RandomFrobeniusShears
open scoped Classical

namespace Green51RandomCubicWindow

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem moments (I : Type*) [Fintype I] (D : Finset (K×K)) (nz : ∀ p∈D,p.1≠0) (c : F) :
    let w := survivors D (fun p => event I p c)
    let μ := (D.card:ℚ)*(1/2:ℚ)^Fintype.card I
    (∑ x,(w x:ℚ))/Fintype.card (I → Kˣ×K)=μ ∧
      (∑ x,(w x:ℚ)^2)/Fintype.card (I → Kˣ×K)≤μ*(μ+1) := by
  classical
  let C := fun p : K×K => event I p c
  let h := (1/2:ℚ)^Fintype.card I
  let N : ℚ := Fintype.card (I → Kˣ×K)
  have first := congrArg (Nat.cast : ℕ → ℚ) (first_sum D C)
  have second := congrArg (Nat.cast : ℕ → ℚ) (square_sum D C)
  push_cast at first second
  have one (p : K×K) (hp : p∈D) : ((C p).card:ℚ)/N=h := row_prob I p (nz p hp) c
  have two (p : K×K) (hp : p∈D) (r : K×K) (hr : r∈D) :
      ((C p∩C r).card:ℚ)/N ≤ if p=r then h else h^2 := by
    by_cases eq : p=r
    · subst r;simp [one p hp]
    · rw [if_neg eq]
      have s := intersection_prob I p r (nz p hp) (nz r hr) eq c
      have hh : h^2=(1/4:ℚ)^Fintype.card I := by
        rw [show h^2=((1/2:ℚ)^2)^Fintype.card I from pow_right_comm ..]
        norm_num
      exact s.trans_eq hh.symm
  change (∑ x,(survivors D C x:ℚ))/N=(D.card:ℚ)*h ∧
    (∑ x,(survivors D C x:ℚ)^2)/N≤((D.card:ℚ)*h)*((D.card:ℚ)*h+1)
  constructor
  · rw [first,Finset.sum_div]
    calc _=∑ _∈D,h := sum_congr rfl one
         _=_ := by simp
  · rw [second,Finset.sum_div]
    calc _ ≤ ∑ p∈D,∑ r∈D,if p=r then h else h^2 := by
           apply sum_le_sum
           intro p hp
           rw [Finset.sum_div]
           apply sum_le_sum
           intro r hr
           calc _ = ((C p∩C r).card:ℚ)/N := by
                  apply congrArg (fun S : Finset (I → Kˣ×K) => (S.card:ℚ)/N)
                  ext w
                  simp only [mem_inter]
                _ ≤ _ := two p hp r hr
         _ = (D.card:ℚ)*h+(D.card:ℚ)*((D.card:ℚ)-1)*h^2 := by
           rw [←diagonal_terms D h (h^2)]
           apply sum_congr rfl
           intro p hp
           apply sum_congr rfl
           intro r hr
           by_cases eq : p=r <;> simp [eq]
         _ ≤ _ := by nlinarith [mul_nonneg (show (0:ℚ)≤D.card by positivity) (sq_nonneg h)]

theorem empty_probability (I : Type*) [Fintype I] (D : Finset (K×K)) (live : D.Nonempty)
    (nz : ∀ p∈D,p.1≠0) (c : F) :
    let p := ((univ.filter (fun w => survivors D (fun x => event I x c) w=0)).card:ℚ)/
      Fintype.card (I → Kˣ×K)
    let μ := (D.card:ℚ)*(1/2:ℚ)^Fintype.card I
    1-μ≤p ∧ p*(1+μ)≤1 := by
  have den : 0<(D.card:ℚ) := by exact_mod_cast card_pos.mpr live
  obtain ⟨m,q⟩ := moments I D nz c
  exact zero_mass _ (by positivity) m q

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.moments
#print axioms Green51RandomCubicWindow.empty_probability
