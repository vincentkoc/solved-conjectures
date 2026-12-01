import PittelTwoFirmVotes

/-! Exact finite law of the original two-firm rectangular market. -/

set_option pp.fullNames true
open Finset StableMarriage.Unbalanced
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

def opposite {W : Type*} (a : Fin 2 ↪ W) := (Equiv.swap (0:Fin 2) 1).toEmbedding.trans a

theorem crossed_iff {W : Type*} (a b : Fin 2 ↪ W) :
    (a 0=b 1 ∧ b 0=a 1) ↔ b=opposite a := by
  constructor
  · rintro ⟨h₀,h₁⟩
    ext i
    fin_cases i
    · simpa [opposite] using h₁
    · simpa [opposite] using h₀.symm
  · rintro rfl
    simp [opposite]

theorem avg_single {T : Type*} [Fintype T] [Nonempty T] (a : T) (x y : ℝ) :
    avg (fun b => if b=a then y else x)=x+(y-x)/Fintype.card T := by
  classical
  have h (b : T) : (if b=a then y else x) = x+(if b=a then y-x else 0) := by
    split_ifs <;> ring
  simp only [avg,h,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_pos]
  have hcard : (Fintype.card T:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem two_firms {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) :
    avg (fun p : Profile 2 m => f (numStableMatchings p)) =
      f 1+(f 2-f 1)/(4*(m.descFactorial 2:ℝ)) := by
  classical
  let T := Fin 2 ↪ Fin m
  let _ : Nonempty T := ⟨Fin.castLEEmb hm⟩
  rw [profile_average hm]
  trans avg (fun r : Rows 2 (Fin m) => weight f r)
  · congr 1
    funext r
    unfold weight
    congr 1
    apply Subsingleton.elim
  rw [←avg_equiv (finTwoArrowEquiv T).symm]
  trans avg (fun z : T × T =>
    if z.2=opposite z.1 then (3*f 1+f 2)/4 else f 1)
  · congr 1
    funext z
    rw [worker_cross_average]
    have h₀ : (finTwoArrowEquiv T).symm z 0=z.1 := rfl
    have h₁ : (finTwoArrowEquiv T).symm z 1=z.2 := rfl
    simp only [h₀,h₁,crossed_iff]
  rw [avg_prod (fun a b : T => if b=opposite a then (3*f 1+f 2)/4 else f 1)]
  trans avg (fun _ : T => f 1+((3*f 1+f 2)/4-f 1)/(Fintype.card T:ℝ))
  · congr 1
    funext a
    convert! avg_single (opposite a) (f 1) ((3*f 1+f 2)/4) using 2
    funext b
    split_ifs <;> rfl
  rw [avg_const]
  simp only [T,Fintype.card_embedding_eq,Fintype.card_fin]
  ring

#print axioms Arxiv.«1701.08900».RankPatterns.two_firms

end Arxiv.«1701.08900».RankPatterns
