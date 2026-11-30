import MinModulusProfileCollisions

/-! # Finite moments of the number of forbidden-anchor witnesses -/

open Finset
namespace Arxiv.«2607.08366».RandomValidity

def mark {k p : ℕ} (m : Fin k →₀ ℕ) (x : Fin k → ZMod p) (y : ZMod p) : ℝ :=
  if predicted m x=y then 1 else 0

noncomputable def score {k p : ℕ} (P : Finset (Fin k →₀ ℕ)) (x : Fin k → ZMod p) (y : ZMod p) :=
  ∑ m ∈ P, mark m x y

theorem first_moment {k p : ℕ} [Fact p.Prime] (P : Finset (Fin k →₀ ℕ)) :
    ∑ x : Fin k → ZMod p, ∑ y : ZMod p, score P x y = (p:ℝ)^k*P.card := by
  have h (x : Fin k → ZMod p) : ∑ y : ZMod p, score P x y = P.card := by
    unfold score
    rw [sum_comm]
    simp [mark]
  simp [h,ZMod.card]

theorem pair_moment {k p : ℕ} [Fact p.Prime] (hp : k+1 < p) {m l : Fin k →₀ ℕ}
    (hm : m ∈ profiles k (k+1)) (hl : l ∈ profiles k (k+1)) :
    ∑ x : Fin k → ZMod p, ∑ y : ZMod p, mark m x y * mark l x y =
      if m=l then (p:ℝ)^k else (p:ℝ)^k/p := by
  have prod (x : Fin k → ZMod p) : ∑ y : ZMod p, mark m x y * mark l x y =
      if predicted m x=predicted l x then (1:ℝ) else 0 := by
    by_cases h : predicted m x=predicted l x
    · simp [mark,h]
    · simp [mark,h]
  simp_rw [prod]
  by_cases h : m=l
  · subst l;simp [ZMod.card]
  · rw [if_neg h,eq_div_iff (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    have c := collision_count hp hm hl h
    simp only [sum_boole]
    exact_mod_cast (by simpa only [Nat.mul_comm] using c :
      ((univ : Finset (Fin k → ZMod p)).filter (fun x => predicted m x=predicted l x)).card*p=p^k)

theorem second_moment {k p : ℕ} [Fact p.Prime] (hp : k+1 < p)
    (P : Finset (Fin k →₀ ℕ)) (hP : P ⊆ profiles k (k+1)) :
    ∑ x : Fin k → ZMod p, ∑ y : ZMod p, (score P x y)^2 ≤
      (p:ℝ)^k*((P.card:ℝ)+(P.card:ℝ)^2/p) := by
  let T := (p:ℝ)^k
  have h0 : 0 ≤ T/p := by dsimp [T];positivity
  have loc (m : Fin k →₀ ℕ) (hm : m ∈ P) (l : Fin k →₀ ℕ) (hl : l ∈ P) :
      ∑ x : Fin k → ZMod p, ∑ y : ZMod p, mark m x y*mark l x y
        ≤ (if m=l then T else 0) + T/p := by
    rw [pair_moment hp (hP hm) (hP hl)]
    split_ifs <;> dsimp only [T] at * <;> linarith
  have bound := sum_le_sum (s:=P) (fun m hm => sum_le_sum (s:=P) (fun l hl => loc m hm l hl))
  have swap (f : (Fin k →₀ ℕ) → (Fin k →₀ ℕ) → (Fin k → ZMod p) → ZMod p → ℝ) :
      (∑ m ∈ P, ∑ l ∈ P, ∑ x, ∑ y, f m l x y) =
      ∑ x, ∑ y, ∑ m ∈ P, ∑ l ∈ P, f m l x y := by
    simp_rw [sum_comm (s:=P) (t:=univ)]
  rw [swap] at bound
  simp only [←mul_sum,←sum_mul] at bound
  have diag : ∑ m ∈ P, ∑ l ∈ P, (if m=l then T else 0) = P.card*T := by simp
  simp only [sum_add_distrib,diag,sum_const,nsmul_eq_mul] at bound
  unfold score
  simpa only [T,sq] using bound.trans_eq (by dsimp only [T];ring)

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.first_moment
#print axioms Arxiv.«2607.08366».RandomValidity.pair_moment
#print axioms Arxiv.«2607.08366».RandomValidity.second_moment
