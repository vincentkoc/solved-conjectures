import Mathlib.Tactic

/-! Length and exact parametrization of a marked residue class in an initial interval. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset

def classLength (N D b : ℕ) := (N+(D-1-b))/D

theorem class_index_lt {D b : ℕ} (bp : b<D) (N i : ℕ) :
    i<classLength N D b ↔ b+D*i<N := by
  have dp : 0<D := by omega
  have complement : D-1-b+b+1=D := by omega
  change i+1≤(N+(D-1-b))/D ↔ _
  rw [Nat.le_div_iff_mul_le dp,Nat.add_mul,one_mul,Nat.mul_comm i D]
  omega

theorem class_length_near {D b : ℕ} (bp : b<D) (N : ℕ) :
    |(classLength N D b:ℝ)*D-N|≤D := by
  have dp : 0<D := by omega
  have low := Nat.div_mul_le_self (N+(D-1-b)) D
  have high := Nat.lt_div_mul_add (a:=N+(D-1-b)) dp
  have x : (N:ℝ)≤(classLength N D b:ℝ)*D+D := by
    exact_mod_cast (show N≤classLength N D b*D+D by unfold classLength;omega)
  have y : (classLength N D b:ℝ)*D≤N+D := by
    exact_mod_cast (show classLength N D b*D≤N+D by unfold classLength;omega)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem count_marked_class (P : ℕ → Prop) [DecidablePred P] {D b : ℕ}
    (bp : b<D) (N : ℕ) :
    (((range N).filter P).filter (fun j => j%D=b)).card =
      ((range (classLength N D b)).filter (fun i => P (b+D*i))).card := by
  have dp : 0<D := by omega
  have rep (j : ℕ) (hj : j%D=b) : b+D*(j/D)=j := by
    simpa only [hj,Nat.add_comm] using Nat.div_add_mod j D
  apply card_bij' (fun j _ => j/D) (fun i _ => b+D*i)
  · intro j hj
    simp only [mem_filter,mem_range] at hj ⊢
    exact ⟨(class_index_lt bp N _).mpr ((rep j hj.2).symm ▸ hj.1.1),(rep j hj.2).symm ▸ hj.1.2⟩
  · intro i hi
    simp only [mem_filter,mem_range] at hi ⊢
    exact ⟨⟨(class_index_lt bp N i).mp hi.1,hi.2⟩,by simp [Nat.mod_eq_of_lt bp]⟩
  · intro j hj
    exact rep j (mem_filter.mp hj).2
  · intro i _
    rw [Nat.add_mul_div_left _ _ dp,Nat.div_eq_of_lt bp,Nat.zero_add]

#print axioms class_length_near
#print axioms count_marked_class
end Arxiv.«2211.10788».PrimeRotation
