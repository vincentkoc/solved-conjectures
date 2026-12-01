import HosoyaPrimeRowLucasTrace

/-! The paper's physical row in symmetric coordinates and its square obstruction. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def rowHas (r p : ℕ) : Prop := ∃ k : ℕ,1≤k ∧ k≤r ∧ cell (k-1) (r-k)=p

theorem row_half {r p : ℕ} :
    rowHas r p ↔ ∃ a d : ℕ,r=a+a+d+1 ∧ p=cell a (a+d) := by
  constructor
  · rintro ⟨k,lo,hi,hp⟩
    by_cases h : k-1≤r-k
    · refine ⟨k-1,r-k-(k-1),by omega,?_⟩
      rwa [show k-1+(r-k-(k-1))=r-k by omega,eq_comm]
    · refine ⟨r-k,k-1-(r-k),by omega,?_⟩
      rwa [show r-k+(k-1-(r-k))=k-1 by omega,cell_comm,eq_comm]
  · rintro ⟨a,d,rfl,rfl⟩
    refine ⟨a+1,by omega,by omega,?_⟩
    congr 1; omega

def rowSquare (r p : ℕ) : Prop :=
  IsSquare (5*((traceLucas (r+2)-5*(p:ℤ))^2-16*(-1:ℤ)^(r+1)))

theorem signs_index (a d : ℕ) : (-1:ℤ)^(a+a+d+1+1)=(-1:ℤ)^d := by
  rw [show a+a+d+1+1=d+2*(a+1) by omega,pow_add,pow_mul]
  norm_num

theorem row_square_of_cell (a d : ℕ) : rowSquare (a+a+d+1) (cell a (a+d)) := by
  have e:=cell_trace a d
  have eq : traceLucas (a+a+d+1+2)-5*(cell a (a+d):ℤ)=2*(-1:ℤ)^a*traceLucas d:=by linarith
  unfold rowSquare
  rw [eq,signs_index]
  use 10*(fib d:ℤ)
  rcases neg_one_pow_eq_or ℤ a with h|h <;> rw [h] <;> linear_combination 20*lucas_norm d

theorem same_signed_displacement {x y l : ℤ} (np : ¬(5:ℤ)∣l) (cong : (5:ℤ)∣x-y)
    (hx : x=2*l ∨ x= -(2*l)) (hy : y=2*l ∨ y= -(2*l)) : x=y := by
  have pr : Prime (5:ℤ):=by norm_num
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · have hd : (5:ℤ)∣4*l := by convert cong using 1 <;> ring
    exact (np ((pr.dvd_mul.mp hd).resolve_left (by decide))).elim
  · have hd : (5:ℤ)∣4*l := by
      obtain ⟨q,hq⟩:=cong
      exact ⟨-q,by linear_combination -hq⟩
    exact (np ((pr.dvd_mul.mp hd).resolve_left (by decide))).elim
  · rfl

#print axioms row_square_of_cell
end Arxiv.«2211.10788».DeterminantRows
