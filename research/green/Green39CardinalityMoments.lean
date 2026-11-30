import Green39WeightedSubsetAverage
import Green39ModalSliceMass

/-! # The variance of the sample size under independent inclusion -/

open Finset Green39WeightedSubsetAverage Green39ModalSliceMass
open scoped Classical

namespace Green39CardinalityMoments

variable {G : Type*}

theorem quadratic (p q : ℝ) (norm : p+q=1) (S : Finset G) (a b c : ℝ) :
    avg p q S (fun U => a*(U.card:ℝ)^2+b*U.card+c) =
      a*(((S.card:ℝ)*p)^2+S.card*p*q)+b*(S.card*p)+c := by
  classical
  induction S using Finset.induction_on generalizing a b c with
  | empty => simp
  | @insert x S miss ih =>
    rw [avg_insert p q miss]
    have rule : avg p q S (fun U => q*(a*(U.card:ℝ)^2+b*U.card+c)+
        p*(a*((insert x U).card:ℝ)^2+b*(insert x U).card+c)) =
        avg p q S (fun U => a*(U.card:ℝ)^2+(b+2*a*p)*U.card+(c+p*(a+b))) := by
      unfold avg
      apply sum_congr rfl
      intro U hu
      have outside : x∉U := fun hx => miss (mem_powerset.mp hu hx)
      dsimp only
      rw [card_insert_of_notMem outside,Nat.cast_add,Nat.cast_one,show q=1-p by linarith]
      ring
    rw [rule,ih,card_insert_of_notMem miss,Nat.cast_add,Nat.cast_one,show q=1-p by linarith]
    ring

theorem by_size (p q : ℝ) (S : Finset G) (f : ℕ → ℝ) :
    avg p q S (fun U => f U.card)=∑ j∈range (S.card+1), mass S.card p q j*f j := by
  rw [avg,sum_powerset]
  apply sum_congr rfl
  intro j hj
  calc
    _ = ∑ _U∈S.powersetCard j,p^j*q^(S.card-j)*f j := sum_congr rfl fun U hu => by rw [(mem_powersetCard.mp hu).2]
    _ = _ := by simp [mass];ring

theorem variance (p q : ℝ) (norm : p+q=1) (S : Finset G) :
    (∑ j∈range (S.card+1), mass S.card p q j*((j:ℝ)-S.card*p)^2)=S.card*p*q := by
  rw [←by_size]
  have eq (U : Finset G) : ((U.card:ℝ)-S.card*p)^2=
      1*(U.card:ℝ)^2+(-2*(S.card*p))*U.card+(S.card*p)^2 := by ring
  simp_rw [eq]
  rw [quadratic p q norm];ring

theorem total (p q : ℝ) (norm : p+q=1) (N : ℕ) : (∑ j∈range (N+1), mass N p q j)=1 := by
  calc
    _ = (p+q)^N := by rw [add_pow];apply sum_congr rfl;intro j _;unfold mass;ring
    _ = 1 := by rw [norm,one_pow]

#print axioms quadratic
#print axioms variance

end Green39CardinalityMoments
