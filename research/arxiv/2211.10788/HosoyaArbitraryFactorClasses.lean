import HosoyaArbitraryRecurrenceStride

/-! Every rational linear-recurrence factorization of an upper Hosoya progression
has an eventually constant factor on each residue class of a common period. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses
noncomputable section

def ResidueConstantFactors (f g : ℕ→ℤ) : Prop :=
  ∃ T N : ℕ, 0<T ∧ ∀ j : Fin T,
    (∀ n : ℕ, f (T*(N+n)+j)=f (T*N+j)) ∨ (∀ n : ℕ, g (T*(N+n)+j)=g (T*N+j))

theorem arbitrary_recurrence_factor_classes {f g : ℕ→ℤ} (E R : LinearRecurrence ℚ)
    (hf : E.IsSolution (fun n => (f n:ℚ))) (hg : R.IsSolution (fun n => (g n:ℚ)))
    {r d : ℕ} (hd : 0<d) (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    ResidueConstantFactors f g := by
  obtain ⟨N,L,lp,supply⟩ := descended_hosoya_stride E R hf hg prod
  let T := 2*L
  have tp : 0<T := by dsimp [T]; omega
  refine ⟨T,N+2,tp,?_⟩
  intro j
  let a := T*(N+1)+j.val
  have high : N+1≤a := (Nat.le_mul_of_pos_left _ tp).trans (Nat.le_add_right ..)
  obtain ⟨⟨F,ff⟩,⟨G,gg⟩⟩ := supply a (by omega) (by omega)
  let v (n : ℕ) := a+L*(2+2*n)
  have shift (n : ℕ) : v n=T*(N+2+n)+j := by dsimp [v,a,T];ring
  have factors (n : ℕ) : f (v n)*g (v n)=(lucasFibonacciSum (r+d*(a+2*L)+(2*(d*L))*n):ℤ) := by
    rw [prod]
    dsimp [v]
    congr 2
    ring
  have out := positive_hosoya_factor realPlace.toRingHom (r+d*(a+2*L)) (d*L) (Nat.mul_pos hd lp)
    (paritySpectrum 2 F) (paritySpectrum 2 G) (fun n => f (v n)) (fun n => g (v n))
    (positive_parity_spectrum _ _ (by decide)) (positive_parity_spectrum _ _ (by decide))
    (fun n => (parity_moment F 2 n).trans (ff _)) (fun n => (parity_moment G 2 n).trans (gg _)) factors
  simpa only [shift,Nat.add_zero] using out

#print axioms arbitrary_recurrence_factor_classes
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
