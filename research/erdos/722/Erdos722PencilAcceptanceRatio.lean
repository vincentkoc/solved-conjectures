import Erdos722PencilStabilizerCounts
import Erdos722PrimeSubfieldAutomorphisms

/-! Exact relative acceptance among one-pencil candidates. With subfield
order s and extension degree m+1, the numerator m+1 and the product of
the m remaining general-linear factors are independent of the second
proper subfield chosen. -/
namespace Erdos722.SublinePencils
open OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem pencil_acceptance_ratio (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (E F : Subfield K) [Fintype E] [Fintype F] (ep : E≠⊤) (fp : F≠⊤)
    (ec : 2<Fintype.card E) (fc : 2<Fintype.card F) {e m : ℕ}
    (size : Fintype.card E=p^e) (dim : Module.finrank E K=m+1)
    {t s : OnePoint K} (ts : t≠s) :
    Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t ∧ sendsPencil F u s} *
      (∏ i : Fin m,(Fintype.card K-Fintype.card E^(i.val+1))) =
      (m+1)*Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t} := by
  have ambient : Fintype.card K=p^(e*(m+1)) := by rw [Module.card_eq_pow_finrank (K:=E),dim,size,pow_mul]
  rw [two_pencil_count E F ep fp ec fc ts,one_pencil_count E ep ec t,
    prime_power_automorphisms p ambient,prime_power_automorphisms p size,dim,Fin.prod_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ]
  ring

theorem tail_exceeds_degree {s m : ℕ} (hs : 2<s) (hm : 0<m) :
    m+1 < ∏ i : Fin m,(s^(m+1)-s^(i.val+1)) := by
  have powlt (i : Fin m) : s^(i.val+1)<s^(m+1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  let last : Fin m := ⟨m-1,by omega⟩
  have bound := Finset.single_le_prod' (s:=univ) (f:=fun i : Fin m ↦ s^(m+1)-s^(i.val+1))
    (fun i _ ↦ Nat.sub_pos_of_lt (powlt i)) (mem_univ last)
  have lastval : last.val+1=m := Nat.sub_add_cancel hm
  rw [lastval,pow_succ] at bound
  have pm : m<s^m := Nat.lt_pow_self (by omega)
  have hs' : 2*s^m<s^m*s := by simpa [mul_comm] using (Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (by omega) (n:=m)))
  rw [pow_succ s m]
  omega

#print axioms pencil_acceptance_ratio
#print axioms tail_exceeds_degree
end Erdos722.SublinePencils
