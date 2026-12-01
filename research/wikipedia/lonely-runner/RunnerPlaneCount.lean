import RunnerResidueHyperplane
import RunnerNearMissCount

/-! Count the intersection of an integer speed box with one primitive relation plane. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

def plane {k : ℕ} (N : ℕ) (b : Fin k → ℤ) : Finset (Fin k → ℕ) :=
  (box k N).filter (fun v => (∑ i,b i*(v i:ℤ))=0)

theorem plane_inj {k N : ℕ} (b : Fin (k+1) → ℤ) (i : Fin (k+1)) (hn : b i≠0)
    {v w : Fin (k+1) → ℕ} (hv : v∈plane N b) (hw : w∈plane N b)
    (hoff : ∀ j,v (i.succAbove j)=w (i.succAbove j)) : v=w := by
  have he := (mem_filter.mp hv).2
  have hq := (mem_filter.mp hw).2
  rw [Fin.sum_univ_succAbove _ i] at he hq
  simp_rw [hoff] at he
  have hh : b i*(v i:ℤ)=b i*(w i:ℤ) := by linarith
  have eq : v i=w i := by exact_mod_cast mul_left_cancel₀ hn hh
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl|⟨t,rfl⟩
  · exact eq
  · exact hoff t

theorem plane_scaled_count {k N A : ℕ} (b : Fin (k+1) → ℤ) (i : Fin (k+1))
    (hp : primitiveRow b) (hA : A=(b i).natAbs) (ha : 0<A) (hu : A≤N) :
    A*(plane N b).card≤(2*N)^k := by
  classical
  let _ : NeZero A := ⟨ha.ne'⟩
  let P := plane N b
  let f := rowMap (A:=A) b i
  have hb (v : P) (j) : v.val j≤N :=
    (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp v.property).1 j)).2
  let code (v : P) : (Fin k → Fin (N/A+1)) × f.ker :=
    ⟨fun j => ⟨v.val (i.succAbove j)/A,Nat.lt_succ_of_le (Nat.div_le_div_right (hb v _))⟩,
      ⟨fun j => (v.val (i.succAbove j):ZMod A),delete_equation b i hA v.val (mem_filter.mp v.property).2⟩⟩
  have hcode : Function.Injective code := by
    intro v w he
    apply Subtype.ext
    apply plane_inj b i (by rintro hz; simp [hz] at hA; omega) v.property w.property
    intro j
    have hq := congrArg (fun x : (Fin k → Fin (N/A+1)) × f.ker => (x.1 j).val) he
    have hr := congrArg (fun x : (Fin k → Fin (N/A+1)) × f.ker => (x.2.val j).val) he
    change v.val (i.succAbove j)/A=w.val (i.succAbove j)/A at hq
    change (v.val (i.succAbove j):ZMod A).val=(w.val (i.succAbove j):ZMod A).val at hr
    simp only [ZMod.val_natCast] at hr
    rw [← Nat.mod_add_div (v.val _) A,hr,hq,Nat.mod_add_div]
  have hc := Nat.card_le_card_of_injective code hcode
  have hcard : (plane N b).card≤(N/A+1)^k*Nat.card f.ker := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_fin] using hc
  have hk := kernel_size b i hp hA
  change Nat.card f.ker*A=A^k at hk
  have hbound : (N/A+1)*A≤2*N := by
    rw [Nat.add_mul,one_mul]
    have h := Nat.div_mul_le_self N A
    omega
  calc
    _ ≤ A*((N/A+1)^k*Nat.card f.ker) := Nat.mul_le_mul_left A hcard
    _ = (N/A+1)^k*(Nat.card f.ker*A) := by ac_rfl
    _ = ((N/A+1)*A)^k := by rw [hk,mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left hbound _

#print axioms LonelyRunnerConjecture.HalfScale.plane_scaled_count

end LonelyRunnerConjecture.HalfScale
