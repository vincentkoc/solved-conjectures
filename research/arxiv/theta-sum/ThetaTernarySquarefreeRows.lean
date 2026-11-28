import ThetaTernaryPeriodicBias
import Mathlib.RingTheory.Radical.NatInt

/-! Translating the third unit summand through the squarefree radical leaves
the other two coordinates and their entire joint finite distribution fixed. -/
namespace Arxiv.«2501.03234».ThetaTernarySquarefreeRows
open UniqueFactorizationMonoid Finset ThetaTernaryResidueKernel ThetaTernaryPeriodicBias ThetaPeriodMeans
noncomputable section
variable {M : ℕ} [NeZero M]

def Same (x y : ZMod M) := ∀ q : ℕ,∀ _hq : q.Prime,∀ hd : q∣M,
  ZMod.castHom hd (ZMod q) x=ZMod.castHom hd (ZMod q) y

private theorem unit_test (x : ZMod M)
    (h : ∀ q : ℕ,∀ _hq : q.Prime,∀ hd : q∣M,ZMod.castHom hd (ZMod q) x≠0) : IsUnit x := by
  rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
  apply Nat.coprime_of_dvd
  intro q hq hv hd
  apply h q hq hd
  rw [←ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hv

private def shift {x y : ZMod M} (h : Same x y) (a : U M) : U M :=
  (unit_test ((a:ZMod M)+y-x) (by
    intro q hq hd
    let : Fact q.Prime := ⟨hq⟩
    rw [map_sub,map_add,←h q hq hd,add_sub_cancel_right]
    exact (Units.map (ZMod.castHom hd (ZMod q)).toMonoidHom a).ne_zero)).unit

private theorem val_shift {x y : ZMod M} (h : Same x y) (a : U M) :
    (shift h a:ZMod M)=(a:ZMod M)+y-x := IsUnit.unit_spec _

private def lift {x y : ZMod M} (h : Same x y) (t : T M) : T M := (t.1,t.2.1,shift h t.2.2)

private theorem lift_mem {x y : ZMod M} (h : Same x y) {t : T M} (ht : t∈rows x) :
    lift h t∈rows y := by
  have hh := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_univ _,by simp only [lift,val_shift];linear_combination hh⟩

private theorem inv {x y : ZMod M} (h : Same x y) (k : Same y x) (t : T M) :
    lift k (lift h t)=t := by
  rcases t with ⟨a,b,c⟩
  have hc : shift k (shift h c)=c := Units.ext (by simp only [val_shift];ring)
  exact congrArg (fun u : U M => (a,b,u)) hc

/-- Every joint test of the first two unit summands is invariant. -/
theorem sums {x y : ZMod M} (h : Same x y) (f : U M → U M → ℝ) :
    ∑ t∈rows x,f t.1 t.2.1=∑ t∈rows y,f t.1 t.2.1 := by
  let k : Same y x := fun q hq hd => (h q hq hd).symm
  exact sum_bij' (fun t _ => lift h t) (fun t _ => lift k t)
    (fun _ ht => lift_mem h ht) (fun _ ht => lift_mem k ht)
    (fun t _ => inv h k t) (fun t _ => inv k h t) (fun _ _ => rfl)

theorem row {x y : ZMod M} (h : Same x y) (g : U M → ℝ) :
    rowMean x g=rowMean y g := by
  have hcnt := sums h (fun _ _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hcnt
  exact congrArg₂ (·/·) (sums h (fun a _ => g a)) hcnt

theorem period (g : ℕ → ℝ) : OnMod (radical M) (image M g) := by
  intro n
  apply row
  intro q hq hd
  have hm : q∈M.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,NeZero.ne M⟩
  have hr : q∣radical M := by rw [Nat.radical_eq_prod_primeFactors];exact dvd_prod_of_mem id hm
  simp only [map_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.of_dvd hr (Nat.mod_modEq n (radical M)))

#print axioms sums
#print axioms row
#print axioms period
end
end Arxiv.«2501.03234».ThetaTernarySquarefreeRows
