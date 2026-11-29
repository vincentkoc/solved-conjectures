import CunninghamUnitTupleLaw
import CunninghamPrivateFactorMass

/-! First and second moments of a real linear combination of distinct
unit residue tests for a single prime. -/
namespace CunninghamChain.OrbitMoments
open Finset PrivateFactors
open scoped Classical
noncomputable section

def invPhi (q : ℕ) : ℝ := 1/(q.totient:ℝ)
def localValue {ι : Type*} [Fintype ι] (q : ℕ) (r : ι→ZMod q) (a : ι→ℝ) (z : (ZMod q)ˣ) :=
  ∑ i,if (z:ZMod q)=r i then a i else 0

private theorem sum_single {q : ℕ} [NeZero q] (r : ZMod q) (hu : IsUnit r) (v : ℝ) :
    (∑ z : (ZMod q)ˣ,if (z:ZMod q)=r then v else 0)=v := by
  obtain ⟨u,rfl⟩ := hu
  simp only [Units.val_inj]
  simp

theorem sum_local {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (r : ι→ZMod q)
    (unit : ∀ i,IsUnit (r i)) (a : ι→ℝ) :
    ∑ z : (ZMod q)ˣ,localValue q r a z=∑ i,a i := by
  unfold localValue
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_single _ (unit i) _

private theorem localValue_sq {ι : Type*} [Fintype ι] {q : ℕ} (r : ι→ZMod q)
    (inj : Function.Injective r) (a : ι→ℝ) (z : (ZMod q)ˣ) :
    (localValue q r a z)^2=localValue q r (fun i => (a i)^2) z := by
  by_cases hit : ∃ i,(z:ZMod q)=r i
  · obtain ⟨i,h⟩ := hit
    have sel (j : ι) : (z:ZMod q)=r j ↔ i=j := by rw [h,inj.eq_iff]
    simp [localValue,sel]
  · push Not at hit
    simp [localValue,hit]

def increment {ι : Type*} [Fintype ι] (q : ℕ) (r : ι→ZMod q) (a : ι→ℝ) (z : (ZMod q)ˣ) :=
  localValue q r a z-invPhi q*∑ i,a i

theorem increment_moments {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (r : ι→ZMod q)
    (unit : ∀ i,IsUnit (r i)) (inj : Function.Injective r) (a : ι→ℝ) :
    (∑ z : (ZMod q)ˣ,invPhi q*increment q r a z)=0 ∧
    (∑ z : (ZMod q)ˣ,invPhi q*(increment q r a z)^2)=
      invPhi q*(∑ i,(a i)^2)-(invPhi q*(∑ i,a i))^2 := by
  have qp : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have one : invPhi q*(q.totient:ℝ)=1 := by dsimp [invPhi];field_simp
  constructor
  · simp only [increment,←mul_sum,sum_sub_distrib,sum_local r unit,sum_const,card_univ,
      ZMod.card_units_eq_totient,nsmul_eq_mul]
    linear_combination -(invPhi q*(∑ i,a i))*(one)
  · simp only [increment,sub_sq,←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
      ZMod.card_units_eq_totient,nsmul_eq_mul,localValue_sq r inj,sum_local r unit,←sum_mul]
    linear_combination (invPhi q*(∑ i,a i))^2*one

theorem increment_bound {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q] (r : ι→ZMod q)
    (a : ι→ℝ) (z : (ZMod q)ˣ) : |increment q r a z| ≤ 2*∑ i,|a i| := by
  have vp : |localValue q r a z|≤∑ i,|a i| := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    split_ifs <;> simp
  have u : |invPhi q|≤1 := by
    have h := Nat.totient_pos.mpr (NeZero.pos q)
    rw [abs_of_nonneg (by dsimp [invPhi];positivity),invPhi]
    exact (div_le_one (by exact_mod_cast h)).mpr (by exact_mod_cast h)
  apply (abs_sub ..).trans
  rw [abs_mul]
  have h := mul_le_mul u (abs_sum_le_sum_abs a univ) (abs_nonneg _) zero_le_one
  linarith

#print axioms increment_moments
#print axioms increment_bound
end
end CunninghamChain.OrbitMoments
