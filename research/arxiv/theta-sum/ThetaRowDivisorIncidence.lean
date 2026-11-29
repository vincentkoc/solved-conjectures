import ThetaHorizontalBlockMoment

/-! Counting the possible odd moduli of a short linear form in two signed frequencies. -/
namespace Arxiv.«2501.03234».ThetaRowDivisorIncidence
open Finset ThetaHorizontalBlockMoment
noncomputable section
open scoped Classical

def signed (M : ℕ) : Finset ℤ :=
  (range M).image (fun i : ℕ => ((i:ℤ)+1)) ∪ (range M).image (fun i : ℕ => -((i:ℤ)+1))

theorem mem_signed {M : ℕ} {z : ℤ} : z∈signed M ↔ z≠0 ∧ z.natAbs≤M := by
  simp only [signed,mem_union,mem_image,mem_range]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩) <;> omega
  · rintro ⟨hz,hm⟩
    by_cases h : 0<z
    · left;exact ⟨z.natAbs-1,by omega,by omega⟩
    · right;exact ⟨z.natAbs-1,by omega,by omega⟩

def reciprocal (z : ℤ) := (z.natAbs:ℝ)⁻¹

theorem signed_mass (M : ℕ) : (∑ z∈signed M,reciprocal z)=2*(harmonic M:ℝ) := by
  have hdis : Disjoint ((range M).image (fun i : ℕ => ((i:ℤ)+1))) ((range M).image (fun i : ℕ => -((i:ℤ)+1))) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,hj⟩ := mem_image.mp hz'
    omega
  rw [signed,sum_union hdis,sum_image (by intro i _ j _ h;dsimp at h;omega),sum_image (by intro i _ j _ h;dsimp at h;omega)]
  have ha (i : ℕ) : ((i:ℤ)+1).natAbs=i+1 := by omega
  simp only [reciprocal,Int.natAbs_neg,ha,harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  ring

def forms (p : ℕ) := signed (p/2) ×ˢ signed (p/2)
def pairWeight (x : ℤ×ℤ) := reciprocal x.1*reciprocal x.2
def form (p : ℕ) (x : ℤ×ℤ) := (p:ℤ)*x.2-x.1

def cost (p u : ℕ) := ∑ x∈(forms p).filter (fun x => (u:ℤ)∣form p x),pairWeight x

theorem form_bounds {p : ℕ} (hp : 2≤p) {x : ℤ×ℤ} (hx : x∈forms p) :
    form p x≠0 ∧ (form p x).natAbs≤p^4 := by
  obtain ⟨hh,hr⟩ := mem_product.mp hx
  obtain ⟨_,ha⟩ := mem_signed.mp hh
  obtain ⟨h₀,hb⟩ := mem_signed.mp hr
  have hr₁ : 1≤x.2.natAbs := by omega
  constructor
  · intro h
    have he : (p:ℤ)*x.2=x.1 := sub_eq_zero.mp h
    have h' := congrArg Int.natAbs he
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h'
    have hu := Nat.mul_le_mul_left p hr₁
    omega
  · have h := Int.natAbs_add_le ((p:ℤ)*x.2) (-x.1)
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,←sub_eq_add_neg] at h
    apply h.trans
    have hmul := Nat.mul_le_mul_left p (hb.trans (Nat.div_le_self ..))
    have hs : p^2≤p^3 := Nat.pow_le_pow_right (by omega : 0<p) (by decide)
    have hs' : p^3≤p^4 := Nat.pow_le_pow_right (by omega : 0<p) (by decide)
    nlinarith only [hmul,ha.trans (Nat.div_le_self ..),Nat.mul_le_mul_right (p^2) hp,
      Nat.le_self_pow (by decide : 2≠0) p,hs']

theorem incidence {p : ℕ} (hp : 2≤p) (J : ℕ) :
    (∑ j∈range J,cost p (2*j+1)) ≤ (divisorMax p:ℝ)*(2*(harmonic (p/2):ℝ))^2 := by
  have count (x : ℤ×ℤ) (hx : x∈forms p) :
      ((range J).filter (fun j => ((2*j+1:ℕ):ℤ)∣form p x)).card ≤ divisorMax p := by
    obtain ⟨hn,hh⟩ := form_bounds hp hx
    let N := (form p x).natAbs
    have hN : N≠0 := by simpa [N] using hn
    apply (card_le_card_of_injOn (f:=fun j : ℕ => 2*j+1) (t:=N.divisors) _ (by intro a _ b _ h;dsimp at h;omega)).trans
    · exact le_sup (f:=fun t : ℕ => t.divisors.card) (mem_range.mpr (by omega))
    · intro j hj
      exact Nat.mem_divisors.mpr ⟨by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (mem_filter.mp hj).2,hN⟩
  have hw (x : ℤ×ℤ) : 0≤pairWeight x := by unfold pairWeight reciprocal;positivity
  simp only [cost,sum_filter]
  rw [sum_comm]
  calc _ ≤ ∑ x∈forms p, (divisorMax p:ℝ)*pairWeight x := by
         apply sum_le_sum
         intro x hx
         rw [←sum_filter,sum_const,nsmul_eq_mul]
         exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count x hx)) (hw x)
       _ = _ := by
         rw [←mul_sum,forms,sum_product]
         simp only [pairWeight,←mul_sum,←sum_mul,signed_mass]
         ring
#print axioms signed_mass
#print axioms incidence
end
end Arxiv.«2501.03234».ThetaRowDivisorIncidence
