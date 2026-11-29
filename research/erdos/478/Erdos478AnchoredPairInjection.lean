import Erdos478HyperbolicAnchorBudget
import Erdos478AnchoredWindowInjectivity

/-! Each actual factorial collision supplies a different numerator and gap in a fixed lifted window. -/
namespace Erdos478.AnchoredMass
open Finset RationalStarts PrimeSpacing WindowAverage
noncomputable section

def InBox (T b H : ℕ) (u : ℤ) := -(2*(T:ℤ))≤u ∧ u+(b:ℤ)*H≤2*(T:ℤ)

def HasAnchor (p a H T Q : ℕ) := ∃ b : ℕ,0<b ∧ b≤Q ∧ b*H≤T ∧
    ∃ u : ℤ,InBox T b H u ∧ (u:ZMod p)=(b:ZMod p)*a

theorem energy_per_span {p a H T b : ℕ} (hp : p.Prime) (ha : 0<a) (endpt : a+H<p)
    (hb : 0<b) (budget : b*H≤T) {u : ℤ} (short : InBox T b H u)
    (lift : (u:ZMod p)=(b:ZMod p)*a) : (pairEnergy p a H:ℝ)/H≤denominatorMass p T b := by
  let S := (range (H+1)).sigma fun s => (range s).filter fun i => (a+i).factorial%p=(a+s).factorial%p
  let key (z : (_ : ℕ) × ℕ) : ℕ×ℤ := (z.1-z.2,u+(b:ℤ)*z.2)
  let f (v : ℕ×ℤ) := gapWeight p v.1 b v.2
  have facts (z : (_ : ℕ) × ℕ) (hz : z∈S) :
      z.1≤H ∧ z.2<z.1 ∧ (a+z.2).factorial%p=(a+z.1).factorial%p := by
    simpa only [S,mem_sigma,mem_range,Nat.lt_succ_iff,mem_filter] using hz
  have inj : Set.InjOn key (S:Set _) := by
    intro x hx y hy eq
    have xx := facts x hx
    have yy := facts y hy
    obtain ⟨ek,ex⟩ := Prod.mk.inj eq
    have bi : (b:ℤ)≠0 := by exact_mod_cast hb.ne'
    have rr : x.2=y.2 := by exact_mod_cast mul_left_cancel₀ bi (add_left_cancel ex)
    exact Sigma.ext (by omega) (heq_of_eq rr)
  let box := (Icc 2 (T/b)) ×ˢ numerators T
  have visit (z : (_ : ℕ) × ℕ) (hz : z∈S) :
      key z∈box ∧ 1/(H:ℝ)≤f (key z) := by
    obtain ⟨top,lt,eq⟩ := facts z hz
    let k := z.1-z.2
    let x := u+(b:ℤ)*z.2
    have ek : a+z.2+k=a+z.1 := by dsimp [k];omega
    have hit : Collision p (a+z.2) k := ⟨by omega,by dsimp [k];omega,by omega,by simpa only [ek] using eq⟩
    have hk := collision_two_le hp hit
    have kH : k≤H := by dsimp [k];omega
    have inside : x∈numerators T := by
      have off : (z.2:ℤ)≤H := by exact_mod_cast (show z.2≤H by omega)
      have nonneg : 0≤(b:ℤ)*z.2 := by positivity
      have cap := mul_le_mul_of_nonneg_left off (Int.natCast_nonneg b)
      apply mem_Icc.mpr
      dsimp only [x]
      exact ⟨by linarith only [short.1,nonneg],by linarith only [short.2,cap]⟩
    have congruence : (x:ZMod p)=(b:ZMod p)*(a+z.2:ℕ) := by
      dsimp only [x];push_cast;rw [lift];ring
    have divides := prime_dvd_norm hp hit x b congruence
    have one : 1≤(RationalStarts.norm k x b).factorization p :=
      hp.factorization_pos_of_dvd (norm_pos hk x hb).ne' divides
    have kr : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,kH.trans ((Nat.le_div_iff_mul_le hb).mpr
      (by simpa only [mul_comm H b] using budget))⟩,inside⟩,?_⟩
    change 1/(H:ℝ)≤((RationalStarts.norm k x b).factorization p:ℝ)/k
    exact (one_div_le_one_div_of_le kr (Nat.cast_le.mpr kH)).trans (div_le_div_of_nonneg_right (by exact_mod_cast one) kr.le)
  have card : S.card=pairEnergy p a H := by simp only [S,card_sigma,card_filter,pairEnergy]
  have sub : S.image key⊆box := by intro v hv;obtain ⟨z,hz,rfl⟩ := mem_image.mp hv;exact (visit z hz).1
  calc (pairEnergy p a H:ℝ)/H = ∑ _z∈S,1/(H:ℝ) := by rw [sum_const,nsmul_eq_mul,card];ring
       _ ≤ ∑ z∈S,f (key z) := sum_le_sum fun z hz => (visit z hz).2
       _ = ∑ v∈S.image key,f v := (sum_image inj).symm
       _ ≤ ∑ v∈box,f v := sum_le_sum_of_subset_of_nonneg sub fun v _ _ => gap_weight_nonneg ..
       _ = denominatorMass p T b := sum_product ..

theorem anchored_energy {p a H T Q : ℕ} (hp : p.Prime) (ha : 0<a) (endpt : a+H<p)
    (anchor : HasAnchor p a H T Q) : (pairEnergy p a H:ℝ)/H≤anchorMass p T Q := by
  obtain ⟨b,hb,bq,cost,u,short,lift⟩ := anchor
  by_cases zero : H=0
  · rw [zero,Nat.cast_zero,div_zero];exact anchor_nonneg ..
  have mult : b*1≤b*H := Nat.mul_le_mul_left b (by omega)
  rw [Nat.mul_one] at mult
  have inside : b∈Icc 1 (min T Q) := mem_Icc.mpr ⟨hb,le_min (mult.trans cost) bq⟩
  apply (energy_per_span hp ha endpt hb cost short lift).trans
  exact single_le_sum (f:=denominatorMass p T) (fun z _ => denominator_nonneg p T z) inside

#print axioms InBox
#print axioms HasAnchor
#print axioms energy_per_span
#print axioms anchored_energy
end
end Erdos478.AnchoredMass
