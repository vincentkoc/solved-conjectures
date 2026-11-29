import ThetaHarmonicCollisions
import ThetaPointwiseOrders

/-! The bounded diagonal in a fourth power of a short harmonic polynomial. -/
namespace Arxiv.«2501.03234».ThetaHarmonicProductGrid
open Finset Real ThetaHarmonicCollisions
noncomputable section

def grid (N : ℕ) := Ico 1 N ×ˢ Ico 1 N
def label (i : ℕ×ℕ) := i.1*i.2
def w (i : ℕ×ℕ) := coeff (label i)
def diagonal (N : ℕ) := ∑ u∈grid N,∑ v∈grid N,if label u=label v then w u*w v else 0

theorem pos {N : ℕ} {i : ℕ×ℕ} (hi : i∈grid N) : 0 < label i := by
  exact Nat.mul_pos (mem_Ico.mp (mem_product.mp hi).1).1 (mem_Ico.mp (mem_product.mp hi).2).1

theorem total (N : ℕ) : ∑ u∈grid N,w u≤(harmonic N:ℝ)^2 := by
  have h := ThetaHarmonicCollisions.total (K:=N) (Ico 1 N) (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
  have e : ∑ u∈grid N,w u=(∑ n∈Ico 1 N,coeff n)^2 := by
    simp only [grid,sum_product,w,coeff,label,Nat.cast_mul,mul_inv_rev,pow_two,sum_mul,mul_sum]
  rw [e];exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by unfold coeff;positivity)) h 2

private theorem solutions (N n : ℕ) (hn : 0 < n) :
    ((grid N).filter (fun v => n=label v)).card≤n.divisors.card := by
  let s := (grid N).filter (fun v => n=label v)
  have hprod (v : ℕ×ℕ) (hv : v∈s) : v.1*v.2=n := (mem_filter.mp hv).2.symm
  have hi : Set.InjOn (fun x : ℕ×ℕ => x.1) (↑s : Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    change a=c at he;subst c
    have ha := (mem_Ico.mp (mem_product.mp (mem_filter.mp hab).1).1).1
    have eqn : a*b=a*d := (hprod _ hab).trans (hprod _ hcd).symm
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha eqn)
  have sub : s.image Prod.fst⊆n.divisors := by
    intro a ha;obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨⟨v.2,(hprod _ hv).symm⟩,hn.ne'⟩
  simpa only [card_image_of_injOn hi] using card_le_card sub

private def t (n : ℕ) : ℝ := (n:ℝ)^(-(3/2):ℝ)

theorem bounded : ∃ A : ℝ,0 < A ∧ ∀ N,diagonal N≤A := by
  obtain ⟨C,hC,H⟩ := ThetaPointwiseOrders.divisor_bound (by norm_num : (0:ℝ)<1/2)
  have ht : Summable t := Real.summable_nat_rpow.mpr (by norm_num)
  let V := ∑' n : ℕ,t n
  refine ⟨1+C*V^2,by positivity,?_⟩
  intro N
  have row (u : ℕ×ℕ) (hu : u∈grid N) :
      (∑ v∈grid N,if label u=label v then w u*w v else 0)≤C*(t u.1*t u.2) := by
    let n := label u
    have hn : 0 < n := pos hu
    let s := (grid N).filter (fun v => n=label v)
    have e : (∑ v∈grid N,if n=label v then w u*w v else 0)=s.card*(n:ℝ)⁻¹^2 := by
      rw [←sum_filter]
      calc _ = ∑ _v∈s,(n:ℝ)⁻¹^2 := sum_congr rfl (fun v hv => by
              change (n:ℝ)⁻¹*(label v:ℝ)⁻¹=_
              rw [←(mem_filter.mp hv).2,pow_two])
           _ = _ := by simp
    rw [e]
    have hc : (s.card:ℝ)≤C*(n:ℝ)^(1/2:ℝ) := (Nat.cast_le.mpr (solutions N n hn)).trans (H n hn)
    apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
    have he : (n:ℝ)⁻¹^2=(n:ℝ)^(-(2:ℝ)) := by rw [Real.rpow_neg (by positivity),Real.rpow_two,inv_pow]
    rw [mul_assoc,he,←Real.rpow_add (Nat.cast_pos.mpr hn)]
    norm_num
    dsimp [n,label,t]
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    exact Or.inl rfl
  have hv : ∑ i∈Ico 1 N,t i≤V := ht.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have e : (∑ u∈grid N,C*(t u.1*t u.2))=C*(∑ i∈Ico 1 N,t i)^2 := by
    rw [←mul_sum];simp [grid,sum_product,pow_two,sum_mul,mul_sum,mul_comm]
  have h := (sum_le_sum row).trans_eq e
  exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)) hv 2) hC.le).trans (by linarith))

#print axioms total
#print axioms bounded
end
end Arxiv.«2501.03234».ThetaHarmonicProductGrid
