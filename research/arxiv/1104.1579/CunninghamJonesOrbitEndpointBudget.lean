import CunninghamJonesMarkedOrbitBudget
import CunninghamJonesReflectedMarkMass
import CunninghamJonesWeightedEndpointPath

/-! The 61,440 quotient charges orbit copies to both ends of the same
reflected polynomial arising from a putative factorization. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra Finset Polynomial
open scoped Polynomial

theorem endpoint_budget {j : ℕ} (large : 61440∣j+1) (t : ZMod (j+1))
    (localT : ZMod.castHom large (ZMod 61440) t=961)
    (co₁ : Nat.Coprime 11 (j+1)) (co₂ : Nat.Coprime 31 (j+1)) {v u : ℕ}
    (power₁ : t=11^v) (power₂ : t=31^u) (g : ℤ[X]) (gd : g.natDegree≤j)
    (gs : g.eval 1=(342:ℤ)+j)
    (corr : g*reflect j g=jonesSumPolynomial 342 j*reflect j (jonesSumPolynomial 342 j)) :
    ∃ c : ℤ, 0≤c ∧ c<4 ∧ ∀ n≤28, Weighted.spent c g j n≤116281 := by
  let H := foldPoly (j+1) g-ones (j+1)
  let π := ZMod.castHom large (ZMod 61440)
  let w (i : ZMod (j+1)) := (H.coeff i)^2
  have jp := Nat.le_of_dvd (Nat.succ_pos j) large
  have mass := full_mark_mass g gd gs corr
  obtain ⟨a,s,hsg,tr⟩ := signed_translation H mass co₁ co₂ power₁ power₂
  have unit : IsUnit t := by
    rw [power₁]
    exact (ZMod.isUnit_iff_coprime 11 (j+1)).mpr co₁ |>.pow _
  have invariant := translation_squares unit hsg tr
  have total := square_total mass
  obtain ⟨center,hcenter⟩ := translated_center π t a unit localT w invariant total
  let c : ℤ := center.val
  have hc : (c:ZMod 61440)=center := by simp [c]
  refine ⟨c%4,by omega,by omega,?_⟩
  intro n hn
  have h := two_sides_budget n (by omega) π t a localT c (hc ▸ hcenter) w
    (fun i => sq_nonneg _) invariant
  change ∑ k ∈ range n, _ ≤ ∑ i,(H.coeff i)^2 at h
  rw [total] at h
  have each (k : ℕ) (small : k<n) :
      w (k:ZMod (j+1))=(g.coeff k-1)^2 ∧ w (-1-(k:ZMod (j+1)))=(g.coeff (j-k)-1)^2 := by
    have kj : k<j+1 := by omega
    have lj : k≤j := by omega
    have vk := ZMod.val_natCast_of_lt kj
    have sub : (-1-(k:ZMod (j+1))).val=j-k := by
      rw [ZMod.val_sub (by rw [ZMod.val_neg_one,vk];exact lj),ZMod.val_neg_one,vk]
    simp [w,H,fold_coeff _ gd,vk,sub]
  have convertCost : (Weighted.spent (c%4) g j n:ℤ) =
      ∑ k ∈ range n, ((copies (c%4) k:ℤ)*w (k:ZMod (j+1))+
        (copies (c%4) (-1-(k:ℤ)):ℤ)*w (-1-(k:ZMod (j+1)))) := by
    unfold Weighted.spent Weighted.cost
    push_cast
    apply sum_congr rfl
    intro k hk
    obtain ⟨lo,hi⟩ := each k (mem_range.mp hk)
    rw [lo,hi]
    simp [sq_abs]
  exact_mod_cast convertCost.trans_le h

#print axioms endpoint_budget
end CunninghamChain.CyclicJones
