import Erdos34WeightedProductValues

/-! A product of independent coprime residue coordinates multiplies the
one-point weight and the inverse weight on pairs. -/

open Finset Erdos34WeightedProductValues

namespace Erdos34MultiplicativeSieve

theorem transported {G H : Type*} [Fintype G] [Fintype H] [Mul G] [Mul H]
    (e : G ≃* H) (w : H → ℝ) : capacity (fun x => w (e x))=capacity w := by
  unfold capacity
  have a : (∑ x : G,w (e x))=∑ x : H,w x := Equiv.sum_comp e.toEquiv w
  dsimp only
  rw [a]
  simp_rw [map_mul]
  have inner (x : H) : ∑ y : G,(w (x*e y))⁻¹=∑ y : H,(w (x*y))⁻¹ :=
    Equiv.sum_comp e.toEquiv (fun y => (w (x*y))⁻¹)
  simp_rw [inner]
  exact congrArg ((∑ x : H,w x)*·) (Equiv.sum_comp e.toEquiv (fun x => ∑ y : H,(w (x*y))⁻¹))

theorem tensor_sum {G H : Type*} [Fintype G] [Fintype H] (f : G → ℝ) (g : H → ℝ) :
    (∑ x : G×H,f x.1*g x.2)=(∑ x,f x)*∑ y,g y := by
  simp only [Fintype.sum_prod_type,←mul_sum,←sum_mul]

theorem separated {G H : Type*} [Fintype G] [Fintype H] [Mul G] [Mul H]
    (f : G → ℝ) (g : H → ℝ) :
    capacity (fun x : G×H => f x.1*g x.2)=capacity f*capacity g := by
  unfold capacity
  have inner (x : G×H) : (∑ y : G×H,(f (x*y).1*g (x*y).2)⁻¹) =
      (∑ y,(f (x.1*y))⁻¹)*∑ y,(g (x.2*y))⁻¹ := by
    simpa only [Prod.fst_mul,Prod.snd_mul,mul_inv_rev,mul_comm (g _)⁻¹ (f _)⁻¹] using
      tensor_sum (fun y => (f (x.1*y))⁻¹) (fun y => (g (x.2*y))⁻¹)
  dsimp only
  rw [tensor_sum f g]
  simp_rw [inner]
  rw [tensor_sum (fun x => ∑ y,(f (x*y))⁻¹) (fun x => ∑ y,(g (x*y))⁻¹)]
  ring

noncomputable def join {N M : ℕ} (cop : Nat.Coprime N M)
    (f : ZMod N → ℝ) (g : ZMod M → ℝ) (x : ZMod (N*M)) : ℝ :=
  f ((ZMod.chineseRemainder cop) x).1*g ((ZMod.chineseRemainder cop) x).2

theorem join_capacity {N M : ℕ} [NeZero N] [NeZero M] (cop : Nat.Coprime N M)
    (f : ZMod N → ℝ) (g : ZMod M → ℝ) : capacity (join cop f g)=capacity f*capacity g := by
  exact (transported (ZMod.chineseRemainder cop).toMulEquiv
    (fun x : ZMod N × ZMod M => f x.1*g x.2)).trans (separated f g)

theorem join_pos {N M : ℕ} (cop : Nat.Coprime N M) {f : ZMod N → ℝ} {g : ZMod M → ℝ}
    (hf : ∀ x,0<f x) (hg : ∀ y,0<g y) (x : ZMod (N*M)) : 0<join cop f g x :=
  mul_pos (hf _) (hg _)

end Erdos34MultiplicativeSieve
