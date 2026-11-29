import Erdos478BoxedCollisionEnergy

/-! A uniform finite bound for the image loss in every positive factorial window. -/
namespace Erdos478.EndpointSpacing
open Finset PrimeSpacing WindowAverage
open scoped Classical
noncomputable section

theorem window_energy_bound {p a H h r : ℕ} (hp : p.Prime) (ha : 1≤a)
    (endpt : a+H<p) (span : H≤h) (hr : 0<r) :
    pairEnergy p a H ≤ (H/r+1)^2 + (endpointCert h r).factorization p := by
  let S := (range (H+1)).sigma fun s => (range s).filter fun i => (a+i).factorial%p=(a+s).factorial%p
  let edge (u : (_ : ℕ) × ℕ) : ℕ×ℕ := (a+u.2,u.1-u.2)
  have facts (u : (_ : ℕ) × ℕ) (hu : u∈S) :
      u.1≤H ∧ u.2<u.1 ∧ (a+u.2).factorial%p=(a+u.1).factorial%p := by
    simpa only [S,mem_sigma,mem_range,Nat.lt_succ_iff,mem_filter] using hu
  have inj : Set.InjOn edge (S : Set _) := by
    intro x hx y hy eq
    have xx := facts x hx
    have yy := facts y hy
    have e := Prod.mk.inj eq
    have right : x.2=y.2 := by omega
    exact Sigma.ext (by omega) (heq_of_eq right)
  have card : (S.image edge).card=pairEnergy p a H := by
    rw [card_image_of_injOn inj]
    simp only [S,card_sigma,card_filter,pairEnergy]
  have valid (x : ℕ×ℕ) (hx : x∈S.image edge) :
      Collision p x.1 x.2 ∧ a≤x.1 ∧ x.1+x.2≤a+H := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,lt,eq⟩ := facts u hu
    dsimp only [edge,Collision]
    have e : a+u.2+(u.1-u.2)=a+u.1 := by omega
    rw [e]
    exact ⟨⟨by omega,by omega,by omega,eq⟩,by omega,by omega⟩
  rw [←card]
  have pow := (hp.pow_dvd_iff_le_factorization (endpointCert_pos h r).ne').mp (closeMass_power hp h r)
  exact (boxed_collisions hr span (S.image edge) valid).trans (Nat.add_le_add_left pow _)

theorem window_loss_bound {p a H h r : ℕ} (hp : p.Prime) (ha : 1≤a)
    (endpt : a+H<p) (span : H≤h) (hr : 0<r) :
    loss p a H ≤ (H/r+1)^2 + (endpointCert h r).factorization p :=
  (loss_le_energy p a H).trans (window_energy_bound hp ha endpt span hr)

#print axioms window_energy_bound
#print axioms window_loss_bound
end
end Erdos478.EndpointSpacing
