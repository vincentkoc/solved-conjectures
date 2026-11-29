import ThetaHardyRotationRows
import ThetaHardyRotationLargeQuotient

/-! A large original Hardy row forces a large quotient at a Dirichlet approximant to its rotation. -/
noncomputable section
namespace Arxiv.«2501.03234».ThetaHardyRotationInverse
open ThetaHardyRotationRows ThetaHardyRotationQuotients ThetaHardyRotationBlock ThetaHardyRotationPeeling

theorem extract {h p T A : ℕ} (hp : 0<p) (cube : p<T^3)
    (large : (1+6*(T*Nat.log 2 (2*p)+2*A):ℕ)< |S' h p|) :
    ∃ m : ℕ,0< m ∧ m≤p ∧ ∃ q : ℚ,approximates (slope h p) m q ∧ A< m/q.den := by
  obtain ⟨ks,raw,product,len,each⟩ := certificate (slope h p) 0 p
  have prod : ks.prod≤p := by simpa only [max_eq_right (show 1≤p by omega)] using product
  have length : ks.length≤Nat.log 2 (2*p) := Nat.le_log_of_pow_le (by decide) (by simpa only [max_eq_right (show 1≤2*p by omega)] using len)
  by_contra no
  have maxk (k) (hk : k∈ks) : k≤A := by
    obtain ⟨_,m,mp,le,q,v,rfl⟩ := each k hk
    exact le_of_not_gt (fun g => no ⟨m,mp,le,q,v,g⟩)
  have trim := ThetaHardyRotationLargeQuotient.two T A p cube ks (fun k hk => (each k hk).1) maxk prod
  have lim : ks.sum≤T*Nat.log 2 (2*p)+2*A :=
    trim.trans (Nat.add_le_add_right (Nat.mul_le_mul_left T length) _)
  have final : |S' h p|≤1+6*(ks.sum:ℤ) := by
    rw [original h p hp]
    exact (abs_sub ..).trans (by simpa using add_le_add_right raw (1:ℤ))
  have sq : (ks.sum:ℤ)≤((T*Nat.log 2 (2*p)+2*A:ℕ):ℤ) := by exact_mod_cast lim
  push_cast at large sq
  omega

end Arxiv.«2501.03234».ThetaHardyRotationInverse
#print axioms Arxiv.«2501.03234».ThetaHardyRotationInverse.extract
