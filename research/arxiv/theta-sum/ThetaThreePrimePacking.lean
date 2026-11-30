import ThetaPairwiseResidueTables
import Mathlib.Data.Nat.Factorization.LCM

/-! Three distinct primes above the square root give conductors visible to the full lcm and invisible to every pair of residues. -/
open Finset
namespace Arxiv.«2501.03234».ThetaThreePrimePacking
open ThetaPairwiseResidueTables (covers joint level)

lemma clash {H n p q : ℕ} (hn : n∈Icc 1 H) (hp : p.Prime) (hq : q.Prime) (diff : p≠q)
    (lp : H.sqrt<p) (lq : H.sqrt<q) (dp : p∣n) (dq : q∣n) : False := by
  have both := ((Nat.coprime_primes hp hq).mpr diff).mul_dvd_of_dvd_of_dvd dp dq
  have big := (Nat.lt_succ_sqrt H).trans_le (Nat.mul_le_mul lp lq)
  exact big.not_ge ((Nat.le_of_dvd (mem_Icc.mp hn).1 both).trans (mem_Icc.mp hn).2)

theorem invisible {H p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (lp : H.sqrt<p)
    (pq : p<q) (qr : q<r) : ¬covers H (p*q*r) := by
  rintro ⟨⟨a,b⟩,pair,dvd⟩
  have aH := (mem_product.mp pair).1
  have bH := (mem_product.mp pair).2
  have all : p*q*r∣a*b := dvd.trans (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have pp := hp.dvd_mul.mp (((dvd_mul_right p q).trans (dvd_mul_right (p*q) r)).trans all)
  have qq := hq.dvd_mul.mp (((dvd_mul_left q p).trans (dvd_mul_right (p*q) r)).trans all)
  have rr := hr.dvd_mul.mp ((dvd_mul_left r (p*q)).trans all)
  have sq := lp.trans pq
  have sr := sq.trans qr
  rcases pp with pa|pb <;> rcases qq with qa|qb
  · exact clash aH hp hq pq.ne lp sq pa qa
  · rcases rr with ra|rb
    · exact clash aH hp hr (pq.trans qr).ne lp sr pa ra
    · exact clash bH hq hr qr.ne sq sr qb rb
  · rcases rr with ra|rb
    · exact clash aH hq hr qr.ne sq sr qa ra
    · exact clash bH hp hr (pq.trans qr).ne lp sr pb rb
  · exact clash bH hp hq pq.ne lp sq pb qb

theorem present {H p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p<q) (qr : q<r) (hi : r≤H) : p*q*r∣level H := by
  have sub (t : ℕ) (pos : 0<t) (le : t≤H) : t∣level H :=
    dvd_lcm (f:=id) (mem_Icc.mpr ⟨pos,le⟩)
  have cop := (Nat.coprime_primes hp hq).mpr pq.ne
  have rp := (Nat.coprime_primes hp hr).mpr (pq.trans qr).ne
  have rq := (Nat.coprime_primes hq hr).mpr qr.ne
  exact (rp.mul_left rq).mul_dvd_of_dvd_of_dvd
    (cop.mul_dvd_of_dvd_of_dvd (sub _ hp.pos (pq.trans_le (qr.trans_le hi).le).le)
      (sub _ hq.pos (qr.trans_le hi).le)) (sub _ hr.pos hi)

end Arxiv.«2501.03234».ThetaThreePrimePacking
#print axioms Arxiv.«2501.03234».ThetaThreePrimePacking.invisible
#print axioms Arxiv.«2501.03234».ThetaThreePrimePacking.present
