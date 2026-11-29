import LucasFibonacciIsolatedDivisors
import HosoyaDominantValuations

/-! Each site in a square-root-length two-diagonal window has a prime whose
valuation is strictly larger than its total valuation at the other sites. -/
namespace Arxiv.«2211.10788».WindowValuations
open Finset HosoyaNeighbor

abbrev Site := HosoyaNeighbor × ℕ
def val (u : Site) : ℕ := u.1.value u.2
def sites (n H : ℕ) := (univ : Finset HosoyaNeighbor) ×ˢ Icc n (n+H)

theorem sites_card (n H : ℕ) : (sites n H).card=2*(H+1) := by
  simp [sites,show Fintype.card HosoyaNeighbor=2 by decide]
  omega

theorem site_gcd_le {u v : Site} {H : ℕ} (ne : u≠v) (gap : Nat.dist u.2 v.2≤H) :
    (val u).gcd (val v)≤2^(H+10) := by
  have dir {s t : HosoyaNeighbor} {m j : ℕ} (hj : j≤H) (nonzero : s≠t ∨ 0<j) :
      (s.value m).gcd (t.value (m+j))≤2^(H+10) := by
    have d := dvd_shiftDet_of_dvd (Nat.gcd_dvd_left (s.value m) (t.value (m+j)))
      (Nat.gcd_dvd_right ..)
    exact (Nat.le_of_dvd (shiftDet_pos _ _ _ nonzero) d).trans
      ((shiftDet_le s t j).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨s,m⟩ := u
  obtain ⟨t,l⟩ := v
  change Nat.dist m l≤H at gap
  change (s.value m).gcd (t.value l)≤_
  rcases le_total m l with h|h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    apply dir (by simpa [Nat.dist] using gap)
    by_contra! hh; apply ne;obtain ⟨rfl,z⟩ := hh;simp [show j=0 by omega]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.gcd_comm]
    apply dir (by simpa [Nat.dist] using gap)
    by_contra! hh; apply ne;obtain ⟨rfl,z⟩ := hh;simp [show j=0 by omega]

theorem window_dominance {n H : ℕ} (room : 4*(H+1)*(H+10)<n) (T : Finset Site)
    (sub : T⊆sites n H) (u : Site) (hu : u∈T) :
    ∃ p : ℕ, p.Prime ∧ (∑ v∈T.erase u,(val v).factorization p)<(val u).factorization p := by
  classical
  have bounds {v : Site} (h : v∈T) : n≤v.2 ∧ v.2≤n+H := mem_Icc.mp (mem_product.mp (sub h)).2
  have pos (v : Site) : 0<val v := by
    have lo := v.1.supportBounds.lower v.2
    by_contra! z
    change v.1.value v.2≤0 at z
    simp [Nat.eq_zero_of_le_zero z] at lo
  apply dominant_prime _ _ _ (pos _) (fun _ _ => pos _)
  have b (v : Site) (hv : v∈T.erase u) : (val u).gcd (val v)≤2^(H+10) := by
    obtain ⟨ne,hit⟩ := mem_erase.mp hv
    apply site_gcd_le ne.symm
    have := bounds hu
    have := bounds hit
    simp only [Nat.dist];omega
  have card := (card_le_card ((erase_subset u T).trans sub)).trans_eq (sites_card n H)
  have le := prod_le_prod' b
  rw [prod_const,←pow_mul] at le
  have exp : (H+10)*(T.erase u).card*2<n := by
    have := Nat.mul_le_mul_left ((H+10)*2) card
    nlinarith only [this,room]
  have strict := (pow_lt_pow_right₀ (by decide : 1<(2:ℕ))) exp
  have lower := (u.1.supportBounds.lower u.2)
  have up := Nat.pow_le_pow_right (by decide : 0<2) (bounds hu).1
  have sq := (Nat.pow_le_pow_left le 2)
  rw [←pow_mul] at sq
  have lt := sq.trans_lt (strict.trans_le (up.trans lower))
  by_contra! ge
  exact lt.not_ge (Nat.pow_le_pow_left ge 2)

#print axioms sites_card
#print axioms site_gcd_le
#print axioms window_dominance
end Arxiv.«2211.10788».WindowValuations
