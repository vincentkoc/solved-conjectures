import HosoyaWindowDominance

/-! Relative positions label distinct determinant factors for a fixed anchor.
The two orientation copies allow the same shift on both sides of the anchor. -/
namespace Arxiv.«2211.10788».WindowRank
open Finset WindowValuations HosoyaNeighbor

private abbrev Key := Bool × ℕ × HosoyaNeighbor × HosoyaNeighbor

private def key (u v : Site) : Key :=
  if u.2 ≤ v.2 then (true,v.2-u.2,u.1,v.1) else (false,u.2-v.2,v.1,u.1)

private def box (H : ℕ) : Finset Key :=
  univ ×ˢ (range (H+1) ×ˢ (univ ×ˢ univ))

private def entry (t : Key) := max 1 (shiftDet t.2.2.1 t.2.2.2 t.2.1)

private theorem key_inj (u : Site) : Function.Injective (key u) := by
  rintro ⟨s,m⟩ ⟨t,j⟩ eq
  by_cases a : u.2 ≤ m <;> by_cases b : u.2 ≤ j <;> simp [key,a,b] at eq <;>
    obtain ⟨_,_⟩ := eq <;> congr 1 <;> first | assumption | omega

private theorem key_mem {u v : Site} {n H : ℕ} (hu : u∈sites n H) (hv : v∈sites n H) :
    key u v∈box H := by
  have a := mem_Icc.mp (mem_product.mp hu).2
  have b := mem_Icc.mp (mem_product.mp hv).2
  by_cases le : u.2 ≤ v.2 <;> simp [key,box,le] <;> omega

private theorem gcd_dvd_entry (u v : Site) (ne : v≠u) :
    (val u).gcd (val v)∣entry (key u v) := by
  obtain ⟨s,m⟩ := u
  obtain ⟨t,j⟩ := v
  by_cases le : m ≤ j
  · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
    have diff : s≠t ∨ 0<h := by
      by_contra! same;apply ne;obtain ⟨rfl,z⟩ := same;simp [show h=0 by omega]
    have hit := dvd_shiftDet_of_dvd (Nat.gcd_dvd_left (s.value m) (t.value (m+h)))
      (Nat.gcd_dvd_right ..)
    simpa [key,entry,WindowValuations.val,max_eq_right (show 1 ≤ shiftDet s t h from shiftDet_pos s t h diff)] using hit
  · obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ m)
    have hp : 0<h := by omega
    have hit := dvd_shiftDet_of_dvd (Nat.gcd_dvd_right (s.value (j+h)) (t.value j))
      (Nat.gcd_dvd_left ..)
    simpa [key,entry,WindowValuations.val,show ¬j+h ≤ j by omega,max_eq_right (show 1 ≤ shiftDet t s h from shiftDet_pos t s h (Or.inr hp))] using hit

theorem anchor_gcd_product {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H) (u : Site) (hu : u∈T) :
    (∏ v∈T.erase u,(val u).gcd (val v))∣shiftDetProduct H^2 := by
  have a : (∏ v∈T.erase u,(val u).gcd (val v))∣∏ v∈T.erase u,entry (key u v) :=
    prod_dvd_prod_of_dvd _ _ (fun v h => gcd_dvd_entry u v (mem_erase.mp h).1)
  have small : (T.erase u).image (key u) ⊆ box H := by
    rintro _ h;obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact key_mem (sub hu) (sub (mem_erase.mp hv).2)
  have dvd := prod_dvd_prod_of_subset _ _ entry small
  rw [prod_image (fun _ _ _ _ eq => key_inj u eq)] at dvd
  apply a.trans (dvd.trans ?_)
  have eq : (∏ t∈box H,entry t)=shiftDetProduct H^2 := by
    simp [box,entry,prod_product,Fintype.prod_prod_type,shiftDetProduct]
  rw [eq]

#print axioms anchor_gcd_product
end Arxiv.«2211.10788».WindowRank
