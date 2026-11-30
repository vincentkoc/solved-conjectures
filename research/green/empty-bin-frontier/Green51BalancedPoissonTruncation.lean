import Green51MultiplicityWordRates

/-! # Balancing missing and singleton boxes after prescribing high multiplicities -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes
namespace Green51EmptyBinFrontier
open scoped Classical
variable {k : ℕ} (u : Fin k → ℕ)

def used := ∑ i:Fin k,(i.val+2)*u i
def holes_units := ∑ i:Fin k,(i.val+1)*u i

def balanced_counts (W : ℕ) : Fin (k+2) → ℕ :=
  Fin.cases (holes_units u) (Fin.cases (W-used u) u)

@[simp] theorem hole_site (W : ℕ) : balanced_counts u W 0=holes_units u := rfl

@[simp] theorem singleton_site (W : ℕ) : balanced_counts u W (0 : Fin (k+1)).succ=W-used u := rfl

@[simp] theorem high_site (W : ℕ) (i : Fin k) : balanced_counts u W i.succ.succ=u i := rfl

theorem balanced_total {W : ℕ} (room : used u≤W) :
    total_mass (balanced_counts u W)=W := by
  have h : holes_units u+(∑ i:Fin k,u i)=used u := by
    unfold used holes_units;rw [←sum_add_distrib];apply sum_congr rfl;intro i hi;ring
  unfold total_mass
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [hole_site,singleton_site,high_site]
  omega

theorem balanced_mean {W : ℕ} (room : used u≤W) :
    (∑ j:Fin (k+2),balanced_counts u W j*j.val)=W := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,hole_site,singleton_site,high_site,mul_zero,mul_one,zero_add,Nat.zero_add]
  have h : (∑ i:Fin k,u i*(i.val+1+1))=used u := by
    unfold used;apply sum_congr rfl;intro i hi;ring
  omega

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.used
#print axioms Green51EmptyBinFrontier.holes_units
#print axioms Green51EmptyBinFrontier.balanced_counts
#print axioms Green51EmptyBinFrontier.hole_site
#print axioms Green51EmptyBinFrontier.singleton_site
#print axioms Green51EmptyBinFrontier.high_site
#print axioms Green51EmptyBinFrontier.balanced_total
#print axioms Green51EmptyBinFrontier.balanced_mean
