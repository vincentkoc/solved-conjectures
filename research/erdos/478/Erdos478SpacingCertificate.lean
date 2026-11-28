import Erdos478WindowRepetitions

/-! # An integer certificate for two nearby factorial collisions of bounded lengths -/
namespace Erdos478.PrimeSpacing
open Finset LocalSpacing
noncomputable section

/-- A collision starting at a positive index with its upper endpoint below the prime. -/
def Collision (p i k : ℕ) : Prop :=
  1≤ i ∧ 0<k ∧ i+k<p ∧ i.factorial%p=(i+k).factorial%p

/-- Orient two distinct collisions by increasing starting index. -/
def Cluster (p K S : ℕ) : Prop :=
  ∃ i j k l : ℕ, Collision p i k ∧ Collision p j l ∧ k≤K ∧ l≤K ∧ i≤j ∧ j-i≤S ∧ (i,k)≠(j,l)

def factor (k l t : ℕ) : ℕ :=
  if (k,k)=(t+l,l) then 1 else (gapResultant k k (t+l) l).natAbs

theorem factor_pos {k l : ℕ} (hk : 0<k) (hl : 0<l) (t : ℕ) : 0<factor k l t := by
  unfold factor
  split
  · decide
  · rename_i ne
    exact Int.natAbs_pos.mpr (gapResultant_ne hk hl ne)

theorem factor_le_product_bound {k l t H : ℕ} (hk : 0<k) (hl : 0<l)
    (first : k≤H) (second : t+l≤H) : factor k l t≤(H+2)^(k*l) := by
  unfold factor
  split
  · exact Nat.one_le_pow _ _ (by omega)
  · exact gapResultant_bound hk hl le_rfl (by omega) first second

theorem factor_bound {k l t K S : ℕ} (hk : 0<k) (hl : 0<l) (ak : k≤K) (al : l≤K) (at' : t≤S) :
    factor k l t≤(S+K+2)^(K*K) := by
  exact (factor_le_product_bound hk hl (by omega : k≤S+K) (by omega : t+l≤S+K)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul ak al))

theorem oriented_divides {p i j k l : ℕ} (hp : p.Prime)
    (c : Collision p i k) (e : Collision p j l) (h : i≤j) (ne : (i,k)≠(j,l)) :
    p∣factor k l (j-i) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,hk,top,eq⟩ := c
  obtain ⟨_,hl,top',eq'⟩ := e
  have diff : (k,k)≠(j-i+l,l) := by
    intro same
    obtain ⟨x,y⟩ := Prod.mk.inj same
    exact ne (Prod.ext (by omega) y)
  rw [factor,if_neg diff]
  have first := collision_root (a:=i) hp (le_refl i) (by omega : i< i+k) top eq
  have second := collision_root (a:=i) hp h (by omega : j< j+l) top' eq'
  simp only [Nat.add_sub_cancel_left] at first second
  rw [show j+l-i=j-i+l by omega] at second
  exact prime_dvd_resultant hk hl first second

abbrev Config (K S : ℕ) := Fin K × Fin K × Fin (S+1)

def certificate (K S : ℕ) : ℕ :=
  ∏ x : Config K S, factor (x.1.val+1) (x.2.1.val+1) x.2.2.val

theorem certificate_pos (K S : ℕ) : 0<certificate K S :=
  Finset.prod_pos fun _ _ => factor_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) _

/-- Every close pair is witnessed by one of the normalized configurations.
The starting index itself is absent from the certificate. -/
theorem cluster_dvd {p K S : ℕ} (hp : p.Prime) (c : Cluster p K S) : p∣certificate K S := by
  obtain ⟨i,j,k,l,hk,hl,kl,ll,ij,near,ne⟩ := c
  have pk := hk.2.1
  have pl := hl.2.1
  let x : Config K S := (⟨k-1,by omega⟩,⟨l-1,by omega⟩,⟨j-i,by omega⟩)
  let F (a : Config K S) := factor (a.1.val+1) (a.2.1.val+1) a.2.2.val
  have eq : F x=factor k l (j-i) := by simp only [F,x,Nat.sub_add_cancel pk,Nat.sub_add_cancel pl]
  have d := oriented_divides hp hk hl ij ne
  rw [← eq] at d
  exact d.trans (Finset.dvd_prod_of_mem F (mem_univ x))

theorem certificate_bound (K S : ℕ) : certificate K S ≤ (S+K+2)^((S+1)*K^4) := by
  let F (x : Config K S) := factor (x.1.val+1) (x.2.1.val+1) x.2.2.val
  have b (x : Config K S) (_ : x∈univ) : F x≤(S+K+2)^(K*K) :=
    factor_bound (by omega) (by omega) x.1.isLt x.2.1.isLt (by have h := x.2.2.isLt;omega)
  change (∏ x : Config K S,F x)≤_
  calc
    _ ≤ ∏ _x : Config K S,(S+K+2)^(K*K) := Finset.prod_le_prod' b
    _ = _ := by
      rw [Finset.prod_const,card_univ,← pow_mul]
      simp only [Config,Fintype.card_prod,Fintype.card_fin]
      congr 1
      ring

#print axioms Collision
#print axioms Cluster
#print axioms factor
#print axioms factor_pos
#print axioms factor_le_product_bound
#print axioms factor_bound
#print axioms oriented_divides
#print axioms Config
#print axioms certificate
#print axioms certificate_pos
#print axioms cluster_dvd
#print axioms certificate_bound
end
end Erdos478.PrimeSpacing
