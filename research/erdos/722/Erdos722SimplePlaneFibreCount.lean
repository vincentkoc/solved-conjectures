import Erdos722SimplePairIncidences

/-! # Two ordered simple presentations for a mixed plane and six for an all-simple plane -/
namespace Erdos722.PlaneSpectrum
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

theorem duals_canonical (g : Gauge d) {m n r s : Datum d} (mn : (m,n)∈masks d) (rs : (r,s)∈masks d)
    (eq : jointCut g (twoForms (r,s))=jointCut g (twoForms (m,n))) : duals r s=duals m n := by
  have nonzero {a b t : Datum d} (ab : (a,b)∈masks d) (ht : t∈duals a b) : t≠0 := by
    have good := (masks_spec _).mp ab
    simp only [duals,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact good.1
    · exact good.2.1
    · exact (duals_distinct good).1
  have e (x : Datum d) : pairForm r s x=0 ↔ pairForm m n x=0 := equal_kernel g eq x
  ext t
  by_cases nz : t=0
  · exact iff_of_false (fun h => nonzero rs h nz) (fun h => nonzero mn h nz)
  · rw [←mask_annihilator _ _ _ ((forms_onto _).mpr rs) nz,←mask_annihilator _ _ _ ((forms_onto _).mpr mn) nz]
    simp only [e]

def pointFrame (g : Gauge d) (p : Datum d×Datum d) := jointCut g (twoForms p)

theorem weighted_fibre (g : Gauge d) {K : Subgroup (Perm (Fin (4*2^d)))} (hk : K∈simpleFamily g) :
    3*((simplePairs d).filter (fun p => pointFrame g p=K)).card=
    6+2*((triplePairs d).filter (fun p => pointFrame g p=K)).card := by
  obtain ⟨⟨m,n⟩,mem,rfl⟩ := mem_image.mp hk
  let K := pointFrame g (m,n)
  let fibre (A : Finset (Datum d×Datum d)) := A.filter fun p => pointFrame g p=K
  change 3*(fibre (simplePairs d)).card=6+2*(fibre (triplePairs d)).card
  obtain ⟨mn,sm,sn⟩ := mem_filter.mp mem
  change Simple m at sm
  change Simple n at sn
  have mn' := (masks_spec _).mp mn
  by_cases all : Simple (m+n)
  · have take {r s : Datum d} (rs : (r,s)∈masks d) (eq : pointFrame g (r,s)=K) :
        Simple r ∧ Simple s ∧ Simple (r+s) := by
      have E := duals_canonical g mn rs eq
      have every {t : Datum d} (h : t∈duals r s) : Simple t := by
        rw [E] at h
        simp only [duals,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl|rfl <;> assumption
      exact ⟨every (by simp [duals]),every (by simp [duals]),every (by simp [duals])⟩
    have ef : fibre (simplePairs d)=fibre (masks d) := by
      ext ⟨r,s⟩
      simp only [fibre,simplePairs,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨a,b⟩ => ⟨⟨a,(take a b).1,(take a b).2.1⟩,b⟩⟩
    have et : fibre (triplePairs d)=fibre (masks d) := by
      ext ⟨r,s⟩
      simp only [fibre,triplePairs,simplePairs,mem_filter]
      exact ⟨fun h => ⟨h.1.1.1,h.2⟩,fun ⟨a,b⟩ => ⟨⟨⟨a,(take a b).1,(take a b).2.1⟩,(take a b).2.2⟩,b⟩⟩
    have size : (fibre (masks d)).card=6 := all_six g (mem_image_of_mem _ mn)
    rw [ef,et,size]
  · have eq : fibre (simplePairs d)={(m,n),(n,m)} := by
      ext ⟨r,s⟩
      simp only [fibre,simplePairs,mem_filter,mem_insert,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rs,sr,ss⟩,same⟩
        obtain ⟨a,b⟩ := (pair_presents g mn rs).mp same
        have ne : r≠s := ((masks_spec _).mp rs).2.2
        simp only [duals,mem_insert,mem_singleton] at a b
        change Simple r at sr
        change Simple s at ss
        grind
      · rintro (⟨hr,hs⟩|⟨hr,hs⟩) <;> subst r <;> subst s
        · exact ⟨⟨mn,sm,sn⟩,rfl⟩
        · have nm := (masks_spec (n,m)).mpr ⟨mn'.2.1,mn'.1,mn'.2.2.symm⟩
          exact ⟨⟨nm,sn,sm⟩,(pair_presents g mn nm).mpr ⟨by simp [duals],by simp [duals]⟩⟩
    have empty : fibre (triplePairs d)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨r,s⟩ h
      obtain ⟨h1,e⟩ := mem_filter.mp h
      obtain ⟨h2,p⟩ := mem_filter.mp h1
      have sub : (r,s)∈fibre (simplePairs d) := mem_filter.mpr ⟨h2,e⟩
      rw [eq] at sub
      simp only [mem_insert,mem_singleton,Prod.mk.injEq] at sub
      rcases sub with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact all p
      · exact all (by simpa only [add_comm] using p)
    have diff : (m,n)≠(n,m) := fun h => mn'.2.2 (congrArg Prod.fst h)
    rw [eq,empty,card_pair diff,card_empty]

theorem simple_family_count (g : Gauge d) :
    let N := 2^(d+1)
    2*(simpleFamily g).card=7*(N-1)*(N-2)+2*(N-1) := by
  let D := simplePairs d
  let E := triplePairs d
  let F := simpleFamily g
  have mapD : (D : Set _).MapsTo (pointFrame g) F := fun _ h => mem_image_of_mem _ h
  have mapE : (E : Set _).MapsTo (pointFrame g) F := fun _ h => mapD (mem_filter.mp h).1
  have sum := sum_congr (s₁:=F) rfl fun K hk => weighted_fibre g hk
  rw [←mul_sum,sum_add_distrib,←mul_sum,←card_eq_sum_card_fiberwise mapD,←card_eq_sum_card_fiberwise mapE] at sum
  simp only [sum_const,nsmul_eq_mul] at sum
  rw [simple_pair_count,triple_pair_count] at sum
  dsimp only
  let N := 2^(d+1)
  have two : 2≤N := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤d+1)
  change 3*(3*(N-1)*(3*(N-1)-1))=F.card*6+2*(3*(N-1)*N) at sum
  change 2*F.card=7*(N-1)*(N-2)+2*(N-1)
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le two
  rw [e] at sum ⊢
  rw [show 2+k-1=k+1 by omega,show 3*(k+1)-1=3*k+2 by omega] at sum
  rw [show 2+k-1=k+1 by omega,show 2+k-2=k by omega]
  nlinarith

#print axioms weighted_fibre
#print axioms simple_family_count
end
end Erdos722.PlaneSpectrum