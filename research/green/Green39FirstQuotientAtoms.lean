import Green39IsolatedQuotientOrders
import Green39FixedCosetCoverage
import Green39PeriodicCoverSizes

/-! # The first two terminal costs on isolated cyclic quotient orders -/

open Finset Real Green39TerminalStationaryMinimum Green39QuotientCoverTransport Green39CyclicCoverFibres
open Green39TerminalSourceScope Green39IsolatedQuotientOrders Green39ListExpansionMinimum
open Green39IndependentSliceProbability Green39FullCoverPeriods Green39ExpansionQuotients Green39FixedCosetCoverage
open Green39QuotientHitLaw Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39FirstQuotientAtoms

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem one_center {C : Finset G} (ne : C.Nonempty) : minimum 0 0 C ≤ 1 ↔ C=univ := by
  constructor
  · intro cap
    obtain ⟨T,t,full⟩ := (ordinary (k:=0) ne (Nat.zero_le _)).mp cap
    have tn : T.Nonempty := by
      by_contra! h
      have hit : (0:G)∈C+T := full.symm ▸ mem_univ _
      simp [h] at hit
    have one : T.card=1 := le_antisymm t (card_pos.mpr tn)
    obtain ⟨z,rfl⟩ := card_eq_one.mp one
    apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (show x+z∈C+{z} from full.symm ▸ mem_univ _)
    have bz : b=z := mem_singleton.mp hb
    rw [bz] at e
    exact add_right_cancel e ▸ ha
  · rintro rfl
    apply (ordinary (k:=0) ne (Nat.zero_le _)).mpr
    refine ⟨{(0:G)},by simp,?_⟩
    change (univ : Finset G)+0=univ
    exact add_zero _

variable {q d : ℕ} [NeZero q] [NeZero (q*d)]

theorem hit_iff {A : Finset (ZMod (q*d))} :
    A.image (project (q:=q) (d:=d))=univ ↔ A+fibre (project (q:=q) (d:=d)) 0=univ := by
  let f := project (q:=q) (d:=d)
  constructor
  · intro full
    apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha,e⟩ := mem_image.mp (show f x∈A.image f from full.symm ▸ mem_univ _)
    exact mem_add.mpr ⟨a,ha,x-a,mem_fibre.mpr (by rw [map_sub,e,sub_self]),by abel⟩
  · intro full
    apply eq_univ_of_forall
    intro z
    obtain ⟨x,rfl⟩ := onto (q:=q) (d:=d) z
    obtain ⟨a,ha,t,ht,e⟩ := mem_add.mp (show x∈A+fibre f 0 from full.symm ▸ mem_univ _)
    refine mem_image.mpr ⟨a,ha,?_⟩
    change f a=f x
    rw [←e,map_add,mem_fibre.mp ht,add_zero]

theorem one_atom {A : Finset (ZMod (q*d))} (ne : A.Nonempty) {k : ℕ}
    (dp : 0 < d) (fits : k ≤ d) (gap : isolated (q*d) k d 2) :
    terminal k A=d ↔ A+fibre (project (q:=q) (d:=d)) 0=univ := by
  have g1 : isolated (q*d) k d 1 := fun h hd kh bound => gap h hd kh (by omega)
  have loc := local_cost ne dp fits g1
  rw [one_mul] at loc
  have hit := (one_center (ne.image (project (q:=q) (d:=d)))).trans hit_iff
  constructor
  · exact fun eq => hit.mp (loc.mp eq.le)
  · intro full
    have cap := hit.mpr full
    have val := below_gap ne dp fits g1 (by simpa using loc.mpr cap)
    have pos := positive _ (ne.image (project (q:=q) (d:=d)))
    rw [show minimum 0 0 (A.image (project (q:=q) (d:=d)))=1 by omega,Nat.mul_one] at val
    exact val

theorem either_atom {A : Finset (ZMod (q*d))} (ne : A.Nonempty) {k : ℕ}
    (dp : 0 < d) (fits : k ≤ d) (gap : isolated (q*d) k d 2) (low : terminal k A ≤ 2*d) :
    terminal k A=d ∨ terminal k A=2*d := by
  have eq := below_gap ne dp fits gap low
  have cap := (local_cost ne dp fits gap).mp low
  have pos := positive _ (ne.image (project (q:=q) (d:=d)))
  rcases (show minimum 0 0 (A.image (project (q:=q) (d:=d)))=1 ∨ minimum 0 0 (A.image project)=2 by omega) with e|e
  · exact Or.inl (by simpa only [e,Nat.mul_one] using eq)
  · exact Or.inr (by simpa only [e,Nat.mul_comm d 2] using eq)

#print axioms one_center
#print axioms hit_iff
#print axioms one_atom
#print axioms either_atom

end Green39FirstQuotientAtoms
