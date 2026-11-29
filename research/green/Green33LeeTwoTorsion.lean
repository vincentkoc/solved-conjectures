import Green33TorsionDeficitCount
import Green33LeeLatticeCover

/-! Every nonzero element killed by two costs at least one unit of
covering surplus in a radius-two Lee quotient, in every dimension. -/
namespace Green33TorsionDeficit
open Finset Green33ReflectionRigidity Green33AbelianDefect
open scoped Pointwise Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem lee_fixed (n:ℕ) (g:Fin n→G) :
    (leeOne g).card+(fixed (leeOne g) 0).card≤2*n+2 := by
  let S:=univ.image g
  let T:=univ.image (fun i=> -g i)
  have sc:S.card≤n:=by simpa [S] using (card_image_le (s:=(univ:Finset (Fin n))) (f:=g))
  have tc:T.card≤n:=by simpa [T] using (card_image_le (s:=(univ:Finset (Fin n))) (f:=fun i=> -g i))
  have sub:fixed (leeOne g) 0⊆insert 0 (S∩T):=by
    intro a ha
    obtain ⟨hit,inv⟩:=mem_filter.mp ha
    have neg:-a=a:=neg_eq_of_add_eq_zero_right inv
    change a∈insert 0 (S∪T) at hit
    rcases mem_insert.mp hit with rfl|body
    · exact mem_insert_self ..
    apply mem_insert_of_mem
    rcases mem_union.mp body with s|t
    · obtain ⟨i,_,e⟩:=mem_image.mp s
      exact mem_inter.mpr ⟨s,mem_image.mpr ⟨i,mem_univ _,by rwa [e]⟩⟩
    obtain ⟨i,_,e⟩:=mem_image.mp t
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,by rw [←neg,←e,neg_neg]⟩,t⟩
  have a:=(card_le_card sub).trans (card_insert_le ..)
  have b:(leeOne g).card≤(S∪T).card+1:=card_insert_le ..
  have eq:=card_union_add_card_inter S T
  omega

omit [Fintype G] in
private theorem lee_reflected (n:ℕ) (g:Fin n→G) : reflectedPart (leeOne g) 0=leeOne g:=by
  ext a
  constructor
  · exact fun h=>(mem_filter.mp h).1
  intro ha;refine mem_filter.mpr ⟨ha,?_⟩
  simp only [zero_sub]
  simp only [leeOne,mem_insert,mem_union,mem_image,mem_univ,true_and] at ha ⊢
  rcases ha with rfl|⟨i,e⟩|⟨i,e⟩
  · simp
  · exact Or.inr (Or.inr ⟨i,by rw [e]⟩)
  exact Or.inr (Or.inl ⟨i,by rw [←e,neg_neg]⟩)

/-- The lattice quotient may have arbitrary invariant factors. -/
theorem lee_torsion (n:ℕ) (g:Fin n→G) (full:leeOne g+leeOne g=univ) :
    Fintype.card G+(twoTorsion G).card≤2*n^2+2*n+2 := by
  let k:=(leeOne g).card;let m:=(fixed (leeOne g) 0).card
  have fit:k+m≤2*n+2:=lee_fixed n g
  have pos:0 < m := card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_insert_self ..,zero_add _⟩⟩
  have mass:=reflected_torsion (leeOne g) 0 (lee_reflected n g) full
  change 2*Fintype.card G+2*(twoTorsion G).card+2*m≤k^2+m^2+4 at mass
  obtain ⟨a,eq⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eq] at fit mass
  have sq:=Nat.pow_le_pow_left (show k+a≤2*n+1 by omega) 2
  nlinarith only [sq,mass,Nat.zero_le (k*a)]

#print axioms lee_fixed
#print axioms lee_torsion
end Green33TorsionDeficit
