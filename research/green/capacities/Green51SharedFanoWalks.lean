import Green51SharedFanoGirth
import Green51TwoLayerWordBound

/-! # Walking between two copies of the eight Fano vertices -/

namespace Green51SharedRow
open Finset Green53ParityThreshold Green51RetractionBoundary Green51OddSubdivision
open scoped Classical

def start (m a:ℕ) (x:V) : Space m a := ((x,0),0)
def finish (m a:ℕ) (x:V) : Space m a := ((x,0),shared a)

theorem base_walk (m a:ℕ) {x y:V} (ne:x≠y) :
    ∃ S:Finset (Labels m a),S.card=m+1 ∧ start m a x+∑ e∈S,value m a e=finish m a y := by
  have xy : x+y≠0 := fun q => ne (add_right_cancel (q.trans (ZModModule.add_self y).symm))
  let j:J := ⟨x+y,mem_erase.mpr ⟨xy,mem_univ _⟩⟩
  let S : Finset (Labels m a) := (({j}:Finset J) ×ˢ (univ:Finset (Option (Fin m)))).disjSum ∅
  refine ⟨S,by simp [S,card_product,Fintype.card_option],?_⟩
  have eq : (∑ e∈S,value m a e)=(((x+y,0),shared a):Space m a) := by
    simp only [S,sum_disjSum,sum_empty,add_zero,segment,sum_singleton,card_singleton,one_smul,j]
  rw [eq]
  apply Prod.ext
  · change (x,0)+(x+y,0)=(y,0)
    simp [←add_assoc,ZModModule.add_self]
  · exact zero_add _

theorem shared_walk (m a:ℕ) (x:V) :
    ∃ S:Finset (Labels m a),S.card=a ∧ start m a x+∑ e∈S,value m a e=finish m a x := by
  let S : Finset (Labels m a) := (∅:Finset (Slot J m)).disjSum (univ:Finset (Fin a))
  refine ⟨S,by simp [S],?_⟩
  simp [S,start,finish,short_part,shared] <;> rfl

theorem opposite_error {I:Type*} [Fintype I] (c: F) (u v:I → F) :
    (univ.filter (fun i => u i=1+c+v i)).card=hammingDist v (fun i => c+u i) := by
  have bits : ∀ c x y:F,(x=1+c+y) ↔ y≠c+x := by decide
  simp only [hammingDist,bits]

theorem diagonal_error {I:Type*} [Fintype I] (c:F) (u v:I → F) :
    (univ.filter (fun i => u i≠c+v i)).card=hammingDist v (fun i => c+u i) := by
  have bits : ∀ c x y:F,(x≠c+y) ↔ y≠c+x := by decide
  simp only [hammingDist,bits]

theorem cut_bound {I:Type*} [Fintype I] (m a b:ℕ) (par:Odd (m+1+a)) (word:Space m a → I → F)
    (miss:∀ x e,hammingDist (word (x+value m a e)) (fun i => 1+word x i)≤b) :
    3*Fintype.card I≤(7*(m+1)+3*a)*b := by
  classical
  let left (x:V) := word (start m a x)
  let right (x:V) (i:I) := 1+((m+1:ℕ):F)+word (finish m a x) i
  have aux : 3*Fintype.card I≤7*((m+1)*b)+3*(a*b) := by
    apply Green51TwoLayerWords.mixed_plotkin (X:=V) (by decide) left right
    · intro x y ne
      obtain ⟨S,len,ends⟩ := base_walk m a ne
      have h := Green51OddWordPaths.walk_budget b word (value m a) miss S (start m a x)
      rw [len,ends] at h
      exact (opposite_error _ _ _).le.trans h
    · intro x
      obtain ⟨S,len,ends⟩ := shared_walk m a x
      have h := Green51OddWordPaths.walk_budget b word (value m a) miss S (start m a x)
      rw [len,ends] at h
      have sumOne := par.natCast_zmod_two
      rw [Nat.cast_add] at sumOne
      have flip : ∀ c d:F,c+d=1 → 1+c=d := by decide
      have e := flip _ _ sumOne
      change (univ.filter (fun i => word (start m a x) i≠1+((m+1:ℕ):F)+word (finish m a x) i)).card≤_
      rw [e,diagonal_error]
      exact h
  simpa only [add_mul,Nat.mul_assoc] using aux
end Green51SharedRow

#print axioms Green51SharedRow.start
#print axioms Green51SharedRow.finish
#print axioms Green51SharedRow.base_walk
#print axioms Green51SharedRow.shared_walk
#print axioms Green51SharedRow.opposite_error
#print axioms Green51SharedRow.diagonal_error
#print axioms Green51SharedRow.cut_bound
