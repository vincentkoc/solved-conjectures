import Green33DenseSidonBlocks
import Green33DenseTranslateCells

/-! The quadratic reciprocal-density exponent is necessary in the finite cyclic estimate. -/
namespace Green33DenseProgressions.Sharp
open Finset Green33TranslateOverlap Green33IntervalBlocks
open scoped Pointwise
variable {B N : ℕ} [NeZero N]

private theorem covered_site (room : 2*(center B B+2*B+1)≤N)
    {i j u : ℕ} (hi : i∈Icc 1 B) (hj : j∈Icc 1 B) (hu : u<2*B) :
    ((center B i+center B j+u : ℕ):ZMod N)∈explained (labels B N) 1 1 B := by
  let x : ZMod N := center B i
  let y : ZMod N := center B j
  let z := x+y
  let X : Finset (ZMod N) := {x}
  let J := cell z 1 (2*B)
  have xs : x∈labels B N := by simpa [x] using (label_mem (N:=N) hi (Or.inl rfl : 0=0 ∨ 0=i))
  have ys : y∈labels B N := by simpa [y] using (label_mem (N:=N) hj (Or.inl rfl : 0=0 ∨ 0=j))
  have plus : y+(j:ZMod N)∈labels B N := by
    simpa [y] using (label_mem (N:=N) hj (Or.inr rfl : j=0 ∨ j=j))
  have enter (v : ℕ) (hv : v<2*B) : z+(v:ZMod N)∈J :=
    mem_cell.mpr ⟨v,hv,by simp⟩
  obtain ⟨jpos,jb⟩ := mem_Icc.mp hj
  have h0 : z∈J∩(X+labels B N) := mem_inter.mpr
    ⟨by simpa using enter 0 (by omega),add_mem_add (mem_singleton_self x) ys⟩
  have h1 : z+(j:ZMod N)∈J∩(X+labels B N) := mem_inter.mpr
    ⟨enter j (by omega),by simpa [z,add_assoc] using add_mem_add (s:=X) (mem_singleton_self x) plus⟩
  have ne : z≠z+(j:ZMod N) := by
    intro eq
    have zero : (j:ZMod N)=0 := by grind
    have h := congrArg ZMod.val zero
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at h
    omega
  have two := one_lt_card.mpr ⟨_,h0,_,h1,ne⟩
  have good : Qualifies (labels B N) 1 z (2*B) 1 B := by
    refine ⟨X,singleton_subset_iff.mpr xs,by simp [X],?_,?_⟩
    · simpa [X] using two
    · exact (Nat.mul_comm 2 B).le.trans (Nat.mul_le_mul_left B two)
  have site := mem_explained good (enter u hu)
  simpa [x,y,z] using site

/-- For every `n>0` there is a cyclic Sidon set of at most `4n` labels.
With one anchor and density at least `1/(2n)` the qualifying intervals
contain at least `4n³` distinct sites. -/
theorem sharp_family (n : ℕ) (hn : 0<n) :
    ∃ N : ℕ+,∃ S : Finset (ZMod N),S.card≤4*n ∧ maxDifference S≤1 ∧
      4*n^3≤(explained S 1 1 (2*n)).card := by
  let B := 2*n
  let N : ℕ+ := ⟨2*(center B B+2*B+1),by positivity⟩
  let S := labels B N
  have room : 2*(center B B+2*B+1)≤N.val := le_rfl
  refine ⟨N,S,(labels_card B N).trans_eq (by dsimp [B];ring),sidon_labels room,?_⟩
  let T := Fin n×Fin n×Fin (4*n)
  let i (p : T) := p.1.val+1
  let j (p : T) := n+1+p.2.1.val
  let u (p : T) := p.2.2.val
  let code (p : T) := center B (i p)+center B (j p)+u p
  have indices (p : T) : i p∈Icc 1 B ∧ j p∈Icc 1 B ∧ i p≤n ∧ n<j p ∧ u p<2*B := by
    have a := p.1.isLt
    have b := p.2.1.isLt
    have c := p.2.2.isLt
    dsimp [i,j,u,B]
    simp only [mem_Icc]
    omega
  have fits (p : T) : code p<N.val := by
    obtain ⟨hi,hj,_,_,hu⟩ := indices p
    have := center_mono B (mem_Icc.mp hi).2
    have := center_mono B (mem_Icc.mp hj).2
    dsimp only [code]
    omega
  have count : (univ : Finset T).card≤(explained S 1 1 B).card := by
    apply card_le_card_of_injOn (fun p => ((code p : ℕ):ZMod N))
    · intro p _
      obtain ⟨hi,hj,_,_,hu⟩ := indices p
      exact covered_site room hi hj hu
    · intro p _ q _ eq
      have v := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt (fits p),ZMod.val_natCast_of_lt (fits q)] at v
      obtain ⟨hi,hj,ip,jp,up⟩ := indices p
      obtain ⟨hi',hj',iq,jq,uq⟩ := indices q
      have ur : u p<radix B := by unfold radix;omega
      have ur' : u q<radix B := by unfold radix;omega
      obtain ⟨eu,order⟩ := decode (mem_Icc.mp hi).2 (mem_Icc.mp hj).2
        (mem_Icc.mp hi').2 (mem_Icc.mp hj').2 ur ur' v
      obtain ⟨ei,ej⟩|⟨ei,ej⟩ := order
      · apply Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext eu))
        · dsimp [i] at ei
          omega
        · dsimp [j] at ej
          omega
      · omega
  simp only [T,card_univ,Fintype.card_prod,Fintype.card_fin] at count
  exact (show 4*n^3=n*(n*(4*n)) by ring).le.trans count

#print axioms sharp_family
end Green33DenseProgressions.Sharp
