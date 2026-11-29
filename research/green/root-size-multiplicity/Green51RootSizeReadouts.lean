import Green51PointedRootSplits

/-! # Counting distinct root cardinalities from witnessed factor pairs -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def rootSizes (B : Finset V) : Finset ℕ :=
  ((univ : Finset (Finset (ZMod 2×V))).filter (fun A => A+A=modified B)).image card

theorem mem_rootSizes {B : Finset V} {k : ℕ} :
    k∈rootSizes B ↔ ∃ A : Finset (ZMod 2×V), A+A=modified B ∧ A.card=k := by
  simp [rootSizes,and_assoc]

theorem factors_eq_or_swap {a b c d : ℕ} (add : a+b=c+d) (mul : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ha : (a:ℤ)+b=c+d := by exact_mod_cast add
  have hm : (a:ℤ)*b=c*d := by exact_mod_cast mul
  have p : ((a:ℤ)-c)*(a-d)=0 := by nlinarith [congrArg (fun x : ℤ => a*x) ha]
  rcases mul_eq_zero.mp p with l|r
  · left; omega
  · right; omega

theorem size_count {ι : Type*} [Fintype ι] {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    (c d : ι→ℕ) (split : ∀ i, Split B u (c i) (d i))
    (uniq : ∀ i j, c i=c j ∧ d i=d j ∨ c i=d j ∧ d i=c j → i=j) :
    Fintype.card ι≤(rootSizes B).card := by
  classical
  rw [←Finset.card_univ]
  apply card_le_card_of_injOn (fun i => c i+d i)
  · intro i _
    obtain ⟨A,sq,card,_,_⟩ := split_root nz hole (split i)
    exact mem_rootSizes.mpr ⟨A,sq,card⟩
  · intro i _ j _ eq
    have prod (a : ι) : c a*d a=B.card := by
      obtain ⟨A,sq,_,p,q⟩ := split_root nz hole (split a)
      simpa only [p,q] using root_card_product nz hole sq
    exact uniq i j (factors_eq_or_swap eq ((prod i).trans (prod j).symm))

theorem power_budget {B : Finset V} {u : V} (nz : u≠0) (hole : B+B=univ.erase u)
    {a : ℕ} (size : B.card=2^a) : (rootSizes B).card≤a/2+1 := by
  have inc : rootSizes B ⊆ (range (a/2+1)).image (fun e => 2^e+2^(a-e)) := by
    intro m hm
    obtain ⟨A,sq,rfl⟩ := mem_rootSizes.mp hm
    let c := (rows A 0).card
    let d := (rows A 1).card
    have prod : c*d=2^a := (root_card_product nz hole sq).trans size
    have sum : A.card=c+d := root_card_sum A
    have dc : c∣2^a := prod ▸ dvd_mul_right ..
    have dd : d∣2^a := prod ▸ dvd_mul_left ..
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dc
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dd
    rw [hi,hj,←pow_add] at prod
    have ex := Nat.pow_right_injective (by decide : 2≤2) prod
    rw [sum,hi,hj]
    rcases le_total i j with l|l
    · exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by rw [show a-i=j by omega]⟩
    · exact mem_image.mpr ⟨j,mem_range.mpr (by omega),by rw [show a-j=i by omega,add_comm]⟩
  exact (card_le_card inc).trans (card_image_le.trans_eq (card_range _))

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.rootSizes
#print axioms Green51NestedRootSizes.mem_rootSizes
#print axioms Green51NestedRootSizes.factors_eq_or_swap
#print axioms Green51NestedRootSizes.size_count
#print axioms Green51NestedRootSizes.power_budget
