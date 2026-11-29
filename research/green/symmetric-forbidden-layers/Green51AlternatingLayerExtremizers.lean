import Green51RadialSlices

/-! # Alternating Hamming layers attain the odd-dimensional upper bound -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped Classical BigOperators

def alternatingTail (s f : ℕ) := alternating s ∪ alternating f

def reflectedTail (n : ℕ) (T : Finset ℕ) := T ∪ T.image (n - ·)

theorem alternating_subset {s f : ℕ} (cap : f ≤ s) : alternatingTail s f ⊆ range s := by
  intro i hi
  rcases mem_union.mp hi with a|a
  · exact (mem_filter.mp a).1
  · exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp a).1) cap)

theorem reflected_inside {n s : ℕ} {T : Finset ℕ} (fit : s ≤ n+1) (sub : T ⊆ range s) :
    reflectedTail n T ⊆ range (n+1) := by
  intro i hi
  rcases mem_union.mp hi with lo|up
  · exact mem_range.mpr ((mem_range.mp (sub lo)).trans_le fit)
  · obtain ⟨u,_,rfl⟩ := mem_image.mp up
    exact mem_range.mpr (by omega)

theorem tail_mass {n s f : ℕ} (parity : f=0 ∨ f%2 ≠ s%2) :
    totalWeight ((n+1).choose ·) (alternatingTail s f) = ballSum n s + ballSum n f := by
  have dis : Disjoint (alternating s) (alternating f) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨is,ip⟩ := mem_filter.mp hi
    obtain ⟨hf,fq⟩ := mem_filter.mp hj
    have il := mem_range.mp hf
    omega
  change (∑ i ∈ alternating s ∪ alternating f, (n+1).choose i) = _
  rw [sum_union dis]
  exact congrArg₂ (· + ·) (alternating_sum _ _) (alternating_sum _ _)

theorem mirror_mass {n s : ℕ} {T : Finset ℕ} (fit : 2*s ≤ n) (sub : T ⊆ range s) :
    totalWeight (n.choose ·) (reflectedTail n T) = 2 * totalWeight (n.choose ·) T := by
  have dis : Disjoint T (T.image (n - ·)) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨v,hv,eq⟩ := mem_image.mp hj
    have vi := mem_range.mp (sub hv)
    have ii := mem_range.mp (sub hi)
    change n-v=i at eq
    omega
  have inj : Set.InjOn (n - ·) T := by
    intro i hi j hj eq
    have ii := mem_range.mp (sub hi)
    have jj := mem_range.mp (sub hj)
    change n-i=n-j at eq
    omega
  unfold totalWeight reflectedTail
  rw [sum_union dis,sum_image (fun _ h _ h' eq => inj h h' eq),two_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact Nat.choose_symm (by have := mem_range.mp (sub hi); omega)

theorem tail_avoids {m s f : ℕ} (sm : s ≤ m) (cap : f ≤ s) (bound : f ≤ 2*m+1-3*s) :
    Avoids (2*m+1) (2*s) (reflectedTail (2*m+1) (alternatingTail s f)) := by
  let n := 2*m+1
  let T := alternatingTail s f
  have ltS {i} (hi : i ∈ T) : i < s := mem_range.mp (alternating_subset cap hi)
  have cross {i j} (ii : i ∈ T) (jj : j ∈ T) : ¬ Feasible n (2*s) i (n-j) := by
    intro ok
    have h := shellBounds ok
    have lo := ltS ii
    have hi := ltS jj
    obtain ⟨a,b,c,eqI,eqJ,eqD,room⟩ := ok
    dsimp [n] at *
    rcases mem_union.mp ii with p|p
    · rcases mem_union.mp jj with r|r
      · have ip := (mem_filter.mp p).2
        have jp := (mem_filter.mp r).2
        omega
      · have jf := mem_range.mp (mem_filter.mp r).1
        omega
    · have il := mem_range.mp (mem_filter.mp p).1
      omega
  intro i ii j jj ok
  have h := shellBounds ok
  rcases mem_union.mp ii with a|a <;> rcases mem_union.mp jj with b|b
  · have il := ltS a; have jl := ltS b; omega
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp b
    exact cross a hv ok
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    obtain ⟨p,q,r,eq1,eq2,eq3,room⟩ := ok
    exact cross b hu ⟨q,p,r,eq2,eq1,by omega,by omega⟩
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    obtain ⟨v,hv,rfl⟩ := mem_image.mp b
    have us := ltS hu; have vs := ltS hv; omega

theorem odd_attained (m s : ℕ) (sm : s ≤ m) :
    ∃ S ⊆ range (2*m+2), Avoids (2*m+1) (2*s) S ∧
      totalWeight ((2*m+1).choose ·) S = 2*(ballSum (2*m) s +
        ballSum (2*m) (min (s-1) (2*m+1-3*s))) := by
  let f := min (s-1) (2*m+1-3*s)
  have cap : f ≤ s := by dsimp [f]; omega
  have bound : f ≤ 2*m+1-3*s := min_le_right ..
  have parity : f=0 ∨ f%2 ≠ s%2 := by dsimp [f]; omega
  exact ⟨reflectedTail _ (alternatingTail s f),reflected_inside (by omega) (alternating_subset cap),
    tail_avoids sm cap bound,(mirror_mass (by omega) (alternating_subset cap)).trans
      (congrArg (2*·) (tail_mass parity))⟩

theorem odd_maximum (m s : ℕ) (sm : s ≤ m) :
    IsGreatest {u : ℕ | ∃ S ⊆ range (2*m+2), Avoids (2*m+1) (2*s) S ∧
      totalWeight ((2*m+1).choose ·) S = u}
        (2*(ballSum (2*m) s + ballSum (2*m) (min (s-1) (2*m+1-3*s)))) := by
  refine ⟨odd_attained m s sm,?_⟩
  rintro _ ⟨S,inside,avoid,rfl⟩
  exact odd_bound sm inside avoid

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.alternatingTail
#print axioms Green51SymmetricLayers.reflectedTail
#print axioms Green51SymmetricLayers.alternating_subset
#print axioms Green51SymmetricLayers.reflected_inside
#print axioms Green51SymmetricLayers.tail_mass
#print axioms Green51SymmetricLayers.mirror_mass
#print axioms Green51SymmetricLayers.tail_avoids
#print axioms Green51SymmetricLayers.odd_attained
#print axioms Green51SymmetricLayers.odd_maximum
