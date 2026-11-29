import Green33TilingKernelDiscrepancy
import Green33TilingUnitSieve
import Green33TilingThreePrimeSize
import Green33EvenSquareOrders
import Green33AbelianBoundedDefect

/-! No reflected ordinary cyclic basis reaches the exact even square
budget beyond the two small roots. At all sufficiently large roots
the reflection hypothesis follows from the uniform rigidity theorem. -/
namespace Green33TotientObstruction
open Finset Green33TilingObstruction Green33SingerBlockingLayers Green33ReflectionRigidity
open scoped Classical Pointwise

private theorem absent_units {N:ℕ} [NeZero N] (m:ℕ) (order:N=m^2) (A B:Finset (ZMod N))
    (ac:A.card=m) (bc:B.card=m) (s t:ZMod N) (ra:reflected A s) (rb:reflected B t)
    (tile:direct A B) (cover:(A-A)∪(B-B)=univ) (no:noUnitDiff A) :
    N.totient+(m+2)≤2^N.primeFactors.card*(m+2)+2 := by
  have group:Fintype.card (ZMod N)=m^2:=(ZMod.card N).trans order
  have balance:=global_balance m A B ac bc s t ra rb group cover
  apply nonunit_sieve N (A-A) (m+2)
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
    exact no a ha b hb
  · rw [abs_le];omega
  intro d pos div
  let _ : NeZero d:=⟨pos.ne'⟩
  have out:=kernel_discrepancy m A B ac bc s t ra rb group tile cover (residue div) (ZMod.castHom_surjective div)
  push_cast;convert out

private theorem reflected_coordinates (v:ℕ+) (m:ℕ) (sq:v.val=m^2) (large:2< m)
    (D:Finset (ZMod (2*v.val))) (full:D+D=univ) (budget:D.card≤2*m)
    (c:ZMod (2*v.val)) (stable:reflected D c) (many:3≤ m.primeFactors.card) : False := by
  obtain ⟨A,B,eq,ac,bc,tile,cov⟩:=balanced_coordinates v m sq D full budget
  obtain ⟨s,ra,rb⟩:=layer_reflections v A B (ac ▸ (by omega : 1< m)) tile c (eq ▸ stable)
  have both:=differences_cover A B s 0 1 (by simpa only [sub_zero] using ra) rb cov
  have cover:(A-A)∪(B-B)=univ:=by
    apply eq_univ_of_forall
    intro z
    rcases both z with h|h
    · exact mem_union_left _ (mem_sub.mpr h)
    exact mem_union_right _ (mem_sub.mpr h)
  have big:1<v.val:=by rw [sq];nlinarith only [large]
  have raw:v.val.totient+(m+2)≤2^v.val.primeFactors.card*(m+2)+2:=by
    rcases unit_exclusion big A B tile with a|b
    · exact absent_units m sq A B ac bc s (s-1) ra rb tile cover a
    exact absent_units m sq B A bc ac (s-1) s rb ra (direct_swap A B tile)
      ((union_comm (B-B) (A-A)).trans cover) b
  rw [sq,totient_square (by omega),Nat.primeFactors_pow _ (by decide)] at raw
  obtain ⟨phi,ord⟩:=three_prime_size m many
  have mul:=Nat.mul_le_mul_left m phi
  nlinarith only [mul,raw,ord]

theorem reflected_minimum (m:ℕ) [NeZero m] (large:2< m) (D:Finset (ZMod (2*m^2)))
    (full:D+D=univ) (c:ZMod (2*m^2)) (stable:reflected D c) : 2*m+1≤D.card := by
  by_cases few:m.primeFactors.card≤2
  · exact even_square_minimum m large few D full
  by_contra! fail
  let v:ℕ+:=⟨m^2,by positivity⟩
  have fit:D.card≤2*m:=by omega
  exact reflected_coordinates v m rfl large D full fit c stable (by omega)

/-- At every sufficiently large root, every full ordinary basis in
the cyclic group of order 2m² needs at least 2m+1 labels. -/
theorem all_large_minimum :
    ∃ R:ℕ,∀ m:ℕ,[NeZero m] → R≤ m → ∀ D:Finset (ZMod (2*m^2)),D+D=univ → 2*m+1≤D.card := by
  obtain ⟨K,cut⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨max 3 K,?_⟩
  intro m _ late D full
  by_contra! small
  have large:2< m:=by omega
  let v:ℕ+:=⟨m^2,by positivity⟩
  have fit:D.card≤2*m:=by omega
  obtain ⟨A,B,eq,ac,bc,_,_⟩:=balanced_coordinates v m rfl D full fit
  have card:D.card=2*m:=by
    calc D.card=(split A B).card:=congrArg Finset.card eq
         _=A.card+B.card:=split_card A B
         _=2*m:=by rw [ac,bc,two_mul]
  have budget:D.card^2≤2*Fintype.card (ZMod (2*m^2))+0:=by rw [card,ZMod.card];nlinarith
  obtain ⟨c,stable⟩:=cut 0 _ D (by omega) full budget
  have ref:reflected D c:=fun a ha=>(mem_filter.mp (show a∈reflectedPart D c by rwa [stable])).2
  have impossible:=reflected_minimum m large D full c ref
  omega

theorem all_large_deficit :
    ∃ R:ℕ,∀ m:ℕ,[NeZero m] → R≤ m → ∀ D:Finset (ZMod (2*m^2)),D+D=univ →
      2*(2*m^2)+(4*m+1)≤D.card^2 := by
  obtain ⟨R,law⟩:=all_large_minimum
  refine ⟨R,?_⟩
  intro m _ late D full
  have bound:=Nat.pow_le_pow_left (law m late D full) 2
  nlinarith only [bound]

#print axioms reflected_minimum
#print axioms all_large_minimum
#print axioms all_large_deficit
end Green33TotientObstruction
