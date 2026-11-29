import Green33TilingPowerGap
import Green33AbelianBoundedDefect

/-! Bases with a bounded absolute deficit cannot have unique mixed
sums at large even cyclic orders. In particular the squared deficit
at every sufficiently large even order is at least four. -/
namespace Green33ParityVariance
open Finset Green33TilingObstruction Green33TotientObstruction Green33ParitySlides
open Green33SingerBlockingLayers Green33ReflectionRigidity
open scoped Pointwise Classical

/-- At every fixed multiple of the total size, the squared layer-size
imbalance eventually exceeds that multiple in a direct reflected cover. -/
theorem linear_gap (T:ℕ) : ∃ K:ℕ,∀ (N:ℕ) [NeZero N],1<N → ∀ A B:Finset (ZMod N),
    ∀ s t,reflected A s → reflected B t → direct A B → (A-A)∪(B-B)=univ →
    K≤A.card+B.card → T*(A.card+B.card)<((A.card:ℤ)-B.card).natAbs^2 := by
  let c:=6^3*(4^3)^(4^3)
  refine ⟨c*(T+1)^3+1,?_⟩
  intro N _ large A B s t ra rb tile cover late
  let k:=A.card+B.card
  have order:N=A.card*B.card:=by
    have h:=Fintype.card_congr (Equiv.ofBijective _ tile)
    simpa only [Fintype.card_prod,Fintype.card_coe,ZMod.card] using h.symm
  have volume:N≤k^2:=by dsimp only [k];nlinarith only [order,Nat.zero_le (A.card^2),Nat.zero_le (B.card^2),Nat.zero_le (A.card*B.card)]
  have bound:=all_exponents 3 N large A B s t ra rb tile cover
  change k^6≤c*N*(loss A.card B.card)^3 at bound
  by_contra! small
  have low:loss A.card B.card≤(T+1)*k:=by
    dsimp only [loss,k]
    rw [Nat.add_mul,one_mul];omega
  have out:k^6≤c*(T+1)^3*k^5:=calc
    _≤_:=bound
    _≤c*k^2*((T+1)*k)^3:=by gcongr
    _=_:=by ring
  have pos:0<k:=by change _≤k at late;omega
  have no:k≤c*(T+1)^3:=by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 5)
    simpa only [←pow_succ',show 5+1=6 from rfl] using out
  change _≤k at late
  omega

private theorem ordinary_layers (v:ℕ+) (A B:Finset (ZMod v))
    (full:split A B+split A B=univ) : A+B=univ ∧ layerCover A B 0 1 := by
  obtain ⟨cross,side⟩:=full_layers A B full
  refine ⟨cross,?_⟩
  intro g
  have hg:g∈(A+A)∪({1}+(B+B)):=side ▸ mem_univ _
  rcases mem_union.mp hg with a|b
  · obtain ⟨x,hx,y,hy,e⟩:=mem_add.mp a
    exact Or.inl ⟨x,hx,y,hy,by simpa using e⟩
  obtain ⟨z,hz,u,hu,e⟩:=mem_add.mp b
  obtain ⟨x,hx,y,hy,h⟩:=mem_add.mp hu
  exact Or.inr ⟨x,hx,y,hy,by rw [h,←mem_singleton.mp hz,e]⟩

private theorem equality_direct (v:ℕ+) (A B:Finset (ZMod v)) (cross:A+B=univ)
    (eq:A.card*B.card=v.val) : direct A B := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro z
    obtain ⟨a,ha,b,hb,e⟩:=mem_add.mp (show z∈A+B from cross ▸ mem_univ _)
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),e⟩
  simpa only [Fintype.card_prod,Fintype.card_coe,ZMod.card] using eq

private theorem direct_cover (v:ℕ+) (A B:Finset (ZMod v)) (big:1<A.card)
    (tile:direct A B) (full:layerCover A B 0 1) (c:ZMod (2*v.val)) (sym:reflected (split A B) c) :
    ∃ s t,reflected A s ∧ reflected B t ∧ (A-A)∪(B-B)=univ := by
  obtain ⟨s,ra,rb⟩:=layer_reflections v A B big tile c sym
  refine ⟨s,s-1,ra,rb,?_⟩
  apply eq_univ_of_forall
  intro z
  rcases differences_cover A B s 0 1 (by simpa only [sub_zero] using ra) rb full z with x|y
  · exact mem_union_left _ (mem_sub.mpr x)
  exact mem_union_right _ (mem_sub.mpr y)

private theorem balance (a b:ℕ) :
    (a+b)^2=4*(a*b)+((a:ℤ)-b).natAbs^2 := by
  apply (Nat.cast_inj (R:=ℤ)).mp
  push_cast
  rw [sq_abs];ring

/-- At large size, an ordinary cyclic basis with squared deficit H
and at least 4H+1 labels must have a repeated mixed-parity sum. -/
theorem mixed_surplus : ∃ K:ℕ,∀ (v:ℕ+),1<v.val → ∀ A B:Finset (ZMod v),
    ∀ H:ℕ, max K (4*H+1)≤A.card+B.card → split A B+split A B=univ →
    (A.card+B.card)^2≤4*v.val+H → v.val<A.card*B.card := by
  obtain ⟨K,force⟩:=Green33AbelianDefect.reflection_uniform
  obtain ⟨J,gap⟩:=linear_gap 1
  refine ⟨max 6 (max K J),?_⟩
  intro v large A B H late full budget
  obtain ⟨cross,side⟩:=ordinary_layers v A B full
  have cap:=card_add_le (s:=A) (t:=B)
  rw [cross,card_univ,ZMod.card] at cap
  by_contra! no
  have equal:=le_antisymm no cap
  have tile:=equality_direct v A B cross equal
  have sum:=balance A.card B.card
  have small:((A.card:ℤ)-B.card).natAbs^2≤H:=by omega
  have big:1<A.card:=by
    by_contra! low
    have prod:=Nat.mul_le_mul_right B.card low
    have six:6≤A.card+B.card:=by omega
    have sq:=Nat.mul_le_mul_left (A.card+B.card) six
    nlinarith only [prod,sq,late,small,budget,equal,six,show 4*H+1≤A.card+B.card from by omega]
  have threshold:max K (4*H+1)≤(split A B).card:=by rw [split_card];omega
  have norm:(split A B).card^2≤2*Fintype.card (ZMod (2*v.val))+H:=by
    rw [split_card,ZMod.card];omega
  obtain ⟨c,stable⟩:=force H _ _ threshold full norm
  have ref:reflected (split A B) c:=fun a ha=>(mem_filter.mp (show a∈reflectedPart (split A B) c by rwa [stable])).2
  obtain ⟨s,t,ra,rb,both⟩:=direct_cover v A B big tile side c ref
  have bad:=gap v.val large A B s t ra rb tile both (by omega)
  omega

/-- Every sufficiently large even order, with its actual ordinary
full-sumset predicate and no reflection or parity-tiling hypothesis. -/
theorem even_order_deficit : ∃ V:ℕ,∀ (v:ℕ+), V≤v.val → ∀ D:Finset (ZMod (2*v.val)),
    D+D=univ → 4*v.val+4≤D.card^2 := by
  obtain ⟨K,repeats⟩:=mixed_surplus
  let L:=max 13 K
  refine ⟨L^2+2,?_⟩
  intro v size D full
  obtain ⟨A,B,eq⟩:=exists_split (v:=v) D
  subst D
  rw [split_card]
  obtain ⟨cross,_⟩:=ordinary_layers v A B full
  have cap:=card_add_le (s:=A) (t:=B)
  rw [cross,card_univ,ZMod.card] at cap
  have sum:=balance A.card B.card
  have late:L≤A.card+B.card:=by
    by_contra! h
    have sq:=Nat.pow_le_pow_left h.le 2
    omega
  by_contra! small
  have budget:(A.card+B.card)^2≤4*v.val+3:=by omega
  have large:1<v.val:=by omega
  have more:=repeats v large A B 3 (by dsimp [L] at late;omega) full budget
  omega

/-- At order sixteen, the degree-five circulant yields a direct
mixed layer with squared deficit four. -/
theorem order_sixteen : ∃ A B:Finset (ZMod (8:ℕ+)),direct A B ∧
    split A B+split A B=univ ∧ (split A B).card^2=4*8+4 := by
  let A:Finset (ZMod (8:ℕ+)):={0,4}
  let B:Finset (ZMod (8:ℕ+)):={0,1,6,7}
  have cross:A+B=univ:=by dsimp [A,B];decide
  have eq:A.card*B.card=(8:ℕ+).val:=by dsimp [A,B];decide
  refine ⟨A,B,equality_direct 8 A B cross eq,?_,?_⟩
  · rw [Green33ParitySlides.split_sums,cross]
    have side:(A+A)∪({1}+(B+B))=univ:=by dsimp [A,B];decide
    rw [side]
    apply eq_univ_of_card
    simp only [split_card,card_univ,ZMod.card]
    decide
  rw [split_card];dsimp [A,B];decide

#print axioms order_sixteen
#print axioms mixed_surplus
#print axioms even_order_deficit
#print axioms linear_gap
end Green33ParityVariance
