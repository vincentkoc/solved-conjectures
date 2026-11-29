import Green33TilingMissingFiber
import Green33ParitySlideCoordinates

/-! An ordinary basis at the even-order equality splits into a direct
tiling by two equal factors. Both of their self-sums must cover the
remaining parity layer, with its actual carry. -/
namespace Green33TilingObstruction
open Finset Green33ParitySlides Green33SingerBlockingLayers
open scoped Classical Pointwise

private theorem balanced {a b m:ℕ} (sum:a+b≤2*m) (prod:m^2≤a*b) : a=m ∧ b=m := by
  have s:(a:ℤ)+b≤2*m:=by exact_mod_cast sum
  have p:(m:ℤ)^2≤a*b:=by exact_mod_cast prod
  have sq:=mul_self_le_mul_self (by positivity : (0:ℤ)≤a+b) s
  have diff:(a:ℤ)=b:=by nlinarith only [sq,p,sq_nonneg ((a:ℤ)-b)]
  have eq:(a:ℤ)=m:=by
    rw [←diff] at s p
    have a0:(0:ℤ)≤a:=by positivity
    have m0:(0:ℤ)≤ m:=by positivity
    nlinarith only [s,p,a0,m0]
  exact_mod_cast (show (a:ℤ)=m ∧ (b:ℤ)=m from ⟨eq,diff.symm.trans eq⟩)

theorem balanced_coordinates (v:ℕ+) (m:ℕ) (sq:v.val=m^2) (D:Finset (ZMod (2*v.val))) (full:D+D=univ) (budget:D.card≤2*m) :
    ∃ A B:Finset (ZMod v), D=split A B ∧ A.card=m ∧ B.card=m ∧ direct A B ∧ layerCover A B 0 1 := by
  obtain ⟨A,B,eq⟩:=exists_split (v:=v) D
  have f:=eq ▸ full
  obtain ⟨cross,side⟩:=full_layers A B f
  have cap:=card_add_le (s:=A) (t:=B)
  rw [cross,card_univ,ZMod.card] at cap
  have total:A.card+B.card≤2*m:=(split_card A B) ▸ (eq ▸ budget)
  obtain ⟨ac,bc⟩:=balanced total (sq.ge.trans cap)
  refine ⟨A,B,eq,ac,bc,?_,?_⟩
  · apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro g
      obtain ⟨a,ha,b,hb,e⟩:=mem_add.mp (show g∈A+B by rw [cross];exact mem_univ _)
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),e⟩
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,ac,bc,ZMod.card,sq,pow_two]
  intro g
  have hg:g∈(A+A)∪({1}+(B+B)):=side ▸ mem_univ _
  rcases mem_union.mp hg with h|h
  · obtain ⟨a,ha,b,hb,e⟩:=mem_add.mp h
    exact Or.inl ⟨a,ha,b,hb,by simpa using e⟩
  obtain ⟨t,ht,y,hy,e⟩:=mem_add.mp h
  obtain ⟨b,hb,c,hc,h⟩:=mem_add.mp hy
  exact Or.inr ⟨b,hb,c,hc,by rw [h,←mem_singleton.mp ht,e]⟩

theorem balanced_layers (m:ℕ) [NeZero m] (pos:0< m) (D:Finset (ZMod (2*m^2))) (full:D+D=univ) (budget:D.card≤2*m) :
    ∃ A B:Finset (ZMod (m^2)), A.card=m ∧ B.card=m ∧ direct A B ∧ layerCover A B 0 1 := by
  obtain ⟨A,B,_,rest⟩:=balanced_coordinates ⟨m^2,pow_pos pos _⟩ m rfl D full budget
  exact ⟨A,B,rest⟩

theorem direct_swap {G:Type*} [AddCommGroup G] (A B:Finset G) (tile:direct A B):direct B A := by
  have h:=tile.comp (Equiv.prodComm B A).bijective
  change Function.Bijective (fun v:B×A=>(v.2:G)+(v.1:G)) at h
  unfold direct
  simpa only [add_comm] using h

theorem two_prime_endpoint {N p q:ℕ} [NeZero N] (large:1<N) (pp:p.Prime) (pq:q.Prime) (hp:p∣N) (hq:q∣N)
    (support:∀ r,r.Prime → r∣N → r=p ∨ r=q) (A B:Finset (ZMod N)) (tile:direct A B) (size:A.card=B.card)
    (s t:ZMod N) (cover:layerCover A B s t) : A.card≤2 := by
  let _ : NeZero p:=⟨pp.ne_zero⟩
  let _ : NeZero q:=⟨pq.ne_zero⟩
  have cap (X Y:Finset (ZMod N)) (v w:ZMod N) (d:direct X Y) (e:X.card=Y.card) (c:layerCover X Y v w)
      (no:noUnitDiff X) : Y.card≤2:=by
    rcases two_prime_class hp hq support X no with a|a
    · exact concentrated_cyclic pp.one_lt (residue hp) (ZMod.castHom_surjective hp) X Y d e v w c a
    exact concentrated_cyclic pq.one_lt (residue hq) (ZMod.castHom_surjective hq) X Y d e v w c a
  rcases unit_exclusion large A B tile with a|b
  · exact size ▸ cap A B s t tile size cover a
  exact cap B A t s (direct_swap A B tile) size.symm (fun g=>(cover g).symm) b

#print axioms balanced_layers
#print axioms two_prime_endpoint
end Green33TilingObstruction
