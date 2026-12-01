import Green75MedianPositions

/-! A uniformly unbalanced configuration requires many different rich lines. -/
noncomputable section
namespace Green75RichCarrierIncidences
open Finset Green75AffineSlopeCoordinates Green75LocalRayImbalance Green75MedianPositions

def determined (X : Finset Point) (a : ℝ) : Finset Point :=
  X.offDiag.image fun pq => lineThrough a pq.1 (slope a pq.1 pq.2)

def rich (X : Finset Point) (a : ℝ) (D : ℕ) : Finset Point :=
  (determined X a).filter fun L => D+2 ≤ (linePoints X a L).card

def everywhere (X : Finset Point) (D : ℕ) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, p ≠ q → (D:ℤ) < Green75.imbalance X p q

theorem covers (X : Finset Point) (a : ℝ) (inj : Set.InjOn (abscissa a) (X : Set Point))
    {D : ℕ} (bad : everywhere X D) (hn : 2 ≤ X.card) {p : Point} (hp : p∈X) :
    ∃ L ∈ rich X a D, p ∈ linePoints X a L ∧ (D:ℤ) < |rayBias X a L p| := by
  classical
  obtain ⟨q,hq,hpq,hb⟩ := local_balance X a inj hp hn
  let L := lineThrough a p (slope a p q)
  have hL : L ∈ determined X a := mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,hpq⟩,rfl⟩
  have hpL : p ∈ linePoints X a L := mem_filter.mpr ⟨hp,pivot_lies ..⟩
  have jump : (D:ℤ) < |rayBias X a L p| := (bad p hp q hq hpq).trans_le hb
  have room := ray_bound X a L p hpL
  exact ⟨L,mem_filter.mpr ⟨hL,by omega⟩,hpL,jump⟩

theorem many_lines (X : Finset Point) (a : ℝ) (inj : Set.InjOn (abscissa a) (X : Set Point))
    {D : ℕ} (bad : everywhere X D) (hn : 2 ≤ X.card) : 2*D+1 ≤ (rich X a D).card := by
  classical
  let H := rich X a D
  let P := linePoints X a
  let w := rayBias X a
  have carrier (p : Point) (hp : p∈X) := covers X a inj bad hn hp
  let c (p : Point) := if h : p∈X then (carrier p h).choose else (0,0)
  have car {p : Point} (hp : p∈X) : c p ∈ H ∧ p∈P (c p) ∧ (D:ℤ) < |w (c p) p| := by
    simpa [c,hp] using (carrier p hp).choose_spec
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<X.card by omega)
  have hH : 0<H.card := card_pos.mpr ⟨c x,(car hx).1⟩
  let E := H.offDiag.filter fun LM => ∃ p∈P LM.1, p∈P LM.2 ∧ |w LM.1 p| ≤ D ∧ (D:ℤ) < |w LM.2 p|
  have single {p q L M : Point} (lp : p∈P L) (lq : q∈P L) (mp : p∈P M) (mq : q∈P M)
      (diff : L≠M) : p=q := by
    by_contra h
    apply diff
    apply unique_line (fun e => h (inj (mem_filter.mp lp).1 (mem_filter.mp lq).1 e))
    · exact (mem_filter.mp lp).2
    · exact (mem_filter.mp lq).2
    · exact (mem_filter.mp mp).2
    · exact (mem_filter.mp mq).2
  have indeg (L : Point) (hL : L∈H) : D ≤ (E.filter fun LM => LM.1=L).card := by
    let G := (P L).filter fun p => |w L p| ≤ D
    have hc : D ≤ G.card := central_pivots X a inj L (by have := (mem_filter.mp hL).2; omega)
    apply hc.trans
    apply card_le_card_of_injOn (fun p => (L,c p))
    · intro p hp
      obtain ⟨pL,small⟩ := mem_filter.mp hp
      obtain ⟨M,cM,big⟩ := car (mem_filter.mp pL).1
      have diff : L ≠ c p := by intro h;rw [← h] at big;omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hL,M,diff⟩,p,pL,cM,small,big⟩,rfl⟩
    · intro p hp q hq eqn
      have e : c p=c q := congrArg Prod.snd eqn
      obtain ⟨pL,small⟩ := mem_filter.mp hp
      have qL := (mem_filter.mp hq).1
      obtain ⟨_,pM,big⟩ := car (mem_filter.mp pL).1
      have qM := (car (mem_filter.mp qL).1).2.1
      rw [← e] at qM
      exact single pL qL pM qM (fun h => by rw [← h] at big;omega)
  have count : H.card * D ≤ E.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := H)
      (fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).1)]
    change H.card*D ≤ ∑ L ∈ H, (E.filter fun LM => LM.1=L).card
    calc
      H.card*D = ∑ _L ∈ H,D := by simp
      _ ≤ _ := sum_le_sum fun L hL => indeg L hL
  let F := E.image Prod.swap
  have dis : Disjoint E F := by
    apply disjoint_left.mpr
    rintro ⟨L,M⟩ ef fm
    obtain ⟨⟨M',L'⟩,em,eqn⟩ := mem_image.mp fm
    obtain ⟨rfl,rfl⟩ : L'=L ∧ M'=M := ⟨congrArg Prod.fst eqn,congrArg Prod.snd eqn⟩
    obtain ⟨off,p,lp,mp,small,_⟩ := mem_filter.mp ef
    obtain ⟨_,q,mq,lq,_,big⟩ := mem_filter.mp em
    have pq := single lp lq mp mq (mem_offDiag.mp off).2.2
    subst q
    exact big.not_ge small
  have subset : E ∪ F ⊆ H.offDiag := by
    intro lm h
    rcases mem_union.mp h with e|f
    · exact (mem_filter.mp e).1
    · obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp f
      obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp (mem_filter.mp he).1
      exact mem_offDiag.mpr ⟨hv,hu,ne.symm⟩
  have bound := card_le_card subset
  have fsize : F.card=E.card := card_image_of_injective _ Prod.swap_injective
  rw [card_union_of_disjoint dis,fsize,offDiag_card,← Nat.mul_sub_one] at bound
  have cancel : H.card*(2*D) ≤ H.card*(H.card-1) := by rw [show H.card*(2*D) = H.card*D+H.card*D by ring];omega
  have := Nat.le_of_mul_le_mul_left cancel hH
  change 2*D+1 ≤ H.card
  omega

theorem bounded_multiplicity (X : Finset Point) {D : ℕ} (hn : 2 ≤ X.card)
    (cap : ∀ p∈X, ∀ q∈X, p≠q → (X.filter fun x => Green75.cross p q x=0).card ≤ D+1) :
    ∃ p∈X, ∃ q∈X, p≠q ∧ Green75.imbalance X p q ≤ D := by
  classical
  by_contra! fail
  obtain ⟨a,inj⟩ := generic X
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨L,hL,_⟩ := covers X a inj fail hn hp
  obtain ⟨hdet,hrich⟩ := mem_filter.mp hL
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hdet
  obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp huv
  have subset : linePoints X a (lineThrough a u (slope a u v)) ⊆ X.filter fun x => Green75.cross u v x=0 := by
    intro x hx
    obtain ⟨hX,hl⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hX,?_⟩
    by_cases xu : x=u
    · simpa [xu] using Green75.cross_self_left u v
    have nv : abscissa a v ≠ abscissa a u := fun h => ne (inj hv hu h).symm
    have nx : abscissa a x ≠ abscissa a u := fun h => xu (inj hX hu h)
    rw [cross_factor nv nx,(slope_lies nx _).mpr hl]
    ring
  have small := (card_le_card subset).trans (cap u hu v hv ne)
  change D+2 ≤ (linePoints X a (lineThrough a u (slope a u v))).card at hrich
  omega

#print axioms Green75RichCarrierIncidences.determined
#print axioms Green75RichCarrierIncidences.rich
#print axioms Green75RichCarrierIncidences.everywhere
#print axioms Green75RichCarrierIncidences.covers
#print axioms Green75RichCarrierIncidences.many_lines
#print axioms Green75RichCarrierIncidences.bounded_multiplicity
end Green75RichCarrierIncidences
