import Green33SlideSurvivalFloor
import Green33OddQuotientSlides

/-! Mean coverage from sums with two different quotient labels. -/
open Finset Green33LayerSlides
open scoped Pointwise
namespace Green33SlideFloor
variable {H:Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m:ℕ+}

def crossSet (π:H→+ZMod m) (T:Finset H) : Finset H :=
  ((T ×ˢ T).filter fun p => π p.1≠π p.2).image (fun p => p.1+p.2)

omit [Fintype H] in
private theorem cross_mem (π:H→+ZMod m) (T:Finset H) (a:H) :
    a∈crossSet π T ↔ ∃ u∈T,∃ v∈T,π u≠π v ∧ u+v=a := by
  constructor
  · intro ha
    obtain ⟨⟨u,v⟩,hp,eq⟩:=mem_image.mp ha
    obtain ⟨uv,ne⟩:=mem_filter.mp hp
    exact ⟨u,(mem_product.mp uv).1,v,(mem_product.mp uv).2,ne,eq⟩
  · rintro ⟨u,hu,v,hv,ne,eq⟩
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,ne⟩,eq⟩

def lowerLabels (c:ZMod m) : Finset (ZMod m) := univ.filter fun i => i.val<(c-i).val
private theorem separate (c i:ZMod m) (hi:i∈lowerLabels c) : c-i∉lowerLabels c := by
  intro h
  have a:=(mem_filter.mp hi).2
  have b:=(mem_filter.mp h).2
  rw [sub_sub_cancel] at b
  exact (lt_asymm a b)

def block (π:H→+ZMod m) (T:Finset H) (y:H) (i:ZMod m) : Finset π.ker :=
  if i∈lowerLabels (π y) then rowSupport π T y i (π y-i) else ∅

private theorem union_mem (π:H→+ZMod m) (T:Finset H) (y:H) (z:π.ker) :
    z∈univ.biUnion (block π T y) ↔ y+(z:H)∈crossSet π T := by
  constructor
  · intro hz
    obtain ⟨i,_,hb⟩:=mem_biUnion.mp hz
    by_cases inside:i∈lowerLabels (π y)
    · rw [block,if_pos inside] at hb
      obtain ⟨u,hu,v,hv,eq⟩:=mem_add.mp (mem_filter.mp hb).2
      obtain ⟨hu,ui⟩:=mem_filter.mp hu
      obtain ⟨hv,vi⟩:=mem_filter.mp hv
      apply (cross_mem _ _ _).mpr
      refine ⟨u,hu,v,hv,?_,eq⟩
      rw [ui,vi]
      exact fun eq=>((mem_filter.mp inside).2).ne (congrArg ZMod.val eq)
    · simp [block,inside] at hb
  · intro hz
    obtain ⟨u,hu,v,hv,ne,uv⟩:=(cross_mem _ _ _).mp hz
    have row:π u+π v=π y:=by
      have t:=congrArg π uv
      simpa only [map_add,AddMonoidHom.mem_ker.mp z.property,add_zero] using t
    have go (a b:H) (ha:a∈T) (hb:b∈T) (lo:(π a).val<(π b).val)
        (r:π a+π b=π y) (e:a+b=y+(z:H)) : z∈univ.biUnion (block π T y):=by
      have rem:π y-π a=π b:=by rw [←r];abel
      have sel:π a∈lowerLabels (π y):=mem_filter.mpr ⟨mem_univ _,rem.symm ▸ lo⟩
      apply mem_biUnion.mpr
      refine ⟨π a,mem_univ _,?_⟩
      rw [block,if_pos sel,rem]
      exact mem_filter.mpr ⟨mem_univ _,mem_add.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,b,mem_filter.mpr ⟨hb,rfl⟩,e⟩⟩
    rcases lt_or_gt_of_ne (show (π u).val≠(π v).val from fun e=>ne (ZMod.val_injective _ e)) with h|h
    · exact go u v hu hv h row uv
    · exact go v u hv hu h ((add_comm _ _).trans row) ((add_comm _ _).trans uv)

private theorem row_card (π:H→+ZMod m) (T:Finset H) (y:H) :
    (univ.biUnion (block π T y)).card=(layer π (crossSet π T) (π y)).card := by
  apply card_bij (fun (z:π.ker) _ => y+(z:H))
  · intro z hz
    exact mem_filter.mpr ⟨(union_mem π T y z).mp hz,by simp only [map_add,AddMonoidHom.mem_ker.mp z.property,add_zero]⟩
  · intro a _ b _ eq
    exact Subtype.ext (add_left_cancel eq)
  · intro a ha
    obtain ⟨hit,r⟩:=mem_filter.mp ha
    let z:π.ker:=⟨a-y,by simp [AddMonoidHom.mem_ker,r]⟩
    have eq:y+(z:H)=a:=by dsimp [z];abel
    exact ⟨z,(union_mem π T y z).mpr (eq ▸ hit),eq⟩

/-- For every physical target y the original cross-sum coverage of its
quotient row controls the probability of hitting y after shifting. -/
theorem point_floor (π:H→+ZMod m) (T:Finset H) (y:H) :
    (1-Real.exp (-1))*((layer π (crossSet π T) (π y)).card:ℝ)/Fintype.card π.ker ≤
      ((univ.filter fun h:ZMod m→π.ker => y∈displaced π T h+displaced π T h).card:ℝ)/
        (Fintype.card π.ker:ℝ)^m.val := by
  let hit (h:ZMod m→π.ker):=y∈displaced π T h+displaced π T h
  have w (h:ZMod m→π.ker) (i:ZMod m) (inside:i∈lowerLabels (π y))
      (present:0-(h i+h (π y-i))∈block π T y i) : hit h := by
    rw [block,if_pos inside] at present
    have claim: y+((0:π.ker):H)∈displaced π T h+displaced π T h:=
      (displaced_sum _ _ _ _ _).mpr ⟨i,π y-i,by abel,(mem_filter.mp present).2⟩
    simpa [hit] using claim
  have b:=matching_floor (lowerLabels (π y)) (fun i=>π y-i) (separate _) (0:π.ker) (block π T y)
    (fun i hi=>by simp [block,hi]) hit w
  simpa only [row_card,ZMod.card,hit] using b

/-- In a cyclic quotient of any order, the expected number of covered
points after shifting is at least (1−1/e) times the number originally
represented by summands with distinct labels. -/
theorem cross_mean_floor (π:H→+ZMod m) (onto:Function.Surjective π) (T:Finset H) :
    (1-Real.exp (-1))*((crossSet π T).card:ℝ)/Fintype.card H ≤ meanCoverage π T := by
  classical
  let k:ℝ:=Fintype.card π.ker
  let N:ℝ:=Fintype.card H
  let d:ℝ:=k^m.val
  let X:=crossSet π T
  let f (h:ZMod m→π.ker):=displaced π T h+displaced π T h
  let s:=Function.surjInv onto
  have right:=Function.rightInverse_surjInv onto
  have totN: ∑ y:H,(layer π X (π y)).card=Fintype.card π.ker*X.card:=by
    rw [←(sectionCoordinates π s right).sum_comp (fun y=>(layer π X (π y)).card),Fintype.sum_prod_type]
    have lab (c:ZMod m) (z:π.ker): π (sectionCoordinates π s right (c,z))=c:=by
      change π (s c+(z:H))=c
      rw [map_add,right,AddMonoidHom.mem_ker.mp z.property,add_zero]
    simp_rw [lab]
    simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum]
    congr 1
    simpa [layer] using sum_card_fiberwise_eq_card_filter X (univ:Finset (ZMod m)) π
  have counts:(∑ y:H,(univ.filter fun h:ZMod m→π.ker => y∈f h).card)=∑ h,(f h).card:=by
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    rw [←card_filter]
    simp
  have rowSum:(∑ y:H,((layer π X (π y)).card:ℝ))=k*X.card:=by dsimp only [k];exact_mod_cast totN
  have hitSum:(∑ y:H,((univ.filter fun h:ZMod m→π.ker => y∈f h).card:ℝ))=∑ h,((f h).card:ℝ):=by exact_mod_cast counts
  have lo:=sum_le_sum (s:=(univ:Finset H)) fun y _=>point_floor π T y
  change (∑ y:H,(1-Real.exp (-1))*((layer π X (π y)).card:ℝ)/k)≤
    ∑ y:H,((univ.filter fun h:ZMod m→π.ker => y∈f h).card:ℝ)/d at lo
  rw [←sum_div,←mul_sum,rowSum,←sum_div,hitSum] at lo
  have kp:0<k:=by dsimp [k];positivity
  have np:0<N:=by dsimp [N];positivity
  change (1-Real.exp (-1))*X.card/N ≤ (∑ h,((f h).card:ℝ))/(N*d)
  rw [mul_comm N d,←div_div]
  apply div_le_div_of_nonneg_right _ np.le
  calc
    _=(1-Real.exp (-1))*(k*X.card)/k:=by field_simp
    _≤_:=lo
#print axioms point_floor
#print axioms cross_mean_floor
end Green33SlideFloor
