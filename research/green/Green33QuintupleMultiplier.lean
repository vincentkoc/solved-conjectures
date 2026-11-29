import Green33MooreFifthCoefficients
import Green33AutomorphismEnergyBounds

/-! A singleton peak at an affine translate forces a multiplier of the
basis and two distinct ordered representations at each quintuple label. -/
namespace Green33TopOrders
open Finset Green33CrossDilation Green33FifthDeficit Green33Multiplicity Green33ReflectionRigidity
open Green33BipartiteEnergy
open scoped Classical

variable {G:Type} [AddCommGroup G] [DecidableEq G]

theorem slope_inputs (D:Finset G) (φ:G→G) (z:G):
    slopeCount D φ z=(D.filter (fun b=>z-φ b∈D)).card:=by
  apply card_bij (fun p _=>p.2)
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab,eq⟩:=mem_filter.mp hp
    obtain ⟨ha,hb⟩:=mem_product.mp hab
    change a+φ b=z at eq
    exact mem_filter.mpr ⟨hb,by rwa [←eq,add_sub_cancel_right]⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
    change b=d at eq;subst d
    exact Prod.ext (add_right_cancel ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)) rfl
  · intro b hb
    obtain ⟨hb,h⟩:=mem_filter.mp hb
    exact ⟨(z-φ b,b),mem_filter.mpr ⟨mem_product.mpr ⟨h,hb⟩,sub_add_cancel ..⟩,rfl⟩

theorem no_quintuple_peak (D:Finset G) (st:reflectedPart D 0=D) (big:3<D.card)
    (two:Function.Injective (twice:G→G)) (three:Function.Injective (fun z:G=>3 • z))
    (five:Function.Injective (fun z:G=>5 • z)) (s:G)
    (prof:∀ z:G,slopeCount D fourfold z+(D.filter (fun a=>5 • a=z)).card=
      2+(if z=s then D.card-1 else 0)) : False := by
  let g:=slopeCount D fourfold
  let b (z:G):=(D.filter (fun a=>5 • a=z)).card
  have bg (z:G):b z≤1:=card_le_one.mpr fun _ ha _ hb=>five ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have cap (z:G):g z≤D.card:=by dsimp only [g];rw [slope_inputs];exact card_filter_le _ _
  have peak:g s=D.card:=by have h:=prof s;rw [if_pos rfl] at h;change g s+b s=_ at h;have:=bg s;have:=cap s;omega
  have negD (y:G):-y∈D ↔ y∈D:=by simpa only [st,zero_sub] using reflect_mem_iff D 0 y
  have sym:g (-s)=g s:=by
    dsimp only [g];rw [slope_inputs,slope_inputs];apply card_equiv (Equiv.neg G)
    intro a
    have negFour:fourfold (-a)= -fourfold a:=by dsimp only [fourfold,twice];abel
    have iden:-s-fourfold a= -(s-fourfold (-a)):=by rw [negFour];abel
    simp only [Equiv.neg_apply,mem_filter,negD,iden]
  have zero:s=0:=by
    by_contra nz
    have ne:-s≠s:=by
      intro eq;apply nz;apply two;change s+s=0+0
      calc s+s = -s+s := congrArg (·+s) eq.symm
           _=0+0:=by simp
    have h:=prof (-s);rw [if_neg ne,add_zero] at h
    change g (-s)+b (-s)=2 at h;omega
  subst s
  have all:D.filter (fun b=>0-fourfold b∈D)=D:=by
    apply eq_of_subset_of_card_le (filter_subset _ _);rw [←slope_inputs];exact peak.ge
  have closed (a:G) (ha:a∈D):fourfold a∈D:=by
    have h:a∈D.filter (fun b=>0-fourfold b∈D):=all.symm ▸ ha
    exact (negD _).mp (by simpa using (mem_filter.mp h).2)
  have image:D.image fourfold=D:=by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr closed)
    exact (card_image_of_injective D (show Function.Injective (fourfold:G→G) from two.comp two)).ge
  have same (z:G):g z=reps D z:=by
    dsimp only [g];rw [fourth_count D z two]
    have dd:doubled (doubled D)=D:=by simpa only [doubled,image_image,Function.comp_def,fourfold,twice] using image
    rw [dd];rfl
  obtain ⟨a,ha,ne⟩:∃ a∈D,a≠0:=by
    by_contra! h
    have le:D.card≤1:=card_le_one.mpr fun x hx y hy=>(h x hx).trans (h y hy).symm
    omega
  have nz:5 • a≠0:=fun eq=>ne (five (eq.trans (smul_zero 5).symm))
  have diff:a≠fourfold a:=by
    intro h;apply ne;apply three
    change 3 • a=3 • (0:G);rw [smul_zero]
    change a=(a+a)+(a+a) at h
    calc 3 • a=((a+a)+(a+a))-a:=by abel
         _=0:=by rw [←h,sub_self]
  have low:=prof (5 • a)
  rw [if_neg nz,add_zero] at low
  have bp:0<b (5 • a):=card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  have ax:a+fourfold a=5 • a:=by dsimp only [twice,fourfold];abel
  have ax':fourfold a+a=5 • a:=(add_comm ..).trans ax
  have reps2:1<reps D (5 • a):=by
    apply one_lt_card_iff.mpr
    exact ⟨(a,fourfold a),(fourfold a,a),mem_filter.mpr ⟨mem_product.mpr ⟨ha,closed a ha⟩,ax⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨closed a ha,ha⟩,ax'⟩,
      fun h=>diff (congrArg Prod.fst h)⟩
  change g (5 • a)+b (5 • a)=2 at low
  rw [same] at low;omega

#print axioms slope_inputs
#print axioms no_quintuple_peak
end Green33TopOrders
