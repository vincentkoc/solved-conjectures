import Green33EvenOrderMixedSurplus

/-! At orders divisible by four, the mixed surplus of a large
ordinary basis in the uniform reflection range is even. -/
namespace Green33ParityVariance
open Finset Green33TilingObstruction Green33TotientObstruction Green33ParitySlides
open Green33SingerBlockingLayers Green33ReflectionRigidity
open scoped Pointwise Classical

private theorem axis_charge {v:ℕ+} (div:2∣v.val) (A:Finset (ZMod v)) (s:ZMod v)
    (sym:reflected A s) : (A.card:ZMod 2)*residue div s=0 := by
  let π:=residue div
  have inj:Function.Injective (fun a:ZMod v=>s-a):=fun _ _ e=>by simpa using e
  have eq:A.image (fun a=>s-a)=A:=by
    ext a;constructor
    · rintro h;obtain ⟨x,hx,rfl⟩:=mem_image.mp h;exact sym x hx
    intro h;exact mem_image.mpr ⟨s-a,sym a h,by abel⟩
  have sum:(∑ a∈A,π (s-a))=∑ a∈A,π a:=calc
    _=∑ a∈A.image (fun x=>s-x),π a:=(sum_image (f:=π) (fun _ _ _ _ e=>inj e)).symm
    _=_:=by rw [eq]
  simp only [map_sub,sum_sub_distrib,sum_const,nsmul_eq_mul] at sum
  have two (z:ZMod 2):z+z=0:=by revert z;decide
  exact (sub_eq_iff_eq_add.mp sum).trans (two _)

private theorem even_product {v:ℕ+} (div:2∣v.val) {A B:Finset (ZMod v)} (s:ZMod v)
    (left:reflected A s) (right:reflected B (s-1)) : 2∣A.card*B.card := by
  by_contra absent
  have non:((A.card*B.card:ℕ):ZMod 2)≠0:=fun eq=>absent ((ZMod.natCast_eq_zero_iff _ 2).mp eq)
  rw [Nat.cast_mul] at non
  have a:residue div s=0:=(mul_eq_zero.mp (axis_charge div A s left)).resolve_left (left_ne_zero_of_mul non)
  have b:residue div (s-1)=0:=(mul_eq_zero.mp (axis_charge div B (s-1) right)).resolve_left (right_ne_zero_of_mul non)
  have one:residue div (1:ZMod v)=1:=(ZMod.castHom div (ZMod 2)).map_one
  rw [map_sub,a,one] at b
  norm_num at b

private theorem exchanged_fiber {v:ℕ+} (A B:Finset (ZMod v)) (cross:A+B=univ) (s:ZMod v)
    (left:∀ a∈A,s-a∈B) (right:∀ b∈B,s-b∈A) :
    A.card=B.card ∧ v.val+A.card≤A.card*B.card+1 := by
  have caps (X Y:Finset (ZMod v)) (h:∀ a∈X,s-a∈Y):X.card≤Y.card:=
    card_le_card_of_injOn (fun a=>s-a) h (fun _ _ _ _ e=>by simpa using e)
  refine ⟨le_antisymm (caps A B left) (caps B A right),?_⟩
  let P:=A×ˢB
  let X:=P.filter (fun u=>u.1+u.2=s)
  let Y:=P.filter (fun u=>u.1+u.2≠s)
  have count:X.card+Y.card=A.card*B.card:=(card_filter_add_card_filter_not (fun u:ZMod v×ZMod v=>u.1+u.2=s)).trans (card_product ..)
  have hit:A.card≤X.card:=by
    apply card_le_card_of_injOn (fun a=>(a,s-a))
    · intro a ha;exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,left a ha⟩,by change a+(s-a)=s;abel⟩
    intro x _ y _ e;exact congrArg Prod.fst e
  have sub:(univ.erase s)⊆Y.image (fun u=>u.1+u.2):=by
    intro z hz
    obtain ⟨a,ha,b,hb,e⟩:=mem_add.mp (show z∈A+B from cross ▸ mem_univ _)
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,e ▸ (mem_erase.mp hz).1⟩,e⟩
  have rest: (univ.erase s).card≤Y.card:=(card_le_card sub).trans card_image_le
  have whole:=card_erase_add_one (mem_univ s)
  rw [card_univ,ZMod.card] at whole
  omega

/-- A repeated mixed residue at an even inner order incurs at least
two excess representations in total. -/
theorem dyadic_mixed_surplus : ∃ K:ℕ,∀ (v:ℕ+),2∣v.val → ∀ A B:Finset (ZMod v),
    ∀ H:ℕ, max K (4*H+1)≤A.card+B.card → split A B+split A B=univ →
    (A.card+B.card)^2≤4*v.val+H → 2∣A.card*B.card ∧ v.val+2≤A.card*B.card := by
  obtain ⟨K,force⟩:=Green33AbelianDefect.reflection_uniform
  obtain ⟨J,surplus⟩:=mixed_surplus
  refine ⟨max 6 (max K J),?_⟩
  intro v div A B H late full budget
  have large:=Nat.le_of_dvd v.property div
  have lg:1<v.val:=Nat.lt_of_succ_le large
  have target:max J (4*H+1)≤A.card+B.card:=by omega
  have extra:=surplus v lg A B H target full budget
  have threshold:max K (4*H+1)≤(split A B).card:=by rw [split_card];omega
  have norm:(split A B).card^2≤2*Fintype.card (ZMod (2*v.val))+H:=by rw [split_card,ZMod.card];omega
  obtain ⟨c,stable⟩:=force H _ _ threshold full norm
  have ref:reflected (split A B) c:=fun a ha=>(mem_filter.mp (show a∈reflectedPart (split A B) c by rwa [stable])).2
  rcases layer_axes v A B c ref with ⟨s,ra,rb⟩|⟨s,l,r⟩
  · have ev:=even_product div s ra rb
    exact ⟨ev,by omega⟩
  obtain ⟨same,many⟩:=exchanged_fiber A B (full_layers A B full).1 s l r
  rw [same] at budget late many
  have eq:(B.card+B.card)^2=4*(B.card*B.card):=by ring
  omega

theorem divisible_four_deficit : ∃ V:ℕ,∀ (v:ℕ+),2∣v.val → V≤v.val → ∀ D:Finset (ZMod (2*v.val)),
    D+D=univ → 4*v.val+8≤D.card^2 := by
  obtain ⟨K,law⟩:=dyadic_mixed_surplus
  let L:=max 29 K
  refine ⟨L^2+2,?_⟩
  intro v div large D full
  obtain ⟨A,B,eq⟩:=exists_split (v:=v) D
  subst D;rw [split_card]
  have cross:=(full_layers A B full).1
  have cap:=card_add_le (s:=A) (t:=B)
  rw [cross,card_univ,ZMod.card] at cap
  have sq:4*(A.card*B.card)≤(A.card+B.card)^2:=by nlinarith only [sq_nonneg ((A.card:ℤ)-B.card)]
  have late:L≤A.card+B.card:=by
    by_contra! h;have too:=Nat.pow_le_pow_left h.le 2;omega
  by_contra! fail
  have more:=law v div A B 7 (by dsimp [L] at late;omega) full (by omega)
  omega

#print axioms dyadic_mixed_surplus
#print axioms divisible_four_deficit
end Green33ParityVariance
