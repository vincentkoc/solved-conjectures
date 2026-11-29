import Green33ForcedCycleCost
import Green33StrictFiberAssembly
import Green33CofactorArmFamily

/-! Sizes and supports of cyclic quotient fibers. Strict lifts of a finite
seed can be realized within its original residue classes on every large multiple. -/
namespace Green33ForcedCycles
open Finset Filter Green33ForcedLift Green33AllCofactorRepair Green33StrictReduction
open scoped Pointwise
variable {M P : ℕ+}

def reduction (M P : ℕ+) : ZMod (M*P) →+ ZMod M :=
  (ZMod.castHom (show M.val∣(M*P).val from dvd_mul_right ..) (ZMod M)).toAddMonoidHom

theorem reduction_place (a : ZMod M) (u : ZMod P) : reduction M P (place a u)=a := by
  calc
    _ = ((a.val+M.val*u.val:ℕ):ZMod M) := map_natCast
      (ZMod.castHom (show M.val∣(M*P).val from dvd_mul_right ..) (ZMod M)) _
    _ = a := by simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_self,zero_mul,add_zero]

theorem cyclic_fiber_lower (M P : ℕ+) (z : ZMod M) :
    P.val ≤ (part (reduction M P) univ z).card := by
  let f : ZMod P ↪ ZMod (M*P) := ⟨place z,fun _ _ h => (place_injective h).2⟩
  calc
    P.val = ((univ : Finset (ZMod P)).map f).card := by rw [card_map,card_univ,ZMod.card]
    _ ≤ _ := card_le_card (by
      intro x hx
      obtain ⟨u,_,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_univ _,reduction_place z u⟩)

theorem supported_lifts (S : Finset (ZMod M)) (strict : StrictCover S) :
    ∃ K : ℕ, ∀ᶠ P : ℕ+ in atTop, ∃ B : Finset (ZMod (M*P)), StrictCover B ∧
      (∀ b∈B,reduction M P b∈S) ∧ B.card ≤ S.card*(P.val.sqrt+K*(P.val.sqrt.sqrt+1)) := by
  classical
  obtain ⟨K,all⟩ := cofactor_arms S
  refine ⟨K,?_⟩
  filter_upwards [all] with P hp
  obtain ⟨w,h,_,upper,pairs⟩ := hp
  let F (i:S) : Finset (ZMod P) := (range h).image fun t:ℕ => (w i:ZMod P)*(t:ZMod P)
  let B : Finset (ZMod (M*P)) := univ.biUnion fun i:S => (F i).image (place i.val)
  have member (i:S) {t:ℕ} (ht : t<h) : place i.val ((w i:ZMod P)*(t:ZMod P))∈B :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_image_of_mem _ (mem_range.mpr ht))⟩
  refine ⟨B,fun x=> ?_,?_,?_⟩
  · obtain ⟨i,hi,j,hj,different,eq⟩ := strict (x.val:ZMod M)
    obtain ⟨y,converts⟩ := fiber_target x i j eq
    let i' : S := ⟨i,hi⟩
    let j' : S := ⟨j,hj⟩
    obtain ⟨a,ha,b,hb,e,hit⟩ := pairs i' j' (fun h=>different (congrArg Subtype.val h)) y.val
    refine ⟨_,member i' ha,_,member j' hb,fun h=>different (place_injective h).1,converts _ _ ?_⟩
    have red := congrArg (fun z:ℤ=>(z:ZMod P)) hit
    have zero : (P.val:ZMod P)=0 := ZMod.natCast_self _
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_zmod_val,zero,
      zero_mul,add_zero] using red.symm
  · intro b hb
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    rw [reduction_place]
    exact i.property
  · have cap : B.card ≤ ∑ i:S,(F i).card :=
      card_biUnion_le.trans (sum_le_sum (fun _ _=>card_image_le))
    have short (i:S) : (F i).card ≤ h := card_image_le.trans_eq (card_range h)
    refine cap.trans ((sum_le_sum (s:=univ) (fun i _=>short i)).trans ?_)
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
    exact Nat.mul_le_mul_left S.card upper

#print axioms reduction_place
#print axioms cyclic_fiber_lower
#print axioms supported_lifts
end Green33ForcedCycles
