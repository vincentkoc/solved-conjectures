import Erdos722UnmarkedCharacterTransport

/-! # Recovering all three axis dimensions and their span from unmarked point conjugacy -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint ThreeColourRows
noncomputable section
variable {d : ℕ}

theorem coset_transport {W Z : RowSpace d} {b s} (ch : WordChange W Z b s) (x y : Cube d) (i : Fin 3) :
    x+y∈axes W i ↔ b x+b y∈axes Z (dualColour (s x) i) := by
  let j := dualColour (s x) i
  constructor
  · intro hx
    have src := (same_value_iff W x i y i).mpr ⟨rfl,hx⟩
    exact ((same_value_iff ..).mp ((same_value_transport ch _ _ _ _).mp src)).2
  · intro hy
    let k := (dualColour (s y)).symm j
    have dst : SameValue Z (b x) j (b y) (dualColour (s y) k) :=
      (same_value_iff ..).mpr ⟨((dualColour (s y)).apply_symm_apply j).symm,hy⟩
    exact ((same_value_iff ..).mp ((same_value_transport ch x i y k).mpr dst)).2

def axisSpan (W : RowSpace d) := axes W 0⊔(axes W 1⊔axes W 2)
def Adjacent (W : RowSpace d) (x y : Cube d) := ∃ i,x+y∈axes W i
private theorem axis_le_span (W : RowSpace d) (i : Fin 3) : axes W i≤axisSpan W := by
  fin_cases i
  · exact le_sup_left
  · exact le_sup_left.trans le_sup_right
  · exact le_sup_right.trans le_sup_right

private theorem cancel_sites (x y z : Cube d) : (x+y)+(y+z)=x+z := by
  funext i
  change (x i+y i)+(y i+z i)=x i+z i
  rw [add_assoc,←add_assoc (y i),CharTwo.add_self_eq_zero,zero_add]

theorem three_steps (W : RowSpace d) (x y : Cube d) :
    x+y∈axisSpan W ↔ ∃ p q,Adjacent W x p ∧ Adjacent W p q ∧ Adjacent W q y := by
  constructor
  · intro h
    obtain ⟨a,ha,v,hv,eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hv
    let p := x+a
    let q := p+b
    have double (v : Cube d) : v+v=0 := by funext i;exact CharTwo.add_self_eq_zero (v i)
    have xp : x+p=a := by change x+(x+a)=a;rw [←add_assoc,double,zero_add]
    have pq : p+q=b := by change p+(p+b)=b;rw [←add_assoc,double,zero_add]
    have qy : q+y=c := by
      have e : a+(b+c)=x+y := eq
      calc q+y = (a+b)+(x+y) := by dsimp only [q,p]; ac_rfl
           _ = ((a+a)+(b+b))+c := by rw [←e];ac_rfl
           _ = c := by rw [double,double,zero_add,zero_add]
    exact ⟨p,q,⟨0,xp ▸ ha⟩,⟨1,pq ▸ hb⟩,⟨2,qy ▸ hc⟩⟩
  · rintro ⟨p,q,⟨i,h⟩,⟨j,k⟩,⟨l,m⟩⟩
    have a := (axisSpan W).add_mem ((axis_le_span W i) h) ((axis_le_span W j) k)
    rw [cancel_sites] at a
    simpa only [cancel_sites] using (axisSpan W).add_mem a ((axis_le_span W l) m)

theorem span_transport {W Z : RowSpace d} {b s} (ch : WordChange W Z b s) (x y : Cube d) :
    x+y∈axisSpan W ↔ b x+b y∈axisSpan Z := by
  have adj (x y : Cube d) : Adjacent W x y ↔ Adjacent Z (b x) (b y) := by
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,(coset_transport ch x y i).mp h⟩
    · rintro ⟨j,h⟩
      obtain ⟨i,rfl⟩ := (dualColour (s x)).surjective j
      exact ⟨_,(coset_transport ch x y i).mpr h⟩
  rw [three_steps,three_steps]
  constructor
  · rintro ⟨p,q,h,k,l⟩
    exact ⟨b p,b q,(adj _ _).mp h,(adj _ _).mp k,(adj _ _).mp l⟩
  · rintro ⟨p,q,h,k,l⟩
    obtain ⟨p,rfl⟩ := b.surjective p
    obtain ⟨q,rfl⟩ := b.surjective q
    exact ⟨p,q,(adj _ _).mpr h,(adj _ _).mpr k,(adj _ _).mpr l⟩

theorem same_dimension_of_cosets (U V : AxisSpace d) (b : Perm (Cube d)) (x : Cube d)
    (h : ∀ y, x+y∈U ↔ b x+b y∈V) : dim U=dim V := by
  let e : At U.mkQ (U.mkQ x) ≃ At V.mkQ (V.mkQ (b x)) := b.subtypeEquiv fun y =>
    (coset_iff U x y).trans ((h y).trans (coset_iff V (b x) (b y)).symm)
  have a := Nat.card_congr (((quotientFibre U _).trans e).trans (quotientFibre V _).symm)
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=V),Nat.card_zmod] at a
  exact Nat.pow_right_injective (by decide : 2≤2) a

theorem intrinsic_profile {W Z : RowSpace d} {e : Perm (Point d)} (h : Conjugates e (rowFields W) (rowFields Z)) :
    (∃ r : Colour,∀ i,dim (axes W i)=dim (axes Z (r i))) ∧ dim (axisSpan W)=dim (axisSpan Z) := by
  obtain ⟨b,s,ch⟩ := row_conjugator h
  exact ⟨⟨dualColour (s 0),fun i => same_dimension_of_cosets _ _ b 0 fun y =>
    coset_transport ch 0 y i⟩,same_dimension_of_cosets _ _ b 0 (span_transport ch 0)⟩

#print axioms coset_transport
#print axioms three_steps
#print axioms intrinsic_profile
end
end Erdos722.MotionNormalizer
