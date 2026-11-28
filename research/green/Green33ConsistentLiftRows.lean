import Green33FourLabelParity
import Green33BinaryCarry
import Green33ApproximateCovers

/-! A quotient certificate for simultaneous coverage on specified two-sheet rows. -/
open Finset Green33ApproximateCovers
open scoped Pointwise BigOperators
namespace Green33TwoSheetTrades
variable {m : ℕ+}

def legal (r : FourLabels (ZMod m)) (B : Finset (ZMod m)) (c : ZMod m) : Prop :=
  r.a∈B ∧ r.b∈B ∧ r.d∈B ∧ r.e∈B ∧ r.a≠r.b ∧ r.d≠r.e ∧ r.a+r.b=c ∧ r.d+r.e=c

def target (r : FourLabels (ZMod m)) : ZMod 2 := 1+carry r.a r.b+carry r.d r.e

/-- A table of two strict pairs per requested row. A subfamily with
even incidence at every label must have total carry target zero. -/
def consistentRows (B S : Finset (ZMod m)) : Prop :=
  ∃ r : S → FourLabels (ZMod m), (∀ c, legal (r c) B c) ∧
    ∀ D : Finset S, (∑ i ∈ D,(r i).incidence)=0 → (∑ i ∈ D,target (r i))=0

noncomputable def liftOne (f : ZMod m → ZMod 2) (x : ZMod m) := pack x (f x)

theorem lift_injective (f : ZMod m → ZMod 2) : Function.Injective (liftOne f) :=
  fun _ _ eq => by simpa only [liftOne,pack_right] using congrArg (proj m) eq

def completeRows (A : Finset (Upstairs m)) : Finset (ZMod m) :=
  ((strictSums A)ᶜ.image (proj m))ᶜ

theorem mem_complete (A : Finset (Upstairs m)) (c : ZMod m) :
    c∈completeRows A ↔ ∀ t : ZMod 2, pack c t∈strictSums A := by
  constructor
  · intro h t
    by_contra miss
    exact (mem_compl.mp h) (mem_image.mpr ⟨_,mem_compl.mpr miss,pack_right ..⟩)
  · intro all
    apply mem_compl.mpr
    rintro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨t,ht⟩ := pack_surjective y
    exact (mem_compl.mp hy) (ht ▸ all t)

theorem different_iff (r : FourLabels (ZMod m)) (f : ZMod m → ZMod 2) (same : r.a+r.b=r.d+r.e) :
    liftOne f r.a+liftOne f r.b≠liftOne f r.d+liftOne f r.e ↔ r.read f=target r := by
  simp only [liftOne,pack_sum,same,(pack_injective _).ne_iff,FourLabels.read,target]
  exact (show ∀ a b d e x y : ZMod 2, a+b+x≠d+e+y ↔ a+b+d+e=1+x+y from by decide) _ _ _ _ _ _

private theorem strict_pair (f : ZMod m → ZMod 2) (B : Finset (ZMod m)) (c : ZMod m) (t : ZMod 2)
    (hit : pack c t∈strictSums (B.image (liftOne f))) :
    ∃ a∈B, ∃ b∈B, a≠b ∧ a+b=c ∧ liftOne f a+liftOne f b=pack c t := by
  obtain ⟨_,hu,_,hv,ne,eq⟩ := mem_strictSums.mp hit
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  refine ⟨a,ha,b,hb,fun h => ne (congrArg _ h),?_,eq⟩
  simpa only [map_add,liftOne,pack_right] using congrArg (proj m) eq

/-- A single assignment works on all certified rows, and every set
of complete rows of any lift gives a consistent table of pairs. -/
theorem certificate_iff_lift (B S : Finset (ZMod m)) :
    consistentRows B S ↔ ∃ f : ZMod m → ZMod 2, S ⊆ completeRows (B.image (liftOne f)) := by
  classical
  constructor
  · rintro ⟨r,ok,parity⟩
    obtain ⟨f,sol⟩ := (parity_alternative r (fun i => target (r i))).mpr parity
    refine ⟨f,?_⟩
    intro c hc
    let i : S := ⟨c,hc⟩
    obtain ⟨ha,hb,hd,he,ab,de,eq₁,eq₂⟩ := ok i
    have ne := (different_iff (r i) f (eq₁.trans eq₂.symm)).mpr (sol i)
    let l := liftOne f
    have hits (a b : ZMod m) (x : a∈B) (y : b∈B) (diff : a≠b) :
        l a+l b∈strictSums (B.image l) :=
      mem_strictSums.mpr ⟨_,mem_image_of_mem _ x,_,mem_image_of_mem _ y,(lift_injective f).ne diff,rfl⟩
    have h₁ := hits _ _ ha hb ab
    have h₂ := hits _ _ hd he de
    simp only [l,liftOne,pack_sum,eq₁,eq₂] at ne h₁ h₂
    apply (mem_complete _ c).mpr
    intro t
    have two : ∀ a b t : ZMod 2, a≠b → t=a ∨ t=b := by decide
    rcases two _ _ t (fun e => ne (congrArg (pack c) e)) with h|h
    · exact h ▸ h₁
    · exact h ▸ h₂
  · rintro ⟨f,sub⟩
    have get (i : S) (t : ZMod 2) := strict_pair f B i t ((mem_complete _ _).mp (sub i.property) t)
    choose a ha b hb diff row rep using get
    let r (i : S) : FourLabels (ZMod m) := ⟨a i 0,b i 0,a i 1,b i 1⟩
    refine ⟨r,fun i => ⟨ha i 0,hb i 0,ha i 1,hb i 1,diff i 0,diff i 1,row i 0,row i 1⟩,?_⟩
    apply (parity_alternative r (fun i => target (r i))).mp
    refine ⟨f,fun i => (different_iff _ _ ((row i 0).trans (row i 1).symm)).mp ?_⟩
    dsimp only [r]
    rw [rep,rep]
    exact (pack_injective _).ne zero_ne_one
#print axioms mem_complete
#print axioms different_iff
#print axioms certificate_iff_lift
end Green33TwoSheetTrades
