import HosoyaAffineValuationPeriods

/-! Prescribed blocks of highly composite values on arbitrary affine samples
from either Hosoya diagonal. All witnesses retain their exact odd valuations. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra
open Finset HosoyaSquareClasses HosoyaCharacterWindows
open scoped Classical

def Refines (a d b e : ℕ) := ∀ t : ℕ, ∃ j : ℕ, b+e*t=a+d*j

def Persistent (T : Finset AffineSite) (u : AffineSite) (p a d : ℕ) :=
  ∃ e : ℕ, Odd e ∧ ∀ t,(u.value (a+d*t)).factorization p=e ∧
    ∀ v∈T,v≠u → ¬p∣v.value (a+d*t)

private theorem persistent_refine {T : Finset AffineSite} {u : AffineSite} {p a d b f : ℕ}
    (hr : Refines a d b f) (h : Persistent T u p a d) : Persistent T u p b f := by
  obtain ⟨e,odd,he⟩ := h
  refine ⟨e,odd,fun t => ?_⟩
  obtain ⟨j,hj⟩ := hr t
  rw [hj]; exact he j

private theorem first_layer (T : Finset AffineSite) (steps : ∀ v∈T,0<v.step)
    (B a d : ℕ) (hd : 0<d) :
    ∃ b E,0<E ∧ Refines a d b E ∧ ∃ q : AffineSite→ℕ,
      ∀ u∈T,(q u).Prime ∧ B<q u ∧ Persistent T u (q u) b E := by
  classical
  obtain ⟨j,good⟩ := good_in_class T steps a d B.factorial hd B.factorial_pos
  let b := a+d*j
  let q (u : AffineSite) := if h : u∈T then (good u h).choose else 2
  have choice (u : AffineSite) (hu : u∈T) : (q u).Prime ∧ B<q u ∧
      Odd ((u.value b).factorization (q u)) ∧ ∀ v∈T,v≠u → ¬q u∣v.value b := by
    simp only [q,dif_pos hu]
    obtain ⟨pr,_,away,odd,other⟩ := (good u hu).choose_spec
    exact ⟨pr,lt_of_not_ge (fun le => away (Nat.dvd_factorial pr.pos le)),odd,other⟩
  let P := T.image q
  have prime (p : ℕ) (h : p∈P) : p.Prime := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h;exact (choice v hv).1
  obtain ⟨e,ep,fix⟩ := freeze_valuations T P prime b
  refine ⟨b,d*e,Nat.mul_pos hd ep,fun t => ⟨j+e*t,by dsimp [b];ring⟩,q,?_⟩
  intro u hu
  obtain ⟨pr,big,odd,other⟩ := choice u hu
  have fix' (t : ℕ) (v : AffineSite) (hv : v∈T) :
      (v.value (b+d*e*t)).factorization (q u)=(v.value b).factorization (q u) := by
    rw [show d*e*t=e*(d*t) by ring]
    exact fix (d*t) v hv _ (mem_image_of_mem q hu)
  refine ⟨pr,big,_,odd,fun t => ⟨fix' t u hu,?_⟩⟩
  intro v hv ne h
  have val := pr.factorization_pos_of_dvd (pos_value _ _).ne' h
  change 0 < (v.value (b+d*e*t)).factorization (q u) at val
  rw [fix' t v hv,Nat.factorization_eq_zero_of_not_dvd (other v hv ne)] at val
  omega

/-- In every starting progression a subprogression forces k fixed private
large primes, each of fixed odd valuation, at every chosen affine site. -/
theorem persistent_factors (T : Finset AffineSite) (steps : ∀ v∈T,0<v.step) (k B a d : ℕ)
    (hd : 0<d) : ∃ b E,0<E ∧ Refines a d b E ∧
      ∀ u∈T, ∃ P : Finset ℕ,P.card=k ∧ ∀ p∈P,p.Prime ∧ B<p ∧ Persistent T u p b E := by
  classical
  induction k generalizing B a d with
  | zero =>
    exact ⟨a,d,hd,fun t => ⟨t,rfl⟩,fun _ _ => ⟨∅,rfl,by simp⟩⟩
  | succ k ih =>
    obtain ⟨b,E,ep,sub,q,new⟩ := first_layer T steps B a d hd
    let C := B+T.sup q
    obtain ⟨w,f,fp,deeper,tail⟩ := ih C b E ep
    refine ⟨w,f,fp,fun t => ?_,fun u hu => ?_⟩
    · obtain ⟨j,hj⟩ := deeper t
      obtain ⟨i,hi⟩ := sub j
      exact ⟨i,hj.trans hi⟩
    · obtain ⟨P,hcard,hP⟩ := tail u hu
      obtain ⟨pr,big,per⟩ := new u hu
      have below : q u≤C := by have := le_sup (f:=q) hu;dsimp [C];omega
      have absent : q u∉P := fun h => (not_lt_of_ge below) (hP _ h).2.1
      refine ⟨insert (q u) P,by rw [card_insert_of_notMem absent,hcard],?_⟩
      intro p hp
      rcases mem_insert.mp hp with rfl | old
      · exact ⟨pr,big,persistent_refine deeper per⟩
      · obtain ⟨h,greater,fixed⟩ := hP p old
        exact ⟨h,lt_of_le_of_lt (Nat.le_add_right B _) greater,fixed⟩

#print axioms persistent_factors
end Arxiv.«2211.10788».HosoyaAffineAlgebra
