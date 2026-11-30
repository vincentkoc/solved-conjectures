import Green39MatchedGapAvoidance
import Green39CyclicPunctureFrequency

/-! # A finite bound for covering a cyclic group with a multiply punctured template -/

open Finset Green39CompositionPolyaStep Green39MatchedGapAvoidance Green39SliceExtensions
open Green39DirectedGapMarks Green39TranslationRooting Green39CyclicGapLaw Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39PackingRootedTransfer

private theorem translated {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (z : ZMod p)
    (A : Finset (ZMod p)) (cover : A+T=univ) : shift z A+T=univ := by
  apply eq_univ_of_forall
  intro x
  have atx : x-z ∈ A+T := cover ▸ mem_univ _
  obtain ⟨a,ha,t,ht,eq⟩ := mem_add.mp atx
  exact mem_add.mpr ⟨a+z,mem_image.mpr ⟨a,ha,rfl⟩,t,ht,by linear_combination eq⟩

/-- Transfer any necessary condition on the rooted spacing vector to the unrooted slice. -/
theorem transfer {p k : ℕ} [NeZero p] (kp : 0<k) (fit : k≤p) (T : Finset (ZMod p))
    (P : (Fin k →₀ ℕ) → Prop)
    (necessary : ∀ A : {A : Finset (ZMod p) // A.card=k ∧ 0∈A},
      A.1+T=univ → P (coordinates fit A).1) :
    chance (fun A : Finset (ZMod p) => A+T=univ) k ≤
      (((layer (Fin k) (p-k)).filter P).card:ℝ)/(layer (Fin k) (p-k)).card := by
  classical
  let R := good (fun A : Finset (ZMod p) => A+T=univ ∧ 0∈A) k
  let S := (layer (Fin k) (p-k)).filter P
  let root (A : R) : {A : Finset (ZMod p) // A.card=k ∧ 0∈A} :=
    ⟨A.1,(mem_good.mp A.2).1,(mem_good.mp A.2).2.2⟩
  let read (A : R) : S := ⟨(coordinates fit (root A)).1,mem_filter.mpr
    ⟨(coordinates fit (root A)).2,necessary (root A) (mem_good.mp A.2).2.1⟩⟩
  have inj : Function.Injective read := by
    intro x y eq
    have coords := congrArg (fun z : S => z.1) eq
    have e : coordinates fit (root x)=coordinates fit (root y) := Subtype.ext coords
    have samples := congrArg (fun z : {A : Finset (ZMod p) // A.card=k ∧ 0∈A} => z.1)
      ((coordinates fit).injective e)
    exact Subtype.ext samples
  have card : R.card ≤ S.card := card_le_card_of_injective inj
  have count := root_count (fun A : Finset (ZMod p) => A+T=univ) k (translated T)
  rw [ZMod.card] at count
  change _=p*R.card at count
  have pop := Green39CyclicPunctureFrequency.population kp fit
  change p.choose k * k = p*(layer (Fin k) (p-k)).card at pop
  have : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  rw [chance,ZMod.card,div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos fit)
    (by exact_mod_cast pos (I:=Fin k) (p-k))]
  suffices cross : (good (fun A : Finset (ZMod p) => A+T=univ) k).card*(layer (Fin k) (p-k)).card ≤ S.card*p.choose k by
    exact_mod_cast cross
  apply (Nat.mul_le_mul_right_iff kp).mp
  calc
    _ = (p*R.card)*(layer (Fin k) (p-k)).card := by rw [←count]; ring
    _ ≤ (p*S.card)*(layer (Fin k) (p-k)).card := by gcongr
    _ = S.card*(p.choose k*k) := by rw [pop]; ring
    _ = _ := by ring

/-- Each deleted site supplies an obstruction regardless of which additional sites remain. -/
theorem cover_upper {p k m d s : ℕ} [NeZero p] (kp : 0<k) (fit : k≤p)
    (small : m<p) (room : 2*m≤p-k) (T : Finset (ZMod p)) (b : ℕ → ℕ)
    (subset : T ⊆ progression 1 m) (order : Monotone b) (inside : b d < m)
    (holes : ∀ l≤d, (b l : ZMod p)∉T) (gaps : ∀ l<d,s≤b (l+1)-b l) :
    chance (fun A : Finset (ZMod p) => A+T=univ) k ≤ oneBound k (p-k) m d s ^ (k/2) := by
  classical
  let P := fun f : Fin k →₀ ℕ => ∀ i : Fin (k/2), ¬active m b (d+1) i f
  let _ : DecidablePred P := fun f => Classical.propDecidable (P f)
  have necessary (A : {A : Finset (ZMod p) // A.card=k ∧ 0∈A}) (cover : A.1+T=univ) :
      P (coordinates fit A).1 := by
    rintro i ⟨l,hl,left,right⟩
    have ld := Nat.le_of_lt_succ hl
    have bad := (reads fit A ((order ld).trans_lt inside) small).mpr
      ⟨first i,Or.inr ⟨left,by simpa only [next] using right⟩⟩
    apply bad
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ A.1+T := cover ▸ mem_univ _
    obtain ⟨a,ha,t,ht,e⟩ := mem_add.mp hx
    refine mem_add.mpr ⟨a,ha,t,mem_erase.mpr ⟨?_,subset ht⟩,e⟩
    exact fun eq => holes l ld (eq ▸ ht)
  have bound := transfer kp fit T P necessary
  refine bound.trans (le_of_eq ?_ |>.trans (upper kp room b order inside gaps))
  unfold mean
  congr 1
  have prod (f : Fin k →₀ ℕ) : (∏ i : Fin (k/2),safe m b (d+1) i f) =
      if P f then (1:ℝ) else 0 := by
    by_cases allsafe : P f
    · rw [if_pos allsafe]
      apply prod_eq_one
      exact fun i _ => if_neg (allsafe i)
    · rw [if_neg allsafe]
      change ¬∀ i, ¬active m b (d+1) i f at allsafe
      push Not at allsafe
      obtain ⟨i,hi⟩ := allsafe
      apply prod_eq_zero (mem_univ i)
      exact if_pos hi
  simp_rw [prod]
  simp

#print axioms transfer
#print axioms cover_upper

end Green39PackingRootedTransfer
