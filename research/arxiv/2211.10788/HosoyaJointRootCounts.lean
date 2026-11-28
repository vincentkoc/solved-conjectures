import HosoyaIndependentRootSigns
import HosoyaCubicExclusionDensity

/-! The cubic and quadratic fixed-root tests in the combined splitting field. -/
namespace Arxiv.«2211.10788».JointExclusion
open Polynomial CubicFields CubicDensity Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw
open Erdos478.RootMoments Finset Filter Topology


def quadraticObstruction (p : ℕ) : Prop :=
  IsSquare (-1 : ZMod p) ∧ ¬IsSquare (11 : ZMod p)

private noncomputable def quadratic (d : ℤ) : ℤ[X] := X^2 - C d

private noncomputable def family : Bool × Bool → ℤ[X]
  | (false,false) => sourceCubic ℤ
  | (false,true) => scaledTarget ℤ
  | (true,false) => quadratic (-1)
  | (true,true) => quadratic 11

private theorem quadratic_root {K : Type*} [CommRing K] (d : ℤ) (x : K) :
    ((quadratic d).map (Int.castRingHom K)).IsRoot x ↔ x^2=(d:K) := by
  simp [quadratic,IsRoot.def,sub_eq_zero]

private theorem mapped_root {K : Type*} [Field K] [Algebra ℚ K] (P : ℤ[X]) (mon : P.Monic) (x : K) :
    x ∈ (P.map (Int.castRingHom ℚ)).rootSet K ↔ (P.map (Int.castRingHom K)).IsRoot x := by
  rw [(mon.map _).mem_rootSet, IsRoot.def,←eval_map_algebraMap,Polynomial.map_map]
  rw [Subsingleton.elim ((algebraMap ℚ K).comp (Int.castRingHom ℚ)) (Int.castRingHom K)]

private theorem fixed_pos {K : Type*} [Field K] [Algebra ℚ K] (P : ℤ[X]) (mon : P.Monic)
    (g : K ≃ₐ[ℚ] K) :
    0 < fixed K P g ↔ ∃ x : K, (P.map (Int.castRingHom K)).IsRoot x ∧ g x=x := by
  change 0 < Nat.card (MulAction.fixedBy (rootType K P) g) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨⟨x,hx⟩,hg⟩⟩,_⟩
    exact ⟨x,(mapped_root P mon x).mp hx,congrArg Subtype.val (MulAction.mem_fixedBy.mp hg)⟩
  · rintro ⟨x,hx,hg⟩
    exact ⟨⟨⟨⟨x,(mapped_root P mon x).mpr hx⟩,MulAction.mem_fixedBy.mpr (Subtype.ext hg)⟩⟩,inferInstance⟩

private theorem has_signed_root {K : Type*} [Field K] [Algebra ℚ K] (d : ℤ) (u : K)
    (hu : u^2=(d:K)) (g : K ≃ₐ[ℚ] K) :
    0 < fixed K (quadratic d) g ↔ g u=u := by
  have mon : (quadratic d).Monic := by unfold quadratic; monicity!
  rw [fixed_pos _ mon]
  constructor
  · rintro ⟨x,hx,fx⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (((quadratic_root d x).mp hx).trans hu.symm) with h|h
    · simpa [h] using fx
    · simpa [h] using fx
  · exact fun h => ⟨u,(quadratic_root ..).mpr hu,h⟩

private theorem fixed_from_base (P : JointField[X]) (mon : P.Monic) (spl : P.Splits) (s : Signs) :
    (∃ x : Combined, (P.map (algebraMap JointField Combined)).IsRoot x ∧ liftSigns s x=x) ↔
    ∃ x : JointField, P.IsRoot x ∧ s.1.1 x=x := by
  classical
  let i := algebraMap JointField Combined
  have hm : P.map i ≠ 0 := (mon.map _).ne_zero
  constructor
  · rintro ⟨x,hx,fx⟩
    have hr := (mem_roots hm).mpr hx
    rw [spl.roots_map_of_injective i.injective,Multiset.mem_map] at hr
    obtain ⟨z,hz,rfl⟩ := hr
    exact ⟨z,isRoot_of_mem_roots hz,i.injective ((map_base s z).symm.trans fx)⟩
  · rintro ⟨z,hz,fx⟩
    exact ⟨i z,((mem_roots hm).mp (by rw [spl.roots_map_of_injective i.injective,Multiset.mem_map]
                                      exact ⟨z,(mem_roots mon.ne_zero).mpr hz,rfl⟩)),
      (map_base s z).trans (congrArg i fx)⟩

private def cubicEvent (g : Aut JointField) : Prop :=
  (∃ x, (sourceCubic JointField).IsRoot x ∧ g x=x) ∧
    (∀ x, (scaledTarget JointField).IsRoot x → g x≠x)

private lemma source_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (sourceCubic R).map f = sourceCubic S := by simp [sourceCubic,Polynomial.map_ofNat]

private lemma target_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (scaledTarget R).map f = scaledTarget S := by simp [scaledTarget,Polynomial.map_ofNat]

set_option maxHeartbeats 1000000 in
private lemma positive_cubic (s : Signs) :
    (0 < fixed Combined (family (false,false)) (liftSigns s) ∧
      fixed Combined (family (false,true)) (liftSigns s)=0) ↔ cubicEvent s.1.1 := by
  rw [show fixed Combined (family (false,true)) (liftSigns s)=0 ↔
    ¬0<fixed Combined (family (false,true)) (liftSigns s) by omega]
  have ma : (sourceCubic ℤ).Monic := by unfold sourceCubic; monicity!
  have mb : (scaledTarget ℤ).Monic := by unfold scaledTarget; monicity!
  have ma' : (sourceCubic JointField).Monic := by
    rw [←source_map (Int.castRingHom JointField)]
    exact ma.map _
  have mb' : (scaledTarget JointField).Monic := by
    rw [←target_map (Int.castRingHom JointField)]
    exact mb.map _
  have a := fixed_from_base (sourceCubic JointField) ma' source_split s
  have b := fixed_from_base (scaledTarget JointField) mb' target_split s
  rw [source_map] at a
  rw [target_map] at b
  simp only [family,fixed_pos _ ma,fixed_pos _ mb,source_map,target_map,a,b,cubicEvent,not_exists,not_and]

private lemma positive_quadratic (s : Signs) :
    (0 < fixed Combined (family (true,false)) (liftSigns s) ∧
      fixed Combined (family (true,true)) (liftSigns s)=0) ↔ s.1.2=true ∧ s.2=false := by
  rw [show fixed Combined (family (true,true)) (liftSigns s)=0 ↔
    ¬0<fixed Combined (family (true,true)) (liftSigns s) by omega]
  simp only [family,has_signed_root (-1) imaginaryRoot (by simpa using imaginary_sq),
    has_signed_root 11 elevenRoot (by simpa using eleven_sq),fixes_imaginary,fixes_eleven]
  cases s.2 <;> simp

private theorem prime_positive {p : ℕ} (hp : p.Prime) (f : ℤ[X]) :
    0 < primeRoots f p ↔ ∃ x : ZMod p, (f.map (Int.castRingHom (ZMod p))).IsRoot x := by
  let : NeZero p := ⟨hp.ne_zero⟩
  change 0 < Nat.card (RootPairs.solutions f (ZMod p)) ↔ _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,h⟩⟩,_⟩
    exact ⟨x,by simpa [IsRoot,eval_map] using h⟩
  · rintro ⟨x,h⟩
    exact ⟨⟨⟨x,by simpa [IsRoot,eval_map] using h⟩⟩,inferInstance⟩


private theorem prime_square {p : ℕ} (hp : p.Prime) (d : ℤ) :
    0 < primeRoots (quadratic d) p ↔ IsSquare (d:ZMod p) := by
  rw [prime_positive hp]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,by simpa only [pow_two] using ((quadratic_root (K:=ZMod p) d u).mp hu).symm⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,(quadratic_root (K:=ZMod p) d u).mpr (by simpa only [pow_two] using hu.symm)⟩

private theorem local_tests {p : ℕ} [hp : Fact p.Prime] (h : p≠11) :
    ((0<primeRoots (family (false,false)) p ∧ primeRoots (family (false,true)) p=0) ↔
       DicksonDivisors.cubicObstruction p) ∧
    ((0<primeRoots (family (true,false)) p ∧ primeRoots (family (true,true)) p=0) ↔
       quadraticObstruction p) := by
  constructor
  · rw [show primeRoots (family (false,true)) p=0 ↔ ¬0<primeRoots (family (false,true)) p by omega,
      prime_positive hp.out,prime_positive hp.out,CubicFields.cubic_obstruction_iff h]
    simp [family,sourceCubic,scaledTarget,Polynomial.map_ofNat]
  · rw [show primeRoots (family (true,true)) p=0 ↔ ¬0<primeRoots (family (true,true)) p by omega]
    simp [family,prime_square hp.out,quadraticObstruction]

private theorem good_quadratic (d : ℤ) (hd : d≠0) (u : Combined) (hu : u^2=(d:Combined)) :
    Good (quadratic d) ∧ ((quadratic d).map (Int.castRingHom Combined)).Splits := by
  have mon : (quadratic d).Monic := by unfold quadratic; monicity!
  have dg : (quadratic d).natDegree=2 := by unfold quadratic; compute_degree!
  have sep := Polynomial.separable_X_pow_sub_C (n:=2) (d:ℚ) (by norm_num) (by exact_mod_cast hd)
  refine ⟨⟨mon, by omega, by simpa [quadratic] using sep⟩,?_⟩
  have fact : (quadratic d).map (Int.castRingHom Combined) = (X-C u)*(X-C (-u)) := by
    simp only [quadratic,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
    change X^2-C (d:Combined) = _
    rw [←hu,map_pow,map_neg]
    ring
  rw [fact]
  exact (Splits.X_sub_C u).mul (Splits.X_sub_C (-u))

private lemma good_family (i : Bool × Bool) :
    Good (family i) ∧ ((family i).map (Int.castRingHom Combined)).Splits := by
  rcases i with ⟨_|_,_|_⟩
  · have d : (sourceCubic ℤ).natDegree=3 := by unfold sourceCubic; compute_degree!
    have sp := source_split.map (algebraMap JointField Combined)
    exact ⟨⟨by change (sourceCubic ℤ).Monic; unfold sourceCubic;monicity!, by change 0<(sourceCubic ℤ).natDegree; omega,
      by simpa [family,sourceCubic,Polynomial.map_ofNat] using rational_separable.1⟩,
      by simpa [family,sourceCubic,Polynomial.map_ofNat] using sp⟩
  · have d : (scaledTarget ℤ).natDegree=3 := by unfold scaledTarget; compute_degree!
    have sp := target_split.map (algebraMap JointField Combined)
    exact ⟨⟨by change (scaledTarget ℤ).Monic; unfold scaledTarget;monicity!, by change 0<(scaledTarget ℤ).natDegree; omega,
      by simpa [family,scaledTarget,Polynomial.map_ofNat] using rational_separable.2⟩,
      by simpa [family,scaledTarget,Polynomial.map_ofNat] using sp⟩
  · exact good_quadratic (-1) (by decide) imaginaryRoot (by simpa using imaginary_sq)
  · exact good_quadratic 11 (by decide) elevenRoot (by simpa using eleven_sq)


noncomputable def table (v : Bool → Bool → ℝ) : ℝ :=
  (v true true + 3*v true false + 8*v false true + 24*v false false)/36

private noncomputable def observable (v : Bool → Bool → ℝ) (w : Bool × Bool → ℕ) : ℝ :=
  v (decide (0<w (false,false) ∧ w (false,true)=0)) (decide (0<w (true,false) ∧ w (true,true)=0))

open scoped Classical in
noncomputable def primeStatistic (v : Bool → Bool → ℝ) (p : ℕ) : ℝ :=
  v (decide (DicksonDivisors.cubicObstruction p)) (decide (quadraticObstruction p))

open scoped Classical in
private theorem weighted_sum {G : Type*} [Fintype G] (P : G → Prop) (v : Bool → ℝ) :
    (∑ g : G, v (decide (P g))) =
      (Nat.card G : ℝ)*v false + (Nat.card {g : G // P g}:ℝ)*(v true-v false) := by
  classical
  have eq (g : G) : v (decide (P g)) = v false + (if P g then v true-v false else 0) := by
    by_cases h : P g <;> simp [h]
  simp_rw [eq]
  rw [sum_add_distrib,←sum_filter,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp [Fintype.card_subtype]
  ring

private theorem joint_group_mean [Fintype (Aut Combined)] (v : Bool → Bool → ℝ) :
    uniform (Aut Combined) (fun g => observable v (fun i => fixed Combined (family i) g)) = table v := by
  classical
  let e := Equiv.ofBijective liftSigns liftSigns_bijective
  let _ : Fintype (Aut JointField) := Fintype.ofFinite _
  let H := fun g => observable v (fun i => fixed Combined (family i) g)
  change (∑ g : Aut Combined, H g) / Fintype.card (Aut Combined) = _
  rw [←e.sum_comp H,←Nat.card_eq_fintype_card,
    ←Nat.card_congr e, Nat.card_prod,Nat.card_prod,field_group_card]
  have step (s : Signs) : H (e s) =
      v (decide (cubicEvent s.1.1)) (decide (s.1.2=true ∧ s.2=false)) := by
    change observable v (fun i => fixed Combined (family i) (liftSigns s)) = _
    simp only [observable,positive_cubic,positive_quadratic]
  simp_rw [step]
  let u (b : Bool) := v b true + 3*v b false
  have combine : (∑ s : Signs, v (decide (cubicEvent s.1.1)) (decide (s.1.2=true ∧ s.2=false))) =
      ∑ g : Aut JointField, u (decide (cubicEvent g)) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro g _
    simp [u]
    ring
  have card : Nat.card {g // cubicEvent g} = 2 := fixed_event_card
  rw [combine,weighted_sum cubicEvent u,field_group_card,card]
  norm_num [Nat.card_eq_fintype_card,u,table]
  ring

theorem joint_mean (A : PrimeAverage) (v : Bool → Bool → ℝ) :
    Tendsto (fun X => A.avg X (primeStatistic v)) atTop (𝓝 (table v)) := by
  classical
  let : IsGalois ℚ Combined := combined_galois
  have h := observable_mean A family Combined good_family (observable v)
  rw [joint_group_mean] at h
  apply mean_of_change A (b:=fun p => observable v (fun i => primeRoots (family i) p)) 11 _ h
  intro p hp pr
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨a,b⟩ := local_tests (p:=p) (by omega)
  simp only [primeStatistic,observable,a,b]

#print axioms joint_mean

end Arxiv.«2211.10788».JointExclusion
