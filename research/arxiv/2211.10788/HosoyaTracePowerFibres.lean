import HosoyaPrimeFieldTraceLifts
import HosoyaCyclicPowerFibres

/-! Trace identifies a power fibre in one finite torus with its Dickson roots. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open DicksonDivisors DicksonDivisors.PrimeFieldTrace

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [CharP K p]
variable {b : Bool}

omit [Algebra (ZMod p) K] [CharP K p] in
private theorem oriented (v : rootsOfUnity (torusSize p b) K) :
    v.val.val^p=orient b v.val.val :=
  (in_torus hp.out.pos b v.val.ne_zero).mp ((mem_rootsOfUnity' _ _).mp v.property)

noncomputable def fieldTrace (v : rootsOfUnity (torusSize p b) K) : ZMod p :=
  Classical.choose (descend_trace (oriented v))

theorem map_fieldTrace (v : rootsOfUnity (torusSize p b) K) :
    algebraMap (ZMod p) K (fieldTrace v)=tr v.val.val :=
  Classical.choose_spec (descend_trace (oriented v))

private theorem lift_matching [IsAlgClosed K] {v : K} (vn : v≠0) (asym : v≠v⁻¹)
    (hv : v^p=orient b v) {n : ℕ} {x : ZMod p} (hit : algebraMap (ZMod p) K (D n x)=tr v) :
    ∃ z : rootsOfUnity (torusSize p b) K, fieldTrace z=x ∧ z.val.val^n=v := by
  let f := algebraMap (ZMod p) K
  obtain ⟨d,dn,trace⟩ := lift_trace (f x)
  have powtrace : tr (d^n)=tr v := by
    change d^n+(d^n)⁻¹=tr v
    rw [←D_lift dn,trace,←map_D];exact hit
  obtain ⟨w,wn,wh,wp⟩ : ∃ w : K,w≠0 ∧ tr w=f x ∧ w^n=v := by
    rcases (same_trace (pow_ne_zero _ dn) vn).mp powtrace with eq|eq
    · exact ⟨d,dn,trace,eq⟩
    · exact ⟨d⁻¹,inv_ne_zero dn,by simpa [tr,add_comm] using trace,by simp [inv_pow,eq]⟩
  have matchF : w^p=orient b w := by
    rcases trace_orientation wn wh with e|e
    · cases b with
      | false => exact e
      | true => exact (asym (opposite true n hv e (Or.inl wp))).elim
    · cases b with
      | true => exact e
      | false => exact (asym (opposite false n hv e (Or.inl wp))).elim
  let z : rootsOfUnity (torusSize p b) K := ⟨Units.mk0 w wn,
    (mem_rootsOfUnity' _ _).mpr ((in_torus hp.out.pos b wn).mpr matchF)⟩
  refine ⟨z,f.injective ((map_fieldTrace z).trans wh),wp⟩

theorem trace_fibre_card [IsAlgClosed K] (n : ℕ) (u : rootsOfUnity (torusSize p b) K)
    (asym : u.val.val≠u.val.val⁻¹) :
    Nat.card {x : ZMod p // D n x=fieldTrace u} =
      Nat.card {z : rootsOfUnity (torusSize p b) K // z^n=u} := by
  let f := algebraMap (ZMod p) K
  let transfer (z : {z : rootsOfUnity (torusSize p b) K // z^n=u}) :
      {x : ZMod p // D n x=fieldTrace u} := ⟨fieldTrace z.val,by
    apply f.injective
    dsimp only [f]
    rw [map_D,map_fieldTrace,map_fieldTrace,D_lift z.val.val.ne_zero]
    have eq := congrArg (fun w : rootsOfUnity (torusSize p b) K => w.val.val) z.property
    change z.val.val.val^n = u.val.val at eq
    exact congrArg tr eq⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective transfer ?_)
  constructor
  · intro a c h
    have e := congrArg (fun z : {x : ZMod p // D n x=fieldTrace u} => f z.val) h
    change f (fieldTrace a.val)=f (fieldTrace c.val) at e
    dsimp only [f] at e
    rw [map_fieldTrace,map_fieldTrace] at e
    rcases (same_trace a.val.val.ne_zero c.val.val.ne_zero).mp e with same|rev
    · exact Subtype.ext (rootsOfUnity.coe_injective same)
    · exfalso
      apply asym
      have ph := congrArg (·^n) rev
      have ap := congrArg (fun w : rootsOfUnity (torusSize p b) K => w.val.val) a.property
      have cp := congrArg (fun w : rootsOfUnity (torusSize p b) K => w.val.val) c.property
      change a.val.val.val^n=u.val.val at ap
      change c.val.val.val^n=u.val.val at cp
      rw [inv_pow,cp,ap] at ph
      exact ph
  · rintro ⟨x,hx⟩
    obtain ⟨z,eq,pow⟩ := lift_matching u.val.ne_zero asym (oriented u)
      ((congrArg f hx).trans (map_fieldTrace u))
    exact ⟨⟨z,rootsOfUnity.coe_injective (by simpa only [rootsOfUnity.coe_pow] using pow)⟩,Subtype.ext eq⟩

#print axioms trace_fibre_card
end Arxiv.«2211.10788».HosoyaCoindexFibres
