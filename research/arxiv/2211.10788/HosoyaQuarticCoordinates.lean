import HosoyaQuarticRootAction

/-! Five signs record the Galois action on the two sets of quartic roots. -/
namespace Arxiv.«2211.10788».QuarticTests.Radicals
open Polynomial Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] (r : Radicals K)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def generator : Fin 5 → K := ![r.i,r.u,r.v,r.a,r.b]

def reference (g : Aut K) : Fin 5 → K :=
  ![r.i,r.u,r.v,if g r.i=r.i then r.a else r.otherA,if g r.v=r.v then r.b else r.otherB]

def bits (g : Aut K) (j : Fin 5) : Bool := decide (g (r.generator j)=r.reference g j)

theorem reference_root (g : Aut K) (j : Fin 5) :
    (form K (coordinate j)).IsRoot (r.reference g j) := by
  fin_cases j
  · exact (quadratic_root _ _).mpr r.hi
  · exact (quadratic_root _ _).mpr r.hu
  · exact (quadratic_root _ _).mpr r.hv
  · change (form K .sourceQuartic).IsRoot (if _ then _ else _)
    split_ifs <;> rw [r.source_roots] <;> simp
  · change (form K .targetQuartic).IsRoot (if _ then _ else _)
    split_ifs <;> rw [r.target_roots] <;> simp

theorem generator_root (j : Fin 5) : (form K (coordinate j)).IsRoot (r.generator j) := by
  fin_cases j
  · exact (quadratic_root _ _).mpr r.hi
  · exact (quadratic_root _ _).mpr r.hu
  · exact (quadratic_root _ _).mpr r.hv
  · exact (r.source_roots _).mpr (Or.inl rfl)
  · exact (r.target_roots _).mpr (Or.inl rfl)

private lemma image_root (g : Aut K) {t : Test} {x : K} (hx : (form K t).IsRoot x) :
    (form K t).IsRoot (g x) := by
  have y := hx.map (f:=g.toRingHom)
  rwa [form_map] at y

private lemma pair {x y : K} (g : Aut K) (eq : g (x^2)=y^2) : g x=y ∨ g x= -y := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rwa [map_pow] at eq

theorem signed_image (g : Aut K) (j : Fin 5) :
    g (r.generator j)=r.reference g j ∨ g (r.generator j)= -r.reference g j := by
  have si : g r.i=r.i ∨ g r.i= -r.i := pair g (by rw [r.hi,map_neg,map_one])
  have sv : g r.v=r.v ∨ g r.v= -r.v := pair g (by rw [r.hv,map_ofNat])
  fin_cases j
  · exact si
  · exact pair g (by change g (r.u^2)=r.u^2; rw [r.hu,map_ofNat])
  · exact sv
  · change g r.a=(if g r.i=r.i then r.a else r.otherA) ∨
      g r.a= -(if g r.i=r.i then r.a else r.otherA)
    by_cases hi : g r.i=r.i
    · simpa only [if_pos hi] using (pair g (x:=r.a) (y:=r.a) (by rw [r.ha,map_add,map_ofNat,hi]))
    · have neg := si.resolve_left hi
      simpa only [if_neg hi] using (pair g (x:=r.a) (y:=r.otherA)
        (by rw [r.ha,r.otherA_sq,map_add,map_ofNat,neg]; ring))
  · change g r.b=(if g r.v=r.v then r.b else r.otherB) ∨
      g r.b= -(if g r.v=r.v then r.b else r.otherB)
    by_cases hv : g r.v=r.v
    · simpa only [if_pos hv] using (pair g (x:=r.b) (y:=r.b)
        (by rw [r.hb,map_add,map_mul,map_ofNat,map_ofNat,hv]))
    · have neg := sv.resolve_left hv
      simpa only [if_neg hv] using (pair g (x:=r.b) (y:=r.otherB)
        (by rw [r.hb,r.otherB_sq,map_add,map_mul,map_ofNat,map_ofNat,neg]; ring))

theorem reference_ne (g : Aut K) (j : Fin 5) : r.reference g j≠0 := by
  intro e
  have hx := r.reference_root g j
  rw [e] at hx
  fin_cases j <;> norm_num [coordinate,form,quadratic,biquadratic,IsRoot] at hx

def earlierFixed (h : Aut K) (j : Fin 5) : Prop :=
  ∀ k : Fin 5, k < j → ∀ x : K, (form K (coordinate k)).IsRoot x → h x=x

private lemma compare_ref (g h : Aut K) (j : Fin 5) (early : earlierFixed h j) :
    r.reference (h*g) j=r.reference g j := by
  fin_cases j
  · rfl
  · rfl
  · rfl
  · have e := early 0 (by decide) (g r.i) (image_root g (r.generator_root 0))
    change (if h (g r.i)=r.i then _ else _) = (if g r.i=r.i then _ else _)
    rw [e]
  · have e := early 2 (by decide) (g r.v) (image_root g (r.generator_root 2))
    change (if h (g r.v)=r.v then _ else _) = (if g r.v=r.v then _ else _)
    rw [e]

private lemma square_fixed (h : Aut K) (j : Fin 5) (early : earlierFixed h j)
    (g : Aut K) : h ((r.reference g j)^2)=(r.reference g j)^2 := by
  fin_cases j
  · change h (r.i^2)=r.i^2; rw [r.hi,map_neg,map_one]
  · change h (r.u^2)=r.u^2; rw [r.hu,map_ofNat]
  · change h (r.v^2)=r.v^2; rw [r.hv,map_ofNat]
  · have hi : h r.i=r.i := early 0 (by decide) _ (r.generator_root 0)
    change h ((if g r.i=r.i then r.a else r.otherA)^2)=_
    by_cases e : g r.i=r.i
    · change h ((if g r.i=r.i then r.a else r.otherA)^2)=(if g r.i=r.i then r.a else r.otherA)^2
      rw [if_pos e,r.ha,map_add,map_ofNat,hi]
    · change h ((if g r.i=r.i then r.a else r.otherA)^2)=(if g r.i=r.i then r.a else r.otherA)^2
      rw [if_neg e,r.otherA_sq,map_sub,map_ofNat,hi]
  · have hv : h r.v=r.v := early 2 (by decide) _ (r.generator_root 2)
    change h ((if g r.v=r.v then r.b else r.otherB)^2)=(if g r.v=r.v then r.b else r.otherB)^2
    by_cases e : g r.v=r.v
    · rw [if_pos e,r.hb,map_add,map_mul,map_ofNat,map_ofNat,hv]
    · rw [if_neg e,r.otherB_sq,map_sub,map_mul,map_ofNat,map_ofNat,hv]

/-- An automorphism fixing every earlier root and none at coordinate j toggles
the j-th sign and preserves the preceding signs, for every group element. -/
theorem triangular_action (h : Aut K) (j : Fin 5) (early : earlierFixed h j)
    (none : ∀ x : K, (form K (coordinate j)).IsRoot x → h x≠x) :
    (∀ g k, k < j → r.bits (h*g) k=r.bits g k) ∧
      ∀ g, r.bits (h*g) j = !(r.bits g j) := by
  constructor
  · intro g k hk
    have smaller : earlierFixed h k := fun m hm => early m (hm.trans hk)
    have e := early k hk _ (image_root g (r.generator_root k))
    simp only [bits,AlgEquiv.mul_apply,r.compare_ref g h k smaller,e]
  · intro g
    have sw := (pair h (r.square_fixed h j early g)).resolve_left (none _ (r.reference_root g j))
    have different : -r.reference g j≠r.reference g j := by
      intro eq
      apply r.reference_ne g j
      exact CharZero.neg_eq_self_iff.mp eq
    simp only [bits,AlgEquiv.mul_apply,r.compare_ref g h j early]
    rcases r.signed_image g j with e|e
    · simp [e,sw,different]
    · simp [e,sw,different]

#print axioms signed_image
#print axioms triangular_action
end
end Arxiv.«2211.10788».QuarticTests.Radicals
