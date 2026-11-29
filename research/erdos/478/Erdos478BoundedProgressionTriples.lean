import Erdos478AffineProgressionEndpoints
import Erdos478PrimeSeparatedHalves

/-! A bounded family of factorial gaps gives one obstruction polynomial for
every stride, offset and choice of an endpoint in each collision pair. -/
namespace Erdos478.ProgressionErasures
open Finset Polynomial LocalSpacing PrimeSpacing RobustHalves
open scoped Classical
noncomputable section

def gapEnd (k : ℕ) (positive : 0<k) (lower : Bool) : EndpointType :=
  ⟨if lower then k else 0,k,positive⟩

def endpointTypes (K : ℕ) : Finset EndpointType :=
  univ.image fun z : Fin K × Bool => gapEnd (z.1.val+1) (by omega) z.2

theorem gapEnd_mem {k K : ℕ} (pos : 0<k) (cap : k≤K) (lower : Bool) :
    gapEnd k pos lower∈endpointTypes K := by
  refine mem_image.mpr ⟨(⟨k-1,by omega⟩,lower),mem_univ _,?_⟩
  simp [show k-1+1=k by omega]

def degreeTriples (K : ℕ) :=
  (((endpointTypes K) ×ˢ ((endpointTypes K) ×ˢ (endpointTypes K))).filter
    fun w => w.2.1.length*w.1.length<w.2.2.length)

def commonForm (K : ℕ) := allRelations (degreeTriples K)

theorem common_restricted (K : ℕ) : Restricted (commonForm K) :=
  all_restricted _ (fun _ h => (mem_filter.mp h).2)

theorem endpoint_root {p i k K x : ℕ} (prime : p.Prime) (c : Collision p i k)
    (cap : k≤K) (which : x=i ∨ x=i+k) :
    ∃ s∈endpointTypes K,s.length=k ∧ (s.poly (ZMod p)).IsRoot x := by
  have pos := c.2.1
  have root := collision_root prime (le_refl i) (show i < i + k from Nat.lt_add_of_pos_right pos) c.2.2.1 c.2.2.2
  simp only [Nat.add_sub_cancel_left] at root
  rcases which with rfl|rfl
  · exact ⟨gapEnd k pos true,gapEnd_mem pos cap _,rfl,root⟩
  · refine ⟨gapEnd k pos false,gapEnd_mem pos cap _,rfl,?_⟩
    change (translatedGap (ZMod p) 0 k).IsRoot ((i+k:ℕ):ZMod p)
    simpa only [IsRoot.def,translatedGap,taylor_eval,Nat.cast_zero,add_zero,Nat.cast_add]
      using root

theorem different_endpoints {p K i j k l x y : ℕ} (prime : p.Prime)
    (large : (0+2*K+2)^(K*K)<p) (c : Collision p i k) (d : Collision p j l)
    (ck : k≤K) (dk : l≤K) (ne : k≠l) (hx : x=i ∨ x=i+k) (hy : y=j ∨ y=j+l) :
    (x:ZMod p)≠y := by
  have diff : x≠y := by
    rcases le_total i j with le|le
    · have h := separated_of_large prime large c d ck dk le (fun eq => ne (Prod.mk.inj eq).2)
      omega
    · have h := separated_of_large prime large d c dk ck le (fun eq => ne (Prod.mk.inj eq).2.symm)
      omega
  intro eq
  have xp : x<p := by have := c.2.2.1;omega
  have yp : y<p := by have := d.2.2.1;omega
  exact diff (by simpa [Nat.mod_eq_of_lt xp,Nat.mod_eq_of_lt yp] using
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq)

theorem triple_loss {p K H : ℕ} [Fact p.Prime] {w : Finset ℕ} (ap : InProgression p H w)
    (large : (0+2*K+2)^(K*K)<p) {i j l k d e : ℕ}
    (ci : Collision p i k) (cj : Collision p j d) (cl : Collision p l e)
    (ki : k≤K) (kj : d≤K) (kl : e≤K) (distinct : k≠d) (degree : d*k<e)
    (hit₁ : i∈w ∨ i+k∈w) (hit₂ : j∈w ∨ j+d∈w) (hit₃ : l∈w ∨ l+e∈w) :
    Obstructed (commonForm K) p H := by
  have pick {a b : ℕ} (h : a∈w ∨ b∈w) : ∃ x∈w,x=a ∨ x=b := by
    rcases h with h|h
    · exact ⟨a,h,Or.inl rfl⟩
    · exact ⟨b,h,Or.inr rfl⟩
  obtain ⟨x,hx,ex⟩ := pick hit₁
  obtain ⟨y,hy,ey⟩ := pick hit₂
  obtain ⟨z,hz,ez⟩ := pick hit₃
  obtain ⟨s,hs,ds,rx⟩ := endpoint_root Fact.out ci ki ex
  obtain ⟨t,ht,dt,ry⟩ := endpoint_root Fact.out cj kj ey
  obtain ⟨u,hu,du,rz⟩ := endpoint_root Fact.out cl kl ez
  apply all_obstructed (S:=degreeTriples K) (s:=s) (u:=t) (v:=u)
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_product.mpr ⟨ht,hu⟩⟩,
      by simpa only [ds,dt,du] using degree⟩
  · exact progression_obstructed ap _ _ _ hx hy hz
      (different_endpoints Fact.out large ci cj ki kj distinct ex ey) rx ry rz

#print axioms common_restricted
#print axioms endpoint_root
#print axioms different_endpoints
#print axioms triple_loss
end
end Erdos478.ProgressionErasures
