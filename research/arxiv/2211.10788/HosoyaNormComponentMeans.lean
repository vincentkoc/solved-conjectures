import HosoyaNormBlockCRT
import HosoyaNormImageGate

/-! Four CRT blocks isolate the dyadic variable, the two ramified
odd characters, and the remaining coprime moduli. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Erdos478.FrobeniusCounts Finset
open scoped Classical
noncomputable section

def pairWeight {a b : ℕ} (f : Motion a → ℝ) (g : Motion b → ℝ) (M : Motion (a*b)) : ℝ :=
  f (M.reduce (dvd_mul_right ..))*g (M.reduce (dvd_mul_left ..))

abbrev quadWeight {d a b c : ℕ} (f : Motion d → ℝ) (g : Motion a → ℝ)
    (h : Motion b → ℝ) (w : Motion c → ℝ) := pairWeight f (pairWeight g (pairWeight h w))

theorem quad_mean {d a b c : ℕ} [NeZero d] [NeZero a] [NeZero b] [NeZero c]
    (c2 : d.Coprime (a*(b*c))) (c5 : a.Coprime (b*c)) (c11 : b.Coprime c)
    (f : Motion d → ℝ) (g : Motion a → ℝ) (h : Motion b → ℝ) (w : Motion c → ℝ) :
    uniform _ (quadWeight f g h w)=uniform _ f*(uniform _ g*(uniform _ h*uniform _ w)) := by
  change uniform _ (fun M => _*_)=_
  rw [split_mean c2]
  congr 1
  change uniform _ (fun M => _*_)=_
  rw [split_mean c5]
  congr 1
  exact split_mean c11 _ _

def signSlice {q n : ℕ} [Fact q.Prime] (dv : q∣n) (a : Bool) (v : Motion n → ℝ) (M : Motion n) :=
  if Layer.cycloChar dv M.slope=chooseSign a then v M else 0

theorem pick_pair (a b : Bool) (D : Bool → Bool → ℝ) (g h w : ℝ) :
    (∑ i : Bool,∑ j : Bool,D i j*((if chooseSign a=chooseSign i then g else 0)*
      ((if chooseSign b=chooseSign j then h else 0)*w)))=D a b*(g*(h*w)) := by
  cases a <;> cases b <;> simp [chooseSign]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable {K : Type*} [Field K] [Algebra ℚ K] [NumberField K] [IsGalois ℚ K]

theorem image_mean_mod {n : ℕ} [NeZero n] (L : Layer K n) (level : 220∣n) (v : Motion n → ℝ) :
    uniform (Aut K) (fun g => v (L.action g))=
    4*uniform (Motion n) (fun M => if M∈L.action.range then v M else 0) := by
  obtain ⟨m,hm⟩ := (show 2∣220 by decide).trans level
  subst n;exact image_mean L level v

theorem gate_image_mod {k n : ℕ} [NeZero n] [NeZero k] (L : Layer K n) (level : 220∣n)
    (h : k∣n) (four : 4∣k) (M : Motion n) (a b : Bool)
    (ha : Layer.cycloChar ((by decide : 5∣220).trans level) M.slope=chooseSign a)
    (hb : Layer.cycloChar ((by decide : 11∣220).trans level) M.slope=chooseSign b) :
    gate a b (M.reduce h)=if M∈L.action.range then 1 else 0 := by
  obtain ⟨m,hm⟩ := (show 2∣220 by decide).trans level
  subst n;exact gate_image L level h four M a b ha hb

theorem component_mean {d a b c : ℕ} [NeZero d] [NeZero a] [NeZero b] [NeZero c]
    (L : Layer K (d*(a*(b*c)))) (four : 4∣d) (five : 5∣a) (eleven : 11∣b)
    (c2 : d.Coprime (a*(b*c))) (c5 : a.Coprime (b*c)) (c11 : b.Coprime c)
    (f : Motion d → ℝ) (g : Motion a → ℝ) (h : Motion b → ℝ) (w : Motion c → ℝ) :
    uniform (Aut K) (fun z => quadWeight f g h w (L.action z))=
      4*(∑ i : Bool,∑ j : Bool, uniform _ (gate i j*f)*
        (uniform _ (signSlice five i g)*(uniform _ (signSlice eleven j h)*uniform _ w))) := by
  let n := d*(a*(b*c))
  let leave := dvd_mul_left (a*(b*c)) d
  let stay := dvd_mul_right a (b*c)
  let inner := dvd_mul_left (b*c) a
  let head := dvd_mul_right b c
  have level : 220∣n := by
    exact (show 4*5*11=220 by decide) ▸ (show 4*5*11∣n by
      simpa only [n,mul_assoc] using Nat.mul_dvd_mul four (Nat.mul_dvd_mul five (eleven.trans head)))
  let V (i j : Bool) := quadWeight (gate i j*f) (signSlice five i g) (signSlice eleven j h) w
  have decomp : (fun M : Motion n => if M∈L.action.range then quadWeight f g h w M else 0)=
      ∑ i : Bool,∑ j : Bool,V i j := by
    funext M
    let D := M.reduce (dvd_mul_right ..)
    let O := M.reduce leave
    let F := O.reduce stay
    let I := O.reduce inner
    let E := I.reduce head
    let W := I.reduce (dvd_mul_left ..)
    let i := plus five F
    let j := plus eleven E
    have si := sign_value five F
    have sj := sign_value eleven E
    have global5 := (char_reduce (five.trans stay) leave M).symm.trans
      ((char_reduce five stay O).symm.trans si)
    have global11 := (char_reduce ((eleven.trans head).trans inner) leave M).symm.trans
      ((char_reduce (eleven.trans head) inner O).symm.trans ((char_reduce eleven head I).symm.trans sj))
    have mask := gate_image_mod L level (dvd_mul_right ..) four M i j global5 global11
    simp only [Finset.sum_apply]
    change (if M∈L.action.range then f D*(g F*(h E*w W)) else 0)=
      ∑ u : Bool,∑ v : Bool,(gate u v D*f D)*
        ((if Layer.cycloChar five F.slope=chooseSign u then g F else 0)*
        ((if Layer.cycloChar eleven E.slope=chooseSign v then h E else 0)*w W))
    rw [si,sj,pick_pair]
    change _=(gate i j D*f D)*(g F*(h E*w W))
    rw [mask]
    split <;> simp_all
  rw [image_mean_mod L level,decomp,map_sum]
  simp only [map_sum,V,quad_mean c2 c5 c11]

#print axioms component_mean
end
end Arxiv.«2211.10788».NormEuler
