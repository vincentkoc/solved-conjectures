import SubprimeThreeRunMassOrder

/-! Integer evaluation of the characteristic equation, including zero reciprocal endpoints. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open CycleHeight

structure Scaled where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  last : ℕ
  den : ℕ

def unitNum (d : ℕ) : ℕ := if d = 0 then 0 else 1
def unitDen (d : ℕ) : ℕ := if d = 0 then 1 else d

theorem unitDen_pos (d : ℕ) : 0 < unitDen d := by unfold unitDen; split <;> omega

theorem unit_ratio (d : ℕ) : (unitNum d : ℚ) / unitDen d = 1 / (d : ℚ) := by
  by_cases h : d = 0 <;> simp [unitNum,unitDen,h]

def Scaled.push (m : Scaled) (d : ℕ) : Scaled :=
  ⟨unitDen d*m.c,unitDen d*m.e,unitNum d*(m.a+m.c),unitNum d*(m.b+m.e),
    unitNum d*m.last,unitDen d*m.den⟩

def scaled : List ℕ → Scaled
  | [] => ⟨1,0,0,1,1,1⟩
  | d :: w => (scaled w).push d

theorem scale_pos (w : List ℕ) : 0 < (scaled w).den := by
  induction w with
  | nil => decide
  | cons d w ih => exact Nat.mul_pos (unitDen_pos d) ih

def Scaled.matrix (m : Scaled) : Transfer :=
  ⟨m.a/(m.den:ℚ),m.b/(m.den:ℚ),m.c/(m.den:ℚ),m.e/(m.den:ℚ)⟩

theorem push_matrix (m : Scaled) (h : 0 < m.den) (d : ℕ) :
    (m.push d).matrix =
      ⟨m.matrix.c,m.matrix.e,(1/(d:ℚ))*(m.matrix.a+m.matrix.c),
        (1/(d:ℚ))*(m.matrix.b+m.matrix.e)⟩ := by
  have hd : (unitDen d : ℚ) ≠ 0 := by exact_mod_cast (unitDen_pos d).ne'
  have hm : (m.den : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  rw [← unit_ratio d]
  unfold Scaled.push Scaled.matrix
  congr 1 <;> push_cast <;> field_simp

theorem scaled_matrix {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {s : List ι} (h : s.Nodup) :
    (scaled (s.map d)).matrix = matrixOf d s := by
  induction s with
  | nil => simp [scaled,Scaled.matrix,matrixOf,paths,weight,mass]
  | cons i t ih =>
    rw [List.map_cons,scaled,push_matrix _ (scale_pos _) _,matrix_cons _ h.notMem]
    rw [ih h.of_cons]

theorem scaled_last {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {s : List ι} (h : s.Nodup) :
    (scaled (s.map d)).last / ((scaled (s.map d)).den : ℚ) = weight d s.toFinset := by
  induction s with
  | nil => simp [scaled,weight]
  | cons i t ih =>
    have hn : i ∉ t.toFinset := by simpa using h.notMem
    rw [List.toFinset_cons,weight_insert d hn,← ih h.of_cons,← unit_ratio (d i)]
    simp only [List.map_cons,scaled,Scaled.push,Nat.cast_mul]
    ring

def score (w : List ℕ) : ℤ :=
  let m := scaled w
  (m.a:ℤ)+m.e+(if w.length % 2 = 0 then -(m.last:ℤ) else (m.last:ℤ))-m.den

theorem score_identity {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {s : List ι} (h : s.Nodup) :
    (score (s.map d) : ℚ) = (scaled (s.map d)).den * (mass d (closedPaths s)-1) := by
  let m := scaled (s.map d)
  have hm : (m.den : ℚ) ≠ 0 := by exact_mod_cast (scale_pos (s.map d)).ne'
  have ha := congrArg Transfer.a (scaled_matrix d h)
  have he := congrArg Transfer.e (scaled_matrix d h)
  change (m.a:ℚ)/m.den = mass d (paths s).a at ha
  change (m.e:ℚ)/m.den = mass d (paths s).rest + weight d s.toFinset at he
  have hz := scaled_last d h
  change (m.last:ℚ)/m.den = weight d s.toFinset at hz
  field_simp [hm] at ha he hz
  unfold score
  simp only [List.length_map]
  change (((m.a:ℤ)+m.e+(if s.length % 2 = 0 then -(m.last:ℤ) else (m.last:ℤ))-m.den:ℤ):ℚ) = _
  by_cases hs : Even s.length
  · simp only [Nat.even_iff.mp hs,if_true,Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_natCast,
      closedPaths,hs,mass_append,List.append_nil]
    change _ = (m.den:ℚ)*(mass d (paths s).a+mass d (paths s).rest-1)
    linear_combination ha+he-hz
  · have hmod : s.length % 2 ≠ 0 := fun h => hs (Nat.even_iff.mpr h)
    simp only [if_neg hmod,Int.cast_sub,Int.cast_add,Int.cast_natCast,closedPaths,if_neg hs,mass_append]
    change _ = (m.den:ℚ)*(mass d (paths s).a+mass d (paths s).rest+
      (weight d s.toFinset + (weight d s.toFinset + 0))-1)
    linear_combination ha+he+hz

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.scaled_matrix
#print axioms Arxiv.«1207.5099».ThreeRun.score_identity
