import CubicTensorSliceElimination

/-! Pull an actual CP decomposition of a three-dimensional holor into coordinates. -/

set_option pp.fullNames true

namespace Arxiv.«0805.3777».ExteriorRank

def pushIndex {d : ℕ} {ds : List ℕ} (i : Fin d) (t : HolorIndex ds) : HolorIndex (d::ds) :=
  ⟨i.val :: t.val, .cons i.isLt t.property⟩

def emptyIndex : HolorIndex [] := ⟨[],.nil⟩

def oneIndex {d : ℕ} (i : Fin d) : HolorIndex [d] := pushIndex i emptyIndex

def entries {d e f : ℕ} (T : Holor ℂ [d,e,f]) (i : Fin d) (j : Fin e) (k : Fin f) : ℂ :=
  T (pushIndex i (pushIndex j (oneIndex k)))

theorem pure_entries {d e f : ℕ} {T : Holor ℂ [d,e,f]} (h : Holor.CPRankMax1 T) :
    ∃ (a : Fin d → ℂ) (b : Fin e → ℂ) (c : Fin f → ℂ),
      ∀ i j k, entries T i j k = a i * b j * c k := by
  cases h with
  | cons x y hy =>
    cases hy with
    | cons z w hw =>
      cases hw with
      | cons u v hv =>
        refine ⟨fun i => x (oneIndex i),fun j => z (oneIndex j),
          fun k => u (oneIndex k) * v emptyIndex,fun i j k => ?_⟩
        change x (oneIndex i) * (z (oneIndex j) * (u (oneIndex k) * v emptyIndex)) = _
        ring

theorem presented_of_cp {d e f : ℕ} {r : ℕ} {T : Holor ℂ [d,e,f]}
    (h : Holor.CPRankMax r T) : Presented (entries T) r := by
  induction r generalizing T with
  | zero =>
    cases h
    refine ⟨Fin.elim0,Fin.elim0,Fin.elim0,fun i j k => ?_⟩
    change (0 : ℂ) = _
    simp
  | succ r ih =>
    cases h with
    | succ _ X Y hX hY =>
      obtain ⟨a,b,c,h1⟩ := pure_entries hX
      obtain ⟨as,bs,cs,hs⟩ := ih hY
      refine ⟨Fin.cases a as,Fin.cases b bs,Fin.cases c cs,fun i j k => ?_⟩
      change entries X i j k + entries Y i j k = _
      rw [h1,hs,Fin.sum_univ_succ]
      simp

theorem presented_cprank {d e f : ℕ} (T : Holor ℂ [d,e,f]) :
    Presented (entries T) T.cprank := by
  apply presented_of_cp
  classical
  unfold Holor.cprank
  exact Nat.find_spec (p := fun r => Holor.CPRankMax r T) ⟨_, Holor.cprankMax_upper_bound T⟩

#print axioms Arxiv.«0805.3777».ExteriorRank.pure_entries
#print axioms Arxiv.«0805.3777».ExteriorRank.presented_of_cp
#print axioms Arxiv.«0805.3777».ExteriorRank.presented_cprank

end Arxiv.«0805.3777».ExteriorRank
