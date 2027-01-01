import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

private theorem normal_ne_zero_coordinate (a : Model 2) (ha : a≠0) : a 0≠0 ∨ a 1≠0 := by
  by_contra h
  push_neg at h
  apply ha
  ext i
  fin_cases i <;> simp [h.1,h.2]

/-- One transverse direction for two actual nonzero normal endpoints. -/
theorem exists_common_normal_transverse (a b : Model 2) (ha : a≠0) (hb : b≠0) :
    ∃ v : Model 2, normalDet a v≠0 ∧ normalDet b v≠0 := by
  let e0 : Model 2 := EuclideanSpace.single 0 1
  let e1 : Model 2 := EuclideanSpace.single 1 1
  have h0 (w : Model 2) : normalDet w e0= -w 1 := by simp [normalDet,e0]
  have h1 (w : Model 2) : normalDet w e1= w 0 := by simp [normalDet,e1]
  have h01 (w : Model 2) : normalDet w (e0+e1)=w 0-w 1 := by simp [normalDet,e0,e1]
  by_cases ha0 : a 0=0
  · have ha1 := (normal_ne_zero_coordinate a ha).resolve_left (not_not.mpr ha0)
    by_cases hb1 : b 1=0
    · have hb0 := (normal_ne_zero_coordinate b hb).resolve_right (not_not.mpr hb1)
      refine ⟨e0+e1,?_,?_⟩ <;> rw [h01]
      · simpa [ha0] using ha1
      · simpa [hb1] using hb0
    · exact ⟨e0,by simpa [h0] using ha1,by simpa [h0] using hb1⟩
  · by_cases hb0 : b 0=0
    · have hb1 := (normal_ne_zero_coordinate b hb).resolve_left (not_not.mpr hb0)
      by_cases ha1 : a 1=0
      · refine ⟨e0+e1,?_,?_⟩ <;> rw [h01]
        · simpa [ha1] using ha0
        · simpa [hb0] using hb1
      · exact ⟨e0,by simpa [h0] using ha1,by simpa [h0] using hb1⟩
    · exact ⟨e1,by simpa [h1] using ha0,by simpa [h1] using hb0⟩

/-- A finite, explicit avoidance argument: three candidates avoid two affine roots. -/
theorem exists_small_avoiding_two_affine (A B a b r : ℝ) (ha : a≠0) (hb : b≠0)
    (hr : 0<r) : ∃ t∈Ioo (0:ℝ) r, A+t*a≠0 ∧ B+t*b≠0 := by
  by_contra! hn
  have h2 : A+r/2*a=0 ∨ B+r/2*b=0 := by
    by_cases h : A+r/2*a=0
    · exact Or.inl h
    · exact Or.inr (hn (r/2) (by constructor <;> linarith) h)
  have h3 : A+r/3*a=0 ∨ B+r/3*b=0 := by
    by_cases h : A+r/3*a=0
    · exact Or.inl h
    · exact Or.inr (hn (r/3) (by constructor <;> linarith) h)
  have h4 : A+r/4*a=0 ∨ B+r/4*b=0 := by
    by_cases h : A+r/4*a=0
    · exact Or.inl h
    · exact Or.inr (hn (r/4) (by constructor <;> linarith) h)
  rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> rcases h4 with h4|h4
  all_goals first
    | (apply ha; nlinarith)
    | (apply hb; nlinarith)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_common_normal_transverse
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_small_avoiding_two_affine
