import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarCoordinateDerivative
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The inverse-function theorem is applied to the ACTUAL flow coordinate
map with its explicit nonsingular differential. This yields an ambient C1
local inverse, before the separately necessary positive-side restriction. -/
theorem collarCoordinateFlow4_localHomeomorph
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (hv1 : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : q.ofLp 0 = 0)
    (hw : (v q).ofLp 0 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = collarCoordinateFlow4 v hv ∧
      q ∈ e.source ∧ q ∈ e.target := by
  let L := collarLinearEquiv4 (v q) hw
  have hs : HasStrictFDerivAt (collarCoordinateFlow4 v hv) L.toContinuousLinearMap q :=
    collarCoordinateFlow4_hasStrictFDerivAt v hv hv1 q hq
  let e := hs.toOpenPartialHomeomorph (collarCoordinateFlow4 v hv)
  have he : (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      collarCoordinateFlow4 v hv := hs.toOpenPartialHomeomorph_coe
  have hsource : q ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have hP : normalProjection4 q = 0 := by
    change q.ofLp 0 • normalUnit4 = 0
    rw [hq,zero_smul]
  have hfix : e q = q := by
    rw [he]
    simp only [collarCoordinateFlow4,hP,hq,sub_zero,ODE.globalSolution_zero]
  refine ⟨e,he,hsource,?_⟩
  rw [←hfix]
  exact e.map_source hsource

#print axioms collarCoordinateFlow4_localHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
