import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FlowInitialDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarLinearInverse
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def collarStartTime4 :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) × ℝ :=
  (ContinuousLinearMap.id ℝ _ - normalProjection4).prod (EuclideanSpace.proj (0 : Fin 4))

def collarCoordinateFlow4
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (z : EuclideanSpace ℝ (Fin 4)) :=
  ODE.globalSolution v hv (z - normalProjection4 z) (z.ofLp 0)

/-- Tangential boundary initial coordinate plus time has the explicitly
invertible derivative provided by the actual inward normal vector. -/
theorem collarCoordinateFlow4_hasFDerivAt
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (hv1 : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : q.ofLp 0 = 0) :
    HasFDerivAt (collarCoordinateFlow4 v hv) (collarLinear4 (v q)) q := by
  have hP : normalProjection4 q = 0 := by
    change q.ofLp 0 • normalUnit4 = 0
    rw [hq,zero_smul]
  have hqpair : collarStartTime4 q = (q,0) := by
    change (q - normalProjection4 q,q.ofLp 0) = (q,0)
    rw [hP,hq,sub_zero]
  have hd := globalFlow_initial_derivative v hv hv1 q
  rw [←hqpair] at hd
  have hh := hd.comp q collarStartTime4.hasFDerivAt
  have hD : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℝ +
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).smulRight (v q)).comp
      collarStartTime4 = collarLinear4 (v q) := by
    apply ContinuousLinearMap.ext
    intro z
    change z - z.ofLp 0 • normalUnit4 + z.ofLp 0 • v q =
      z + z.ofLp 0 • (v q - normalUnit4)
    rw [smul_sub]
    abel
  rw [hD] at hh
  exact hh

/-- This is an actual ambient C1 local inverse input, not a claimed C-infinity
extension across the negative halfspace. Positive-side higher smoothness is
supplied by the separate actual native fixed-flow theorem. -/
theorem collarCoordinateFlow4_hasStrictFDerivAt
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (hv1 : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : q.ofLp 0 = 0) :
    HasStrictFDerivAt (collarCoordinateFlow4 v hv) (collarLinear4 (v q)) q := by
  have hf : ContDiff ℝ 1 (collarCoordinateFlow4 v hv) :=
    (globalSolution_contDiff_finiteOrder v hv (n := 1) le_rfl hv1).comp collarStartTime4.contDiff
  have hs := (hf.contDiffAt (x := q)).hasStrictFDerivAt (by norm_num)
  rw [(collarCoordinateFlow4_hasFDerivAt v hv hv1 q hq).fderiv] at hs
  exact hs

#print axioms collarCoordinateFlow4_hasFDerivAt
#print axioms collarCoordinateFlow4_hasStrictFDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
