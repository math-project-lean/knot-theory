import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeChartFrame
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness

noncomputable section
open Set Function Bundle Manifold Filter NormedSpace FiberBundle VectorField
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "SOURCE_SMOOTH_TENSOR:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry SingularAnalysis.FixedCone SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness

/-- The actual native chart vector field is smooth on its own chart source. -/
theorem nativeChartCoordinateField_smoothAt (K : Representative)
    (a : Complement K) (v : Model 3) {p : Complement K}
    (hp : p ∈ (extChartAt (𝓡 3) a).source) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (nativeChartCoordinateField (𝓡 3) a v q :
        TangentBundle (𝓡 3) (Complement K))) p := by
  have hv : ContMDiffAt 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3).tangent ∞
      (fun x : Model 3 => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v⟩ :
        TangentBundle 𝓘(ℝ, Model 3) (Model 3))) (extChartAt (𝓡 3) a p) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hv.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (by simpa only [extChartAt_source] using hp))
    (isInvertible_mfderiv_extChartAt hp) (by simp)

/-- Actual scalar-section coefficients are smooth on each genuine chart. -/
theorem scalar_chart_smooth (K : Representative) (u : SmoothExtended K)
    (a : Complement K) :
    ContDiffOn ℝ ∞ (fun z : Model 3 => u.1 ((extChartAt (𝓡 3) a).symm z))
      ((extChartAt (𝓡 3) a).target) := by
  intro z hz
  have hs := ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp u.1.contMDiff)
  exact ((hs _).comp z ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) a z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) a).mem_nhds hz))).contDiffAt.contDiffWithinAt

/-- Actual 1-form evaluation on the original inverse-chart differential. -/
theorem one_chart_smooth (K : Representative) (u : SmoothExtended K)
    (a : Complement K) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun z : Model 3 =>
      u.2 ((extChartAt (𝓡 3) a).symm z) (chartFrame a z i))
      ((extChartAt (𝓡 3) a).target) := by
  intro z hz
  let v := EuclideanSpace.basisFun (Fin 3) ℝ i
  let X := nativeChartCoordinateField (𝓡 3) a v
  have hx := nativeChartCoordinateField_smoothAt K a v ((extChartAt (𝓡 3) a).map_target hz)
  have heval := (nativeSmoothOneForm_evaluation_contMDiff u.2 _).comp _ hx
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, HilbertSU2) ∞
      (fun p => u.2 p (X p)) ((extChartAt (𝓡 3) a).symm z) :=
    (contMDiffAt_trivial_section_iff (𝓡 3) HilbertSU2 _ _).mp heval
  have hc := (hs.comp z ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) a z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 3) a).mem_nhds hz))).contDiffAt
  apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) a).mem_nhds hz] with y hy
  simp only [Function.comp_apply, X, nativeChartCoordinateField_inverseChart (𝓡 3) a v hy, chartFrame, v]

run_cmd Lean.logInfo "SOURCE_SMOOTH_TENSOR:CHARTS_NOT_PASS"

theorem scalarTensor_apply (K : Representative) (u : SmoothExtended K) (p : Complement K)
    (v : Fin 0 → TangentSpace (𝓡 3) p) :
    BoundaryOrbifoldSobolev.scalarTensor K u p v = u.1 p := rfl

theorem oneTensor_apply (K : Representative) (u : SmoothExtended K) (p : Complement K)
    (v : Fin 1 → TangentSpace (𝓡 3) p) :
    BoundaryOrbifoldSobolev.oneTensor K u.2 p v = u.2 p (v 0) := rfl

theorem scalarTensor_smooth (K : Representative) (u : SmoothExtended K) :
    CovariantSobolev.SmoothTensor HilbertSU2 (BoundaryOrbifoldSobolev.scalarTensor K u) := by
  apply (original_smooth_iff_chart HilbertSU2 _).2
  intro a β
  simpa only [scalarTensor_apply] using scalar_chart_smooth K u a

theorem oneTensor_smooth (K : Representative) (u : SmoothExtended K) :
    CovariantSobolev.SmoothTensor HilbertSU2 (BoundaryOrbifoldSobolev.oneTensor K u.2) := by
  apply (original_smooth_iff_chart HilbertSU2 _).2
  intro a β
  simpa only [oneTensor_apply] using one_chart_smooth K u a (β 0)

end KnotHolonomy.ProofExecution20261113.SourceSmoothTensorAdmission
run_cmd Lean.logInfo "SOURCE_SMOOTH_TENSOR:SOURCE_EOF_NOT_PASS"
