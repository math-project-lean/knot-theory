import ModelAction036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013
open FloerObjects
open ASDGeometry
open ASDAdjoint
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts
open SourceCapBranchedCarrier
open SourceCapFilledChartedSpace
open SourceActualCapNormalCharts
open SourceActualCapInteriorModel
open SourceCapFullDiskTransition
open SourceCapFilledProjectionNeighborhood
open SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02
open Geometry.GG02.Outgoing809
open Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open GG28Construction
open Geometry.GG02.NormalizedFamily809
open SourceActualDeckCharacter
open SourceActualDeckCurvature
open SourceAdjointTrace
open SourceIdentityHeatCurvature
open SourceCliffordTrace
open SourceHeatFourierBridge
open SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open Geometry.GG21PositiveAxisPoint
open Geometry.GG06.Rescue809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)


open SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable [NeZero n]


open KnotHolonomy.ContractRevision20261020.NativeAdjointDerivationMetric
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

private theorem cross_coordinate (p q : HilbertSU2) :
    nativeCrossBracket (coordinates p) (coordinates q) =
      Matrix.mulVec (adjointMatrix p) (coordinates q) := by
  funext i
  fin_cases i <;> norm_num [nativeCrossBracket,coordinates,adjointMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem coordinate_commutator (p q : AdjointModel) :
    nativeCoordinateEquiv (nativeBracket p q) =
      Matrix.mulVec (adjointMatrix (nativeHilbertEquiv p)) (nativeCoordinateEquiv q) := by
  have hh := nativeAdjointRealCoordinates_commutator p q
  have ht := cross_coordinate (nativeHilbertEquiv p) (nativeHilbertEquiv q)
  have hr : nativeCoordinateEquiv (nativeBracket p q) =
      nativeCrossBracket (nativeCoordinateEquiv p) (nativeCoordinateEquiv q) := by
    k036_done hh
  exact hr.trans ht

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def hueCoordinates (e : E ≃ₗᵢ[ℝ] AdjointModel) : E ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  e.toLinearEquiv.trans nativeCoordinateEquiv

theorem bracket_coordinate_matrix (e : E ≃ₗᵢ[ℝ] AdjointModel)
    (T : E →L[ℝ] E) (a : E) (h : ∀ v, e (T v) = nativeBracket (e a) (e v)) :
    LinearMap.toMatrix' ((hueCoordinates e).conj T.toLinearMap) =
      adjointMatrix (nativeHilbertEquiv (e a)) := by
  let P := hueCoordinates e
  let M := adjointMatrix (nativeHilbertEquiv (e a))
  have hc : P.conj T.toLinearMap = Matrix.toLin' M := by
    apply LinearMap.ext
    intro v
    change nativeCoordinateEquiv (e (T (P.symm v))) = Matrix.mulVec M v
    rw [h,coordinate_commutator]
    exact congrArg (Matrix.mulVec M) (P.apply_symm_apply v)
  change LinearMap.toMatrix' (P.conj T.toLinearMap) = M
  rw [hc, LinearMap.toMatrix'_toLin']

theorem deck_coordinate_matrix (e : E ≃ₗᵢ[ℝ] AdjointModel)
    (T : E ≃L[ℝ] E) (p : Completion.Surface d.disk) (k : ℤ)
    (h : ∀ v, e (T.symm v) = (S.atlas.charts p).isotropy k (e v)) :
    LinearMap.toMatrix' ((hueCoordinates e).conj T.symm.toLinearEquiv.toLinearMap) =
      nativeIsotropyRealMatrix S.bundle (S.atlas.charts p) k := by
  let P := hueCoordinates e
  let G := (S.atlas.charts p).isotropy k
  have hc : P.conj T.symm.toLinearEquiv.toLinearMap =
      nativeCoordinateEquiv.conj G.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro v
    change nativeCoordinateEquiv (e (T.symm (P.symm v))) =
      nativeCoordinateEquiv (G (nativeCoordinateEquiv.symm v))
    rw [h]
    have hh : e (P.symm v) = nativeCoordinateEquiv.symm v :=
      e.apply_symm_apply _
    rw [hh]
  rw [hc]
  rfl

#print axioms coordinate_commutator
#print axioms hueCoordinates
#print axioms bracket_coordinate_matrix
#print axioms deck_coordinate_matrix
end Knot036.Chart
end
