import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15ParallelInduction

/- Actual GG15 production starting point, not GG15 completion. This constructs
the native sequential candidate and consumes its actual original-B stage ODE.
Zero curvature, commuting the remaining derivatives, and all-direction
parallelism are NOT assumed or asserted here. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance parallelReductionEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance parallelReductionEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


def covariantDerivativeLinear (B : ActualCoverCoefficients) (F : Model 4 → ActualModelEnd)
    (x : Model 4) : Model 4 →L[ℝ] ActualModelEnd :=
  fderiv ℝ F x +
    ((ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip (F x)).comp (B x)

theorem covariantDerivative_zero_of_basis
    (B : ActualCoverCoefficients) (F : Model 4 → ActualModelEnd) (x : Model 4)
    (h : ∀ i : Fin 4, covariantDerivative B F (EuclideanSpace.basisFun (Fin 4) ℝ i) x = 0)
    (v : Model 4) : covariantDerivative B F v x = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L := covariantDerivativeLinear B F x
  have hb (i : Fin 4) : L (b i) = 0 := h i
  change L v = 0
  rw [← b.sum_repr v]
  simp only [map_sum,map_smul,hb,smul_zero,Finset.sum_const_zero]

/-- CONDITIONAL exact remaining upstream obligation, NOT an unconditional
GG15 producer. The required curvature-zero proposition is the original
GG13 result still awaiting its actual physical Cartan proof. -/
theorem strictTail_parallel_frame_reduction
    (hz : z ∈ actualStrictTail S p)
    (hflat : ∀ y ∈ actualStrictTail S p, ∀ v w : Model 4,
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) y v w = 0)
    (Q : AdjointModel ≃L[ℝ] AdjointModel) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (GG14Data.ofActual S hS p z hz.1).clockRadius ∧
      fixedNativeBox z δ ⊆ actualStrictTail S p ∧
      SimplyConnectedSpace (fixedNativeBox z δ) ∧
      ContDiffOn ℝ ∞ (producedFrame S hS p z Q.toContinuousLinearMap) (fixedNativeBox z δ) ∧
      producedFrame S hS p z Q.toContinuousLinearMap z = Q.toContinuousLinearMap ∧
      (∀ x ∈ fixedNativeBox z δ,
        (nativeBackwardFourCoordinateFrame S hS p z x Q).comp
          (producedFrame S hS p z Q.toContinuousLinearMap x) = ContinuousLinearMap.id ℝ AdjointModel ∧
        (producedFrame S hS p z Q.toContinuousLinearMap x).comp
          (nativeBackwardFourCoordinateFrame S hS p z x Q) = ContinuousLinearMap.id ℝ AdjointModel) ∧
      (∀ x ∈ fixedNativeBox z δ, ∀ v : Model 4,
        covariantDerivative (actualReferenceCoverCoefficients S hS p)
          (producedFrame S hS p z Q.toContinuousLinearMap) v x = 0) := by
  obtain ⟨δ,hδ,hD,hbox⟩ := actualStrictTail_margin_box S hS p z hz
  let D := GG14Data.ofActual S hS p z hz.1
  have hδD : δ ≤ D.clockRadius := by dsimp [D]; linarith
  have hsub : fixedNativeBox z δ ⊆ fixedNativeBox z D.clockRadius :=
    fixedNativeBox_mono z hδD
  refine ⟨δ,hδ,hδD,?_,fixedNativeBox_simplyConnected z hδ,?_,?_,?_,?_⟩
  · exact (fixedNativeBox_mono z (show δ ≤ 2*δ by linarith)).trans hbox
  · exact (consumeActualTransport S hS p z D Q).native_smooth.mono hsub
  · exact D.initial_value Q.toContinuousLinearMap
  · intro x hx
    exact D.native_backwards x (hsub hx) Q
  · intro x hx v
    exact covariantDerivative_zero_of_basis _ _ x
      (fun i => actual_final_basis_parallel_of_strictTail_curvature S hS p z hz hflat
        Q.toContinuousLinearMap δ hδ hD hbox x hx i) v

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.covariantDerivative_zero_of_basis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.strictTail_parallel_frame_reduction
