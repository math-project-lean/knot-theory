import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixCoefficients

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
local instance prefixDefectEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance prefixDefectEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


theorem affineNativeMap_smooth (z : Model 4) (L : Model 4 →L[ℝ] Model 4) :
    ContDiff ℝ ∞ (affineNativeMap z L) := by
  change ContDiff ℝ ∞ (fun x : Model 4 => z + L (x-z))
  exact contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))

theorem actualPrefixCoefficients_smooth
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (m : ℕ) :
    ContDiffOn ℝ ∞ (actualPrefixCoefficients S hS p z m)
      (fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius) := by
  let D := GG14Data.ofActual S hS p z hz
  have hp : ContDiffOn ℝ ∞
      (fun x => actualReferenceCoverCoefficients S hS p
        (affineNativeMap z (nativePrefixLinear m) x))
      (fixedNativeBox z D.clockRadius) :=
    (actualReferenceCoverCoefficients_smooth S hS p).comp
      (affineNativeMap_smooth z (nativePrefixLinear m)).contDiffOn
      (fun x hx => D.native_source (nativePrefixMap_mem z hx m))
  have h := hp.clm_comp (contDiffOn_const (c := nativePrefixLinear m))
  exact h

/-- Every intermediate ACTUAL prefix frame has the original curvature
forcing on the corresponding projected tangent slots, not a new flatness datum. -/
theorem actual_prefix_frame_curvature_defect
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (Q : ActualModelEnd) (m : ℕ)
    (x : Model 4) (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (v w : Model 4) :
    covariantDerivative (actualPrefixCoefficients S hS p z m)
        (covariantDerivative (actualPrefixCoefficients S hS p z m)
          (nativePrefixFrame S hS p z Q m) w) v x -
      covariantDerivative (actualPrefixCoefficients S hS p z m)
        (covariantDerivative (actualPrefixCoefficients S hS p z m)
          (nativePrefixFrame S hS p z Q m) v) w x =
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p)
        (affineNativeMap z (nativePrefixLinear m) x)
        (nativePrefixLinear m v) (nativePrefixLinear m w)).comp
        (nativePrefixFrame S hS p z Q m x) := by
  let D := GG14Data.ofActual S hS p z hz
  have h := covariantDerivative_commutator
    (actualPrefixCoefficients S hS p z m) (nativePrefixFrame S hS p z Q m)
    D.native_open (actualPrefixCoefficients_smooth S hS p z hz m)
    (actual_nativePrefixFrame_smooth S hS p z hz Q m) x hx v w
  rw [actualPrefixCoefficients_curvature S hS p z hz m x hx v w] at h
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actualPrefixCoefficients_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actual_prefix_frame_curvature_defect
