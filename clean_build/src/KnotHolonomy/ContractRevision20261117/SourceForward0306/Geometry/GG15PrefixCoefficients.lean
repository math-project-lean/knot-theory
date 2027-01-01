import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15PrefixSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15AffineCurvature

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
local instance prefixCoefficientsEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance prefixCoefficientsEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


def prefixClockLinear (m : ℕ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi (fun i => if i.val < m then ContinuousLinearMap.proj i else 0)

theorem prefixClockLinear_apply (m : ℕ) (a : Fin 4 → ℝ) :
    prefixClockLinear m a = prefixClock a m := by
  ext i
  by_cases hi : i.val < m <;> simp [prefixClockLinear,prefixClock,hi]

def nativePrefixLinear (m : ℕ) : Model 4 →L[ℝ] Model 4 :=
  nativeClockCLE.symm.toContinuousLinearMap.comp
    ((prefixClockLinear m).comp nativeClockCLE.toContinuousLinearMap)

theorem nativePrefixMap_readback (m : ℕ) (x : Model 4) :
    affineNativeMap z (nativePrefixLinear m) x =
      nativeClockHomeomorph z (prefixClock ((nativeClockHomeomorph z).symm x) m) := by
  change z + nativeClockCLE.symm (prefixClockLinear m (nativeClockCLE (x-z))) =
    z + nativeClockCLE.symm (prefixClock (nativeClockCLE (x-z)) m)
  rw [prefixClockLinear_apply]

theorem nativePrefixMap_mem {δ : ℝ} {x : Model 4}
    (hx : x ∈ fixedNativeBox z δ) (m : ℕ) :
    affineNativeMap z (nativePrefixLinear m) x ∈ fixedNativeBox z δ := by
  rw [nativePrefixMap_readback]
  exact ⟨_,prefixClock_mem (fixedNativeBox_inverse_mem hx) m,rfl⟩

/-- All prefix coefficient systems are ordinary affine pullbacks of the SAME
selected original coefficient, not additional SOURCE connection fields. -/
def actualPrefixCoefficients (m : ℕ) : ActualCoverCoefficients :=
  affinePullbackCoefficients (actualReferenceCoverCoefficients S hS p) z
    (nativePrefixLinear m)

theorem actualPrefixCoefficients_curvature
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (m : ℕ) (x : Model 4)
    (hx : x ∈ fixedNativeBox z (GG14Data.ofActual S hS p z hz).clockRadius)
    (v w : Model 4) :
    actualCoverCurvatureOperator (actualPrefixCoefficients S hS p z m) x v w =
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p)
        (affineNativeMap z (nativePrefixLinear m) x)
        (nativePrefixLinear m v) (nativePrefixLinear m w) := by
  let D := GG14Data.ofActual S hS p z hz
  have hpoint := D.native_source (nativePrefixMap_mem z hx m)
  have hB := ((actualReferenceCoverCoefficients_smooth S hS p).contDiffAt
    ((S.atlas.charts p).uniformizing_open.mem_nhds hpoint)).differentiableAt (by simp)
  exact affinePullbackCoefficients_curvature _ z (nativePrefixLinear m) x hB v w

theorem nativePrefixFrame_readback (Q : ActualModelEnd) (m : ℕ) (x : Model 4) :
    nativePrefixFrame S hS p z Q m x =
      nativeFourCoordinateFrame S hS p z
        (affineNativeMap z (nativePrefixLinear m) x,Q) := by
  rw [nativePrefixMap_readback]
  simp only [nativePrefixFrame,prefixFrame,nativeFourCoordinateFrame,
    Homeomorph.symm_apply_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.actualPrefixCoefficients_curvature
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.nativePrefixFrame_readback
