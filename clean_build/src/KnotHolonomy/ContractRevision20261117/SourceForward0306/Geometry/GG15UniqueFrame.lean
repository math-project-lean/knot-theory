import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15UniqueStage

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
local instance uniqueFrameEndGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance uniqueFrameEndSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)


/-- Any actual comparison parallel frame with the same basepoint value
equals the specific sequential producer. This uses no Cartan0 hypothesis. -/
theorem comparison_parallel_frame_eq_produced
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (δ : ℝ) (hδ : 0 < δ)
    (hδD : δ ≤ (GG14Data.ofActual S hS p z hz).clockRadius)
    (Q : ActualModelEnd) (G : Model 4 → ActualModelEnd)
    (hG : ContDiffOn ℝ ∞ G (fixedNativeBox z δ))
    (hparallel : ∀ x ∈ fixedNativeBox z δ, ∀ v : Model 4,
      covariantDerivative (actualReferenceCoverCoefficients S hS p) G v x = 0)
    (hbase : G z = Q) : EqOn G (producedFrame S hS p z Q) (fixedNativeBox z δ) := by
  intro x hx
  rcases hx with ⟨a,ha,rfl⟩
  have hs (k : Fin 4) := comparison_parallel_frame_stage S hS p z hz δ hδ hδD
    G hG hparallel a ha k
  have hz0 : coordinateVertex z a 0 = z := by simp [coordinateVertex]
  have h0 : G (coordinateVertex z a 1) = (coordinateStepFactor S hS p z a 0).comp Q := by
    have h := hs 0
    change G (coordinateVertex z a 1) =
      (coordinateStepFactor S hS p z a 0).comp (G (coordinateVertex z a 0)) at h
    rw [hz0,hbase] at h
    exact h
  have h1 : G (coordinateVertex z a 2) = (coordinateStepFactor S hS p z a 1).comp
      (G (coordinateVertex z a 1)) := hs 1
  have h2 : G (coordinateVertex z a 3) = (coordinateStepFactor S hS p z a 2).comp
      (G (coordinateVertex z a 2)) := hs 2
  have h3 : G (coordinateVertex z a 4) = (coordinateStepFactor S hS p z a 3).comp
      (G (coordinateVertex z a 3)) := hs 3
  simp only [producedFrame,nativeFourCoordinateFrame,Homeomorph.symm_apply_apply]
  rw [← coordinateVertex_eq_nativeClockMap,h3,h2,h1,h0]
  rfl

theorem comparison_parallel_frame_unique
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (δ : ℝ) (hδ : 0 < δ)
    (hδD : δ ≤ (GG14Data.ofActual S hS p z hz).clockRadius)
    (Q : ActualModelEnd) (G H : Model 4 → ActualModelEnd)
    (hG : ContDiffOn ℝ ∞ G (fixedNativeBox z δ))
    (hH : ContDiffOn ℝ ∞ H (fixedNativeBox z δ))
    (hGp : ∀ x ∈ fixedNativeBox z δ, ∀ v : Model 4,
      covariantDerivative (actualReferenceCoverCoefficients S hS p) G v x = 0)
    (hHp : ∀ x ∈ fixedNativeBox z δ, ∀ v : Model 4,
      covariantDerivative (actualReferenceCoverCoefficients S hS p) H v x = 0)
    (hG0 : G z = Q) (hH0 : H z = Q) : EqOn G H (fixedNativeBox z δ) := by
  have hg := comparison_parallel_frame_eq_produced S hS p z hz δ hδ hδD Q G hG hGp hG0
  have hh := comparison_parallel_frame_eq_produced S hS p z hz δ hδ hδD Q H hH hHp hH0
  intro x hx
  exact (hg hx).trans (hh hx).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.comparison_parallel_frame_eq_produced
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15Transport.comparison_parallel_frame_unique
