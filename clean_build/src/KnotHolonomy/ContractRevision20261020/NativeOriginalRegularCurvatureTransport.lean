import KnotHolonomy.ContractRevision20261020.NativeOriginalCurvatureScalarEnergy
import KnotHolonomy.ContractRevision20261020.NativePhysicalCurvatureUniqueness

/-! The original physical relation fixes one curvature class. Every actual
representative of that SAME class inherits ASD and the literal original
kappa integral. In particular a later regular representative can be used
for the pointwise axis relation without changing any physical number. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261020.NativeOriginalRegularCurvatureTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open NativeCanonicalSolutionCurvature NativeOriginalSolutionCurvature
open NativeOriginalASDCurvature NativeOriginalCurvatureScalarEnergy
open NativePhysicalCurvatureUniqueness

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)
local instance nativeRegularCurvatureMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

include hμ hm

theorem originalPhysicalCurvature_asd
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val F) :
    ∀ᵐ x ∂μ, ASDClosedGraph.selfDualPart E g F x = 0 := by
  have heq := originalCurvatureRepresents_ae_unique E J atlas g μ Aref Dref m hμ u.val
    (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) F
    (canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u) hF
  filter_upwards [heq,
    canonicalOriginalSolutionCurvature_asd E J atlas g μ Aref Dref m hμ hm u]
      with q heq hq
  simpa only [ASDClosedGraph.selfDualPart, heq] using hq

theorem originalPhysicalCurvature_kappa_integral_eq_canonical
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val F) :
    (∫ q, ASDClosedGraph.curvatureKappaDensity E g F q ∂μ) =
      ∫ q, ASDClosedGraph.curvatureKappaDensity E g
        (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) q ∂μ := by
  apply integral_congr_ae
  exact curvatureKappaDensity_ae_congr E g μ F _
    (originalCurvatureRepresents_ae_unique E J atlas g μ Aref Dref m hμ u.val F _ hF
      (canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u))

theorem originalPhysicalCurvature_kappa_integrable_of_global_estimates
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val F)
    (ha : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)) 4 μ)
    (hFref : Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) μ) :
    Integrable (ASDClosedGraph.curvatureKappaDensity E g F) μ := by
  have heq := originalCurvatureRepresents_ae_unique E J atlas g μ Aref Dref m hμ u.val
    (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) F
    (canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u) hF
  exact (canonicalOriginalSolutionCurvature_kappa_integrable_of_global_estimates
    E J atlas g μ Aref Dref m hμ hm u ha hFref).congr
      (curvatureKappaDensity_ae_congr E g μ _ F heq)

theorem originalRegularCurvature_same_physical_payload
    (u : ASDClosedGraph.OriginalSolution E J atlas g μ Aref Dref m)
    (F : ASDClosedGraph.TwoForm E)
    (hF : ∀ᵐ q ∂μ,
      canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u q = F q)
    (ha : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u.val)) 4 μ)
    (hFref : Integrable (fun q => ‖ASDDomains.nativeTensorCoefficient E J g
      (fun p => (referenceCurvature E J atlas g μ Aref Dref m u p).toContinuousMultilinearMap)
      q‖^2) μ) :
    ASDClosedGraph.OriginalCurvatureRepresents E J atlas g μ Aref Dref m u.val F ∧
      (∀ᵐ x ∂μ, ASDClosedGraph.selfDualPart E g F x = 0) ∧
      Integrable (ASDClosedGraph.curvatureKappaDensity E g F) μ ∧
      (∫ q, ASDClosedGraph.curvatureKappaDensity E g F q ∂μ) =
        ∫ q, ASDClosedGraph.curvatureKappaDensity E g
          (canonicalOriginalSolutionCurvature E J atlas g μ Aref Dref hμ m hm u) q ∂μ := by
  have hrep := (originalCurvatureRepresents_ae_congr E J atlas g μ Aref Dref m u.val _ F hF).mp
    (canonicalOriginalSolutionCurvature_represents E J atlas g μ Aref Dref hμ m hm u)
  exact ⟨hrep,
    originalPhysicalCurvature_asd E J atlas g μ Aref Dref m hμ hm u F hrep,
    originalPhysicalCurvature_kappa_integrable_of_global_estimates
      E J atlas g μ Aref Dref m hμ hm u F hrep ha hFref,
    originalPhysicalCurvature_kappa_integral_eq_canonical
      E J atlas g μ Aref Dref m hμ hm u F hrep⟩

end KnotHolonomy.ContractRevision20261020.NativeOriginalRegularCurvatureTransport
