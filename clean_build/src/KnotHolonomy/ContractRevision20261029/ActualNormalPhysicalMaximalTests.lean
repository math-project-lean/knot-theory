import KnotHolonomy.ContractRevision20261029.ActualPhysicalMaximalWeakPairing
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTestJets

/-! Every compact normal one-form test on the supplied actual off-axis
patch is realized by a physical test for the ORIGINAL maximal graph.
The patch and test are chosen before the rough maximal pair or cutoff.
The same test retains its reference/Levi-Civita first jet, both actual
metric-volume pairings are L1, and their full-source integrals agree.

This is the physical-test bridge for normal weak equations. The pullback
of the rough unknown, conversion of these integrals to the normal-volume
weak PDE, axis removal and elliptic H1 gain remain separate obligations. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalMaximalTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFredholm NativeCanonicalNormalTensor NativeEndParameterGeometry
open NativeOrbifoldBaseDifferential NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open ActualSupportedEndSuspension ActualCompactEndChartTests
open ActualNormalPhysicalTestJets ActualPhysicalMaximalWeakPairing

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Geometry supplies the test patch first. Every prescribed compact
normal test is then one fixed physical test, valid for every original
maximal pair and every admissible compact time cutoff. -/
theorem exists_actualNormalPhysicalMaximalTests
    (s : Completion.Surface d) (side : Bool)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hztail : coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (z₀ : Circle) (anchor : physicalEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ U : Set (Model 4), IsOpen U ∧ z.val ∈ U ∧
      U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
        ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
        ∃ (a : CovariantTensor S.bundle 1) (ha : SmoothTensor AdjointModel a),
          ∃ (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
            (hCend : C ⊆ physicalEndOpen S.completion side)
            (hsupp : ∀ q, q ∉ C → a q = 0),
            C ⊆ actualPhysicalTailSet S side ∧
            C = (coverBaseExtension S.bundle (S.atlas.charts s)
              (coverPoint nu (S.atlas.charts s).chart z)) '' tsupport T ∧
            (∀ y : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
              y.val ∈ U →
              nativeNormalTensorPullback S s a y.val = T y.val ∧
              nativeNormalTensorPullback S s
                (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val a ha) y.val =
                actualReferenceCoverCovariantTensor S hS s T y.val) ∧
            ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
              (chi chiTime : ℝ → ℝ),
              (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime →
              HasCompactSupport chi →
              (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) z₀
                (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
              tsupport chi ⊆ Ioi (1 : ℝ) →
              IntegrableOn
                (actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi)
                (actualPhysicalTailSet S side) S.measure ∧
              IntegrableOn (actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime)
                (actualPhysicalTailSet S side) S.measure ∧
              (∫ q in actualPhysicalTailSet S side,
                actualPhysicalTransposePairing S hS z₀ side anchor a ha C hC hCend hsupp u chi q
                  ∂S.measure) =
              ∫ q in actualPhysicalTailSet S side,
                actualPhysicalSourcePairing S z₀ side anchor a u w chi chiTime q ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨U,hU,hzU,hUoff,hreal⟩ :=
    exists_actualNormalPhysicalEndTestJets S hS s side z hztail
  refine ⟨U,hU,hzU,hUoff,?_⟩
  intro T hT hTc hTs
  obtain ⟨a,ha,C,hC,hCtail,hsupp,himage,hjets⟩ := hreal 1 T hT hTc hTs
  have hCend : C ⊆ physicalEndOpen S.completion side :=
    hCtail.trans (actualPhysicalTailSet_subset_end S side)
  refine ⟨a,ha,C,hC,hCend,hsupp,hCtail,himage,hjets,?_⟩
  intro u w chi chiTime hchi hchiTime hcchi huw hs
  have hint := actualPhysicalMaximal_pairings_integrable S hS z₀ side anchor a ha C hC hCend
    hsupp u w chi chiTime hchi hchiTime hcchi
  exact ⟨hint.1,hint.2,actualMaximalGraph_physicalWeak_integral S hS z₀ side anchor a ha C hC
    hCend hsupp u w chi chiTime hchi hchiTime hcchi huw hs⟩

#print axioms exists_actualNormalPhysicalMaximalTests
end KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalMaximalTests
end
