import KnotHolonomy.ContractRevision20261029.ActualNormalWeakGreenData

/-! The original maximal field itself admits genuine rough scalar and
rank-two Green tests on the full normal cover, including the axis. The
patch is chosen before all maximal pairs and cutoffs. The same derivative
tensor still has the original scalar/selfdual source rows. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalRoughGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature NativeNormalChartVolume NativeNormalCoverMetricGram
open ActualSupportedEndSuspension ActualNormalFourSourceL2 ActualNormalCoulombCoefficients
open ActualNormalFrozenWeakTensor ActualNormalWeakGreenData ActualWeakMetricGreen
open ActualMetricGreenLowerCoefficients ActualNormalRankTwoGreen ActualNormalCoverDensity ActualNormalIntrinsicGreen
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalScalarGreenWeight_eq (a b : Fin 4) (z : Model 4) :
    modelScalarGreenWeight (actualAtlasCoverSmoothMetric S hS s) a b z =
      (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z*
        (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹ a b := by
  rw [modelScalarGreenWeight,modelVolumeDensity,actualAtlasCoverSmoothMetric_sqrt_det,
    actualNormalInverseMetric_eq]

theorem actualNormalRankTwoGreenWeight_eq (a c b d : Fin 4) (z : Model 4) :
    modelRankTwoGreenWeight (actualAtlasCoverSmoothMetric S hS s) a c b d z =
      (nu : ℝ)*actualNormalSurfaceDensity nu (S.metricData.surfaceMetrics s) z*
        (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹ a c*
        (actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z)⁻¹ b d := by
  rw [modelRankTwoGreenWeight,modelVolumeDensity,actualAtlasCoverSmoothMetric_sqrt_det,
    actualNormalInverseMetric_eq]

def actualNormalWeakScalarPairing
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (v : Model 4 → AdjointModel) (dv : Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, modelScalarGreenWeight (actualAtlasCoverSmoothMetric S hS s) a b z*
    (inner ℝ (D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) (v z)+
      inner ℝ (actualNormalOneValue T b z) (modelWeakScalarDerivative (referenceCoverCoefficients S hS s) v dv a z))

def actualNormalWeakTwoPairing
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (v : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (dv : Fin 4 → Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ :=
  ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
    modelRankTwoGreenWeight (actualAtlasCoverSmoothMetric S hS s) a c b d z*
      (inner ℝ (D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) (v c d z)+
        inner ℝ (actualNormalOneValue T b z)
          (modelWeakTwoDerivative (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) v dv a c d z))

def actualNormalScalarGreenTests (U : Set (Model 4))
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) : Prop :=
  ∀ (v : Model 4 → AdjointModel) (dv : Fin 4 → Model 4 → AdjointModel),
    (∀ out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (v z) out)) →
    (∀ a out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (dv a z) out)) →
    (∀ a out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, ASDDomains.coefficientBasis.repr (dv a z) out*test z) =
        -(∫ z, ASDDomains.coefficientBasis.repr (v z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a))) →
    ∀ (chi : Model 4 → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi → tsupport chi ⊆ U →
      Integrable (fun z => chi z*actualNormalWeakScalarPairing S hS s T D v dv z) ∧
      Integrable (fun z => ∑ a : Fin 4, ∑ b : Fin 4,
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
          modelScalarGreenWeight (actualAtlasCoverSmoothMetric S hS s) a b z*inner ℝ (actualNormalOneValue T b z) (v z)) ∧
      (∫ z, chi z*actualNormalWeakScalarPairing S hS s T D v dv z) =
        -(∫ z, ∑ a : Fin 4, ∑ b : Fin 4,
          fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
            modelScalarGreenWeight (actualAtlasCoverSmoothMetric S hS s) a b z*inner ℝ (actualNormalOneValue T b z) (v z))

def actualNormalRankTwoGreenTests (U : Set (Model 4))
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) : Prop :=
  ∀ (v : Fin 4 → Fin 4 → Model 4 → AdjointModel) (dv : Fin 4 → Fin 4 → Fin 4 → Model 4 → AdjointModel),
    (∀ c d out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (v c d z) out)) →
    (∀ a c d out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (dv a c d z) out)) →
    (∀ a c d out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, ASDDomains.coefficientBasis.repr (dv a c d z) out*test z) =
        -(∫ z, ASDDomains.coefficientBasis.repr (v c d z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a))) →
    ∀ (chi : Model 4 → ℝ), ContDiff ℝ ∞ chi → HasCompactSupport chi → tsupport chi ⊆ U →
      Integrable (fun z => chi z*actualNormalWeakTwoPairing S hS s T D v dv z) ∧
      Integrable (fun z => ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
          modelRankTwoGreenWeight (actualAtlasCoverSmoothMetric S hS s) a c b d z*
            inner ℝ (actualNormalOneValue T b z) (v c d z)) ∧
      (∫ z, chi z*actualNormalWeakTwoPairing S hS s T D v dv z) =
        -(∫ z, ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
            modelRankTwoGreenWeight (actualAtlasCoverSmoothMetric S hS s) a c b d z*
              inner ℝ (actualNormalOneValue T b z) (v c d z))

theorem actualNormalWeakGreen_of_data
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hdata : actualNormalOneWeakGreenData S hS s U T D) :
    actualNormalScalarGreenTests S hS s U T D ∧ actualNormalRankTwoGreenTests S hS s U T D := by
  have hB : ∀ z ∈ U, ∀ x y w,
      inner ℝ (referenceCoverCoefficients S hS s z w x) y+
        inner ℝ x (referenceCoverCoefficients S hS s z w y)=0 :=
    fun z hz x y w => (referenceCoverCoefficients_condition S hS s).2.1 z (hUc hz) w x y
  constructor
  · intro v dv hv hdv hwv chi hchi hc hs
    simpa only [actualNormalWeakPartialVector_covariant,actualNormalWeakScalarPairing] using
      actualWeakMetricScalarGreen U hU ASDDomains.coefficientBasis (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) hB (actualNormalOneValue T) (actualNormalWeakPartialVector S hS s T D)
        v dv hdata.1 hdata.2.1 hv hdv hdata.2.2 hwv chi hchi hc hs
  · intro v dv hv hdv hwv chi hchi hc hs
    simpa only [actualNormalWeakPartialVector_covariant,actualNormalWeakTwoPairing] using
      actualWeakMetricRankTwoGreen U hU ASDDomains.coefficientBasis (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) hB (actualNormalOneValue T) (actualNormalWeakPartialVector S hS s T D)
        v dv hdata.1 hdata.2.1 hv hdv hdata.2.2 hwv chi hchi hc hs

/-- This supplies rough Green tests from the original maximal graph.
The target weak data are universally quantified test functions; they are
not additional assumptions about the original unknown or its source. -/
theorem actualMaximalNormalFullCover_rough_Green
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (z0 : Model 4) (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P, IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          actualNormalScalarGreenTests S hS s V T D ∧ actualNormalRankTwoGreenTests S hS s V T D ∧
          ∀ row, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
              circle0 side anchor u w chi chiTime row z =
              actualCoulombTargetSign row • normalFourJetReadout S s z0 z
                (actualNormalTensorFrozenArray S s z0 (D z)) row := by
  obtain ⟨V,hV,hzV,hVU,hdata⟩ := actualMaximalNormalFullCover_weak_Green_data S hS s
    circle0 side anchor z0 U hU hUc hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hs
  dsimp only
  obtain ⟨D,hD,hd,hsource⟩ := hdata u w chi chiTime hchi hchiTime hcompact huw hs
  have hgreen := actualNormalWeakGreen_of_data S hS s V hV (hVU.trans hUc) _ D hd
  exact ⟨D,hD,hgreen.1,hgreen.2,hsource⟩

#print axioms actualNormalScalarGreenWeight_eq
#print axioms actualNormalWeakGreen_of_data
#print axioms actualMaximalNormalFullCover_rough_Green
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalRoughGreen
end
