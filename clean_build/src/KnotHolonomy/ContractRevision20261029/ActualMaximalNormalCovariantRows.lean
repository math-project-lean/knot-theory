import KnotHolonomy.ContractRevision20261029.ActualNormalFrozenWeakTensor

/-! One and the same original normal covariant weak tensor satisfies both
the corrected-coordinate weak derivative equations and the actual signed
scalar/self-dual source rows. Geometry chooses the patch before every
maximal pair and cutoff; no weak derivative or source identity is input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalNormalCovariantRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open ActualSupportedEndSuspension ActualRoughEndNormalL2 ActualSignedNormalCoulombData
open ActualNormalCoulombCoefficients ActualNormalCoulombValueL2 ActualNormalFourSourceL2
open ActualNormalLowerCoefficientOperators ActualNormalWeakCovariantTensor
open ActualNormalFrozenWeakTensor ActualMaximalNormalWeakSource
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualNormalUnfrozenPartial_weak
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (V : Set (Model 4))
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (hG : ∀ j out d, MemLp (G j out d) 2 volume)
    (hT : ∀ j out, LocallyL2 V (actualNormalFrozenScalarCoefficient S s z0 j out T))
    (hweak : ∀ j out d (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ V → (∫ z, G j out d z*test z) =
        -(∫ z, actualNormalFrozenScalarCoefficient S s z0 j out T z*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)))
    (l : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
    (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (htc : HasCompactSupport test)
    (hts : tsupport test ⊆ V) :
    (∫ z, actualNormalUnfrozenPartial S s z0 G l out d z*test z) =
      -(∫ z, ASDDomains.coefficientBasis.repr
        (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)) out *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  have hIG (j : Fin 4) : Integrable (fun z => G j out d z*test z) :=
    (hG j out d).integrable_mul (htest.continuous.memLp_of_hasCompactSupport htc : MemLp test 2 volume)
  have hIT (j : Fin 4) : Integrable (fun z =>
      actualNormalFrozenScalarCoefficient S s z0 j out T z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
    apply nativeLocalL2_testPairing_integrable V _ (hT j out) (tsupport test) htc hts _
      ((htest.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  simp_rw [actualNormalUnfrozenPartial, actualNormalCoordinate_frozen_inverse S s z0 hz0 T l out,
    Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (hIG j).const_mul _),
    integral_finsetSum _ (fun j _ => (hIT j).const_mul _)]
  simp_rw [integral_const_mul,hweak _ out d test htest htc hts,mul_neg,Finset.sum_neg_distrib]

theorem actualMaximalNormalFullCover_covariant_rows
    (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P : Set (Model 4), IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          (∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
            (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, (ASDDomains.coefficientBasis.repr (D z
                ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j]) out -
                ASDDomains.coefficientBasis.repr
                  (actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
                    (referenceCoverCoefficients S hS s) d j z (T z)) out)*test z) =
                  -(∫ z, ASDDomains.coefficientBasis.repr
                    (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) out *
                      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d))) ∧
          ∀ r, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            actualSignedEndNormalFourSource S s z0 (if side then 1 else -1)
              circle0 side anchor u w chi chiTime r z =
              actualCoulombTargetSign r • normalFourJetReadout S s z0 z
                (actualNormalTensorFrozenArray S s z0 (D z)) r := by
  obtain ⟨V,hV,hzV,hVU,hsource⟩ := actualMaximalNormalFullCover_weak_source S hS circle0 side anchor
    s z0 U hU hUcover hz0
  have hVc := hVU.trans hUcover
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi
  dsimp only
  obtain ⟨G,hG,hweak,hrows⟩ := hsource u w chi chiTime hchi hchiTime hcompact huw hschi
  let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
    circle0 side anchor u chi)
  have hc : (if side then (1 : ℝ) else -1)*(if side then (1 : ℝ) else -1)=1 := by
    cases side <;> norm_num
  have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  refine ⟨actualNormalFrozenWeakTensor S hS s z0 T G,?_,?_,?_⟩
  · intro P hP hPV
    exact actualNormalWeakFirstTensor_compact_memLp S hS s T _
      (actualNormalUnfrozenPartial_memLp S s z0 G hG) P hP (hPV.trans hVc)
      (actualSignedBoundarySuspension_normal_compact_memLp S hS s _ hc circle0 side anchor
        u chi hchiC hcompact P hP (hPV.trans hVc))
  · intro j out d test htest htc hts
    simpa only [T,actualNormalFrozenWeakTensor,actualNormalWeakFirstTensor_corrected_coefficient] using
      actualNormalUnfrozenPartial_weak S s z0 (hUcover hz0) V T G hG
        (fun j out => actualSignedNormalValue_locallyL2 S hS s z0 _ hc circle0 side anchor
          u chi hchiC hcompact V hVc out j) hweak j out d test htest htc hts
  · intro r
    filter_upwards [ae_all_iff.mpr (hrows r)] with z hz
    intro hzV
    apply ASDDomains.coefficientBasis.repr.injective
    ext out
    rw [actualNormalFrozenWeakTensor_row_coefficient S hS s z0 (hUcover hz0) T G z r out]
    exact hz out hzV

#print axioms actualNormalUnfrozenPartial_weak
#print axioms actualMaximalNormalFullCover_covariant_rows
end KnotHolonomy.ContractRevision20261029.ActualMaximalNormalCovariantRows
end
