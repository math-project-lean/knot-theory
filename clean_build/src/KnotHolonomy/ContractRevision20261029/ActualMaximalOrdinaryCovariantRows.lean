import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakTensorRows

/-! The original ordinary maximal graph supplies one genuine covariant
weak tensor and its full scalar/self-dual source rows. The patch precedes
all maximal pairs and all frozen points; no derivative or source equation
is assumed. The fixed reference connection and every LC term are kept. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryCovariantRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFredholm NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open ActualOrdinaryFourRowReadout ActualOrdinaryRowFormalIdentification
open ActualMaximalOrdinaryFormalPatch ActualMaximalOrdinaryWeakPartials
open ActualOrdinaryWeakCovariantTensor ActualOrdinaryFrozenWeakPartials ActualOrdinaryWeakTensorRows
open ActualFiniteWeakSourceIdentification ActualFormalTransposeFiniteFlux
open ActualSupportedEndSuspension ActualSupportedEndSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualMaximalOrdinaryTail_covariant_rows
    (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ V : Set (Model 4), IsOpen V ∧ extChartAt (𝓡 4) q q ∈ V ∧
      V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ V, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P : Set (Model 4), IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          (∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
            (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, (ASDDomains.coefficientBasis.repr (D z
                ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j]) out -
                ASDDomains.coefficientBasis.repr (actualOrdinaryRemainderLinear S q z d j
                  (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z)) out) * test z) =
                -(∫ z, tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out z *
                  fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d))) ∧
          ∀ (z0 : Model 4), z0 ∈ (extChartAt (𝓡 4) q).target →
            ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
              ∀ (r : Fin 4) (out : Fin ASDDomains.coefficientDimension),
                actualOrdinaryScalarSourceRows S q z0
                  (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
                  (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime)
                  r out z =
                ASDDomains.coefficientBasis.repr
                  (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
                    (fun a b => D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,
                      EuclideanSpace.basisFun (Fin 4) ℝ b]) r) out := by
  obtain ⟨U,hU,hqU,hUQ,hUtail,hformal⟩ :=
    exists_actualMaximalOrdinaryFormalPatch S hS circle0 side anchor q hqtail
  obtain ⟨W,hW,hqW,hWQ,hWtail,hparts⟩ :=
    actualMaximalOrdinaryTail_weak_partials S hS circle0 side anchor q hqtail
  let V := U ∩ W
  have hV : IsOpen V := hU.inter hW
  have hVU : V ⊆ U := inter_subset_left
  have hVW : V ⊆ W := inter_subset_right
  have hVQ : V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q := hVU.trans hUQ
  refine ⟨V,hV,⟨hqU,hqW⟩,hVQ,(fun z hz => hUtail z hz.1),?_⟩
  intro u w chi chiTime hchi hchiTime hc huw hs
  dsimp only
  obtain ⟨G,hvalue,hG,hweak⟩ := hparts u w chi chiTime hchi hchiTime hc huw hs
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  refine ⟨actualOrdinaryWeakFirstTensor S q T G,?_,?_,?_⟩
  · intro P hP hPV
    exact actualOrdinaryWeakFirstTensor_compact_memLp S q T G hG P hP (hPV.trans hVQ)
      (fun j out => hvalue j out P hP (hPV.trans hVW))
  · intro j out d test htest htc hts
    dsimp only [T]
    simpa only [actualOrdinaryWeakFirstTensor_corrected_coefficient] using
      hweak j out d test htest htc (hts.trans hVW)
  · intro z0 hz0
    have hcSign : (if side then (1 : ℝ) else -1)*(if side then (1 : ℝ) else -1)=1 := by
      cases side <;> norm_num
    have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
    let f := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
      actualOrdinaryFrozenScalarValue S q z0 T i.1 i.2
    let Gf := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
      actualOrdinaryFrozenPartial S q z0 G i.1 i.2
    have hf (i : Fin 4 × Fin ASDDomains.coefficientDimension) : LocallyL2 V (f i) := by
      intro P hP hPV
      exact actualSignedBoundarySuspension_ordinary_locallyL2 S hS q z0 _ hcSign circle0 side anchor
        u chi hchiC hc i.1 i.2 P hP (hPV.trans hVQ)
    have hGf (i : Fin 4 × Fin ASDDomains.coefficientDimension) (d : Fin 4) : LocallyL2 V (Gf i d) := by
      intro P hP hPV
      exact (actualOrdinaryFrozenPartial_memLp S q z0 G hG i.1 i.2 d).mono_measure Measure.restrict_le_self
    have hgfweak (i : Fin 4 × Fin ASDDomains.coefficientDimension) (d : Fin 4)
        (test : Model 4 → ℝ) (htest : ContDiff ℝ ∞ test) (htc : HasCompactSupport test)
        (hts : tsupport test ⊆ V) :
        (∫ z, Gf i d z*test z) = -(∫ z, f i z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) :=
      actualOrdinaryFrozenPartial_weak S q z0 W T G hG hvalue hweak i.1 i.2 d test htest htc (hts.trans hVW)
    have hrow (r : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
        ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
          actualOrdinaryScalarSourceRows S q z0
            (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
            (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime) r out z =
          finiteWeakFirstOrderValue
            (fun i => actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
            (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2) f Gf z := by
      let a := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
        actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2
      let b := fun (i : Fin 4 × Fin ASDDomains.coefficientDimension) =>
        actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2
      let source := actualOrdinaryScalarSourceRows S q z0
        (actualSignedEndScalarSource S (if side then 1 else -1) side anchor u w chi chiTime)
        (actualSignedEndTwoSource S (if side then 1 else -1) circle0 side anchor u w chi chiTime) r out
      have ha (i : Fin 4 × Fin ASDDomains.coefficientDimension) (d : Fin 4) : ContDiffOn ℝ ∞ (a i d) V :=
        (actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d).mono hVQ
      have hb (i : Fin 4 × Fin ASDDomains.coefficientDimension) : ContinuousOn (b i) V :=
        (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn.mono hVQ
      have hsource : LocallyL2 V source := by
        intro P hP hPV
        exact actualSignedEndSource_ordinary_rows_locallyL2 S hS q z0 _ hcSign circle0 side anchor
          u w chi chiTime hchi hchiTime hc r out P hP (hPV.trans hVQ)
      apply finiteWeakFirstOrder_source_ae V hV a ha b f hb Gf hf hGf
        (EuclideanSpace.basisFun (Fin 4) ℝ) hgfweak source hsource
      intro psi hpsi hpc hps
      exact finiteFormalTranspose_weak_flux V hV a ha b f hb hf source hsource
        (EuclideanSpace.basisFun (Fin 4) ℝ) psi hpsi hpc hps
        (hformal z0 hz0 u w chi chiTime hchi hchiTime hc huw hs r out psi hpsi hpc (hps.trans hVU))
    filter_upwards [ae_all_iff.mpr (fun r => ae_all_iff.mpr (hrow r))] with z hz
    intro hzV r out
    rw [actualOrdinaryWeakFirstTensor_row_coefficient S q z0 hz0 T G z (hVQ hzV) r out]
    exact hz r out hzV

#print axioms actualMaximalOrdinaryTail_covariant_rows
end KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryCovariantRows
end
