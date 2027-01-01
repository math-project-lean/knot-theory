import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeIntegral
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryMetricWeakUniqueness
import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryFullSource

set_option synthInstance.maxHeartbeats 1000000

/-! The SAME actual ordinary covariant tensor has its genuine physical
time contraction. Original physical weak time and original metric Green
are compared, then compact-test uniqueness is applied. The geometry
patch precedes all original maximal pairs and true time cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeD
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry NativeFredholm
open ActualOrdinaryChartCoefficients ActualOrdinaryWeakCovariantTensor ActualOrdinaryWeakGreenData
open ActualOrdinaryTimeGreen ActualOrdinaryEndFrame ActualOrdinaryMetricWeakUniqueness
open ActualOrdinaryGreenLowerCoefficients ActualParallelTimeTestAlgebra ActualNormalLowerL2
open ActualBoundarySuspensionOrdinaryTimeIntegral ActualRoughEndNormalL2 ActualSupportedEndSuspension
open ActualOrdinaryLowerRows ActualMaximalOrdinaryFullSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

include hS in
theorem actualSignedBoundarySuspension_ordinary_scalar_locallyL2
    (q : ASDGeometry.Complement S.completion)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hc : HasCompactSupport chi)
    (b : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) q)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
        q (fun _ => b) out) := by
  have hsign : (if side then (1 : ℝ) else -1)*(if side then 1 else -1)=1 := by cases side <;> norm_num
  obtain ⟨hm,hLp⟩ := actualSignedBoundaryInput_measurable_memLp S hS _ hsign side u chi hchi hc
  exact actualRoughEnd_chartCoefficient_locallyL2 S hS circle0 side anchor _ hm hLp q (fun _ => b) out

include hS in
theorem actualOrdinaryTimeContraction_compact_memLp
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U)
    (hD : MemLp D 2 (volume.restrict P)) (b : Fin 4) :
    MemLp (fun z => D z ![actualOrdinaryEndFrame S circle0 side anchor q z 0,
      EuclideanSpace.basisFun (Fin 4) ℝ b]) 2 (volume.restrict P) := by
  have he : (fun z => D z ![actualOrdinaryEndFrame S circle0 side anchor q z 0,
      EuclideanSpace.basisFun (Fin 4) ℝ b]) = fun z =>
      ∑ a : Fin 4, actualOrdinaryEndFrame S circle0 side anchor q z 0 a •
        D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] :=
    funext (fun z => modelTwoTensor_firstSlot_basis (D z) _ _)
  rw [he]
  apply memLp_finsetSum
  intro a _
  let f := fun z => D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]
  have hf : MemLp f 2 (volume.restrict P) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
      ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]).comp_memLp' hD
  have hX : ContinuousOn (fun z => actualOrdinaryEndFrame S circle0 side anchor q z 0 a) P := by
    intro z hz
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) a).continuous.continuousAt.comp
      (actualOrdinaryEndFrame_contDiffAt S hS circle0 side anchor q z (hUQ (hPU hz)).1
        (hUtail z (hPU hz)) 0).continuousAt).continuousWithinAt
  exact actualCompactContinuous_clm_memLp P hP
    (fun z => actualOrdinaryEndFrame S circle0 side anchor q z 0 a •
      ContinuousLinearMap.id ℝ AdjointModel) f (hX.smul continuousOn_const) hf

include hS in
theorem actualBoundarySuspension_ordinary_timeD_of_tests
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hdata : actualOrdinaryOneWeakGreenData S q U
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) D)
    (htime : ∀ T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel,
      ContDiff ℝ ∞ T → HasCompactSupport T → tsupport T ⊆ U →
      Integrable (actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T) ∧
      Integrable (actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T) ∧
        (∫ z, actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T z) =
          -(∫ z, actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T z)) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ b : Fin 4,
      D z ![actualOrdinaryEndFrame S circle0 side anchor q z 0,EuclideanSpace.basisFun (Fin 4) ℝ b] =
        actualOrdinaryOneValue S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime) b z := by
  let A := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  let beta := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime
  let M := fun b z => D z ![actualOrdinaryEndFrame S circle0 side anchor q z 0,
    EuclideanSpace.basisFun (Fin 4) ℝ b]-actualOrdinaryOneValue S q beta b z
  have hcTime : HasCompactSupport chiTime := by
    have he : deriv chi=chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hc.deriv
  have hM (b P) (hP : IsCompact P) (hPU : P ⊆ U) : MemLp (M b) 2 (volume.restrict P) := by
    apply MemLp.sub
    · exact actualOrdinaryTimeContraction_compact_memLp S hS circle0 side anchor q U hUQ hUtail
        D P hP hPU (hD P hP hPU) b
    · exact actualOrdinaryTensorCoefficient_memLp S q beta (fun _ => b) P hP (hPU.trans hUQ)
        (fun out => actualSignedBoundarySuspension_ordinary_scalar_locallyL2 S hS circle0 side anchor q
          u chiTime hchiTime hcTime b out P hP (hPU.trans hUQ))
  have hweak (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      (hT : ContDiff ℝ ∞ T) (hTc : HasCompactSupport T) (hTs : tsupport T ⊆ U) :
      (∫ z, ∑ b : Fin 4, ∑ d : Fin 4, ordinaryScalarGreenWeight S.metricData.metric q b d z *
        inner ℝ (M b z) (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d)))=0 := by
    have hg := actualOrdinaryWeakData_timeGreen S circle0 side anchor hS q U hU hUQ hUtail
      A D hdata T hT hTc hTs
    have ht := htime T hT hTc hTs
    have he (z) : (∑ b : Fin 4, ∑ d : Fin 4, ordinaryScalarGreenWeight S.metricData.metric q b d z *
        inner ℝ (M b z) (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d))) =
        actualOrdinaryTimeGreenPairing S circle0 side anchor q A D T z -
          (actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T z +
            actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T z) := by
      simp only [actualOrdinaryTimeGreenPairing,actualOrdinarySuspensionTimeValueIntegrand,
        actualOrdinarySuspensionTimeTestIntegrand,M,A,beta,inner_sub_left,mul_sub,mul_add,
        Finset.sum_sub_distrib,Finset.sum_add_distrib]
      ring
    simp_rw [he]
    calc
      _ = (∫ z, actualOrdinaryTimeGreenPairing S circle0 side anchor q A D T z) -
          (∫ z, actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T z +
            actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T z) :=
        integral_sub hg.1 (ht.1.add ht.2.1)
      _ = (∫ z, actualOrdinaryTimeGreenPairing S circle0 side anchor q A D T z) -
          ((∫ z, actualOrdinarySuspensionTimeValueIntegrand S circle0 side anchor q u chiTime T z) +
            (∫ z, actualOrdinarySuspensionTimeTestIntegrand S circle0 side anchor q u chi T z)) :=
        congrArg (fun r => (∫ z, actualOrdinaryTimeGreenPairing S circle0 side anchor q A D T z)-r)
          (integral_add ht.1 ht.2.1)
      _ = 0 := by rw [hg.2,ht.2.2]; ring
  have hz := actualOrdinaryMetric_weak_zero S.metricData.metric q U hU (fun z hz => (hUQ hz).1)
    M hM hweak
  filter_upwards [hz] with z hz
  intro hzU b
  exact sub_eq_zero.mp (hz hzU b)

/-- Geometry precedes all maximal pairs/cutoffs. The SAME D supplied by
the original full-source theorem retains that full scalar/selfdual source
and gains its actual time contraction on ONE common AE set. -/
theorem actualMaximalOrdinaryTail_full_source_timeD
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
          actualOrdinaryOneWeakGreenData S q V T D ∧
          ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ V →
            actualSignedOrdinaryFullSourceAt S circle0 side anchor q u w chi chiTime z (D z) ∧
            ∀ b : Fin 4, D z ![actualOrdinaryEndFrame S circle0 side anchor q z 0,
              EuclideanSpace.basisFun (Fin 4) ℝ b] = actualOrdinaryOneValue S q
                (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime) b z := by
  obtain ⟨W,hW,hqW,hWQ,hWtail,hsource⟩ := actualMaximalOrdinaryTail_full_source S hS circle0 side anchor q hqtail
  obtain ⟨U,hU,hqU,hUQ,hUtail,htime⟩ := exists_actualBoundarySuspension_ordinary_weakTime S hS circle0 side anchor q hqtail
  let V := W ∩ U
  have hV : IsOpen V := hW.inter hU
  have hVQ : V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q := fun z hz => hWQ hz.1
  have hVtail : ∀ z ∈ V, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side :=
    fun z hz => hWtail z hz.1
  refine ⟨V,hV,⟨hqW,hqU⟩,hVQ,hVtail,?_⟩
  intro u w chi chiTime hchi hchiTime hc huw hs
  dsimp only
  obtain ⟨D,hD,hweak,hfull⟩ := hsource u w chi chiTime hchi hchiTime hc huw hs
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  have hDV (P) (hP : IsCompact P) (hPV : P ⊆ V) : MemLp D 2 (volume.restrict P) :=
    hD P hP (fun z hz => (hPV hz).1)
  have hdata : actualOrdinaryOneWeakGreenData S q V T D := by
    apply actualOrdinaryOneWeakGreenData_of_covariant S q V hVQ T D ?_ hDV
      (fun b out a test ht htc hts => hweak b out a test ht htc (fun z hz => (hts hz).1))
    intro b out P hP hPV
    exact actualSignedBoundarySuspension_ordinary_scalar_locallyL2 S hS circle0 side anchor q u chi
      (continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)) hc b out P hP (hPV.trans hVQ)
  have ht := actualBoundarySuspension_ordinary_timeD_of_tests S hS circle0 side anchor q V hV hVQ hVtail
    u chi chiTime hchi hchiTime hc hs D hDV hdata
    (fun A hA hAc hAs => htime A hA hAc (fun z hz => (hAs hz).2)
      u chi chiTime hchi hchiTime hc hs)
  refine ⟨D,hDV,hdata,?_⟩
  filter_upwards [hfull,ht] with z hzfull hztime
  intro hzV
  exact ⟨hzfull hzV.1,hztime hzV⟩

#print axioms actualSignedBoundarySuspension_ordinary_scalar_locallyL2
#print axioms actualOrdinaryTimeContraction_compact_memLp
#print axioms actualBoundarySuspension_ordinary_timeD_of_tests
#print axioms actualMaximalOrdinaryTail_full_source_timeD
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeD
end
