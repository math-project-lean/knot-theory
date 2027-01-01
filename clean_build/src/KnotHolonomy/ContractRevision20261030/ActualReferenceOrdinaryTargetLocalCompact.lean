import KnotHolonomy.ContractRevision20261030.ActualOrdinaryTargetCoefficientReconstruction
import KnotHolonomy.ContractRevision20261030.ActualReferenceOrdinaryAdjointLocalH1
import KnotHolonomy.ContractRevision20261030.ActualH0CompactCoefficientMaps
import KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalGraphRellich

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Return the actual annihilator's ordinary H1 to the same canonical
scalar/rank-two H0 coefficients, then use the existing bounded original
cutoff readout and same-value Rellich receiver. This supplies precisely
the ordinary half of the compact-middle gluing interface. No global H1
norm, target replacement, or full adjoint-domain identity is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceOrdinaryTargetLocalCompact
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFourierRegularity NativeRellich
open NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualCanonicalChartCutoff ActualOrdinaryRankTwoGreen
open ActualOrdinaryRankTwoIntegration
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder
open ActualAuxiliaryTargetH0Linear ActualReferenceCorePhysicalPairing ActualOrdinaryAdjointScalarData
open ActualOrdinaryTargetCoefficientReconstruction ActualReferenceOrdinaryAdjointLocalH1
open ActualH0CompactCoefficientMaps ActualBoundaryLocalGraphRellich

private theorem localH1_congr_compact
    (U : Set (Model 4)) (f g : Model 4 → ℝ)
    (hf : nativeLocalFourierSobolev U f 1)
    (heq : ∀ P : Set (Model 4), IsCompact P → P ⊆ U → f =ᵐ[volume.restrict P] g) :
    nativeLocalFourierSobolev U g 1 := by
  refine ⟨fun P hP hPU => (memLp_congr_ae (heq P hP hPU)).mp (hf.1 P hP hPU),?_⟩
  intro psi hpsi hc hsub hLp
  have hLf := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hc hsub
  have hfg : (fun z => psi z*f z) =ᵐ[volume] fun z => psi z*g z := by
    have h := (ae_restrict_iff' hc.measurableSet).mp (heq _ hc hsub)
    filter_upwards [h] with z hz
    by_cases hzs : z ∈ tsupport psi
    · rw [hz hzs]
    · rw [image_eq_zero_of_notMem_tsupport hzs,zero_mul,zero_mul]
  rw [←nativeRealL2Distribution_ae_congr _ _ hLf hLp hfg]
  exact hf.2 psi hpsi hc hsub hLf

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

include hS hphi in
theorem exists_actualReferenceAnnihilatorOrdinaryTargetLocalH1
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧
      Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      ∀ (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S),
        actualGraphRealizes S (fun _ => 0) D0 →
        ∀ (y : actualAuxiliaryTarget S), actualReferenceCoreOutputAnnihilator S D0 y →
        (∀ (index : Fin 0 → Fin 4) (out : Fin ASDDomains.coefficientDimension),
          nativeLocalFourierSobolev Q
            (actualCanonicalChartScalar S hS q 0 0 0 index out (actualLowerTargetScalarH0 S y)) 1) ∧
        (∀ (index : Fin 2 → Fin 4) (out : Fin ASDDomains.coefficientDimension),
          nativeLocalFourierSobolev Q
            (actualCanonicalChartScalar S hS q 2 0 0 index out (actualLowerTargetTwoH0 S y)) 1) := by
  obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := exists_actualReferenceAnnihilatorOrdinaryLocalH1 S hS hphi q z0 hz0
  refine ⟨Q,hQ,hzQ,hQU,?_⟩
  intro D0 hD0 y hy
  have hvalue := hgain D0 hD0 y hy
  constructor
  · intro index out
    have hcoef : ContDiffOn ℝ ∞ (fun z => -(ordinaryVolumeDensity S.metricData.metric q z)⁻¹) Q :=
      (((ordinaryVolumeDensity_contDiffOn S.metricData.metric q).inv
        (fun z hz => (Real.sqrt_pos.mpr (actualChartMetric_det_pos S.metricData.metric q z hz)).ne')).neg).mono
          (fun z hz => (hQU hz).1)
    have hh := nativeLocalFourierSobolev_mul_contDiffOn hQ (hvalue out 0) hcoef
    apply localH1_congr_compact Q _ _ hh
    intro P hP hPQ
    filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
    exact (actualOrdinaryTargetScalar_coefficient_reconstruct S hS q z0 y index out z
      (hQU (hPQ hz)).1).symm
  · intro index out
    let f : Model 4 → ℝ := fun z => ∑ r : Fin 4,
      actualOrdinaryTargetRecoveryCoefficient S q z0 index r z *
        actualReferenceOrdinaryAdjointValue S hS q z0 y out r z
    have hf : nativeLocalFourierSobolev Q f 1 := by
      apply nativeLocalFourierSobolev_finsetSum Finset.univ Q 1
      intro r
      exact nativeLocalFourierSobolev_mul_contDiffOn hQ (hvalue out r)
        ((actualOrdinaryTargetRecoveryCoefficient_contDiffOn S q z0 index r).mono
          (fun z hz => (hQU hz).1))
    apply localH1_congr_compact Q f _ hf
    intro P hP hPQ
    have he := actualOrdinaryTargetTwo_coefficient_reconstruct_ae S hS q z0 hz0.1 y index out
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hP.measurableSet] with z hz hzP
    exact (hz (hQU (hPQ hzP))).symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

include hS hphi in
/-- Applied to the actual adjoint kernel, its original-core annihilator
criterion supplies hV. Only the SAME original H0 coefficient maps occur. -/
theorem actualReferenceAnnihilatorOrdinary_local_compact_maps
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (V : X →L[ℝ] actualAuxiliaryTarget S)
    (hV : ∀ x, actualReferenceCoreOutputAnnihilator S D0 (V x)) :
    ActualH0OrdinaryLocalCompact S hS 0 ((actualLowerTargetScalarH0Map S).comp V) ∧
      ActualH0OrdinaryLocalCompact S hS 2 ((actualLowerTargetTwoH0Map S).comp V) := by
  constructor
  · intro q z0 hz0
    obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
      exists_actualReferenceAnnihilatorOrdinaryTargetLocalH1 S hS hphi q z0 hz0
    refine ⟨Q,hQ,hzQ,hQU,?_⟩
    intro index out C hC hCQ
    obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
    exact exists_sameCutoffCompactMap
      (fun x : X => actualCanonicalChartScalar S hS q 0 0 0 index out
        (actualLowerTargetScalarH0 S (V x)))
      Q (fun x => (hgain D0 hD0 (V x) (hV x)).1 index out)
      psi hpsi hc hsub
      ((actualChartCutoffMap S hS q 0 0 0 index out psi hpsi hc (hsub.trans hQU)).comp
        ((actualLowerTargetScalarH0Map S).comp V))
      (fun x => actualChartCutoffMap_ae S hS q 0 0 0 index out psi hpsi hc
        (hsub.trans hQU) (actualLowerTargetScalarH0 S (V x))) C hC hone
  · intro q z0 hz0
    obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ :=
      exists_actualReferenceAnnihilatorOrdinaryTargetLocalH1 S hS hphi q z0 hz0
    refine ⟨Q,hQ,hzQ,hQU,?_⟩
    intro index out C hC hCQ
    obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
    exact exists_sameCutoffCompactMap
      (fun x : X => actualCanonicalChartScalar S hS q 2 0 0 index out
        (actualLowerTargetTwoH0 S (V x)))
      Q (fun x => (hgain D0 hD0 (V x) (hV x)).2 index out)
      psi hpsi hc hsub
      ((actualChartCutoffMap S hS q 2 0 0 index out psi hpsi hc (hsub.trans hQU)).comp
        ((actualLowerTargetTwoH0Map S).comp V))
      (fun x => actualChartCutoffMap_ae S hS q 2 0 0 index out psi hpsi hc
        (hsub.trans hQU) (actualLowerTargetTwoH0 S (V x))) C hC hone

#print axioms exists_actualReferenceAnnihilatorOrdinaryTargetLocalH1
#print axioms actualReferenceAnnihilatorOrdinary_local_compact_maps
end KnotHolonomy.ContractRevision20261030.ActualReferenceOrdinaryTargetLocalCompact
end
