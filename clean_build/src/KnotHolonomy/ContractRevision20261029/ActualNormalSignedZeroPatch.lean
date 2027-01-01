import KnotHolonomy.ContractRevision20261029.ActualCompactEndSupportBand
import KnotHolonomy.ContractRevision20261029.ActualSignedEndSupportZero

set_option synthInstance.maxHeartbeats 1000000

/-! Outside the actual physical tail, the SAME zero-extended signed
normal value and complete corrected source vanish on an open normal
patch. The patch follows from the original compact time cutoff and the
actual ambient end map, and is chosen before the rough values u,w. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualNormalSignedZeroPatch
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeOrbifoldBaseDifferential NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualSupportedEndSource ActualNormalOneFormJetExpansion
open ActualNormalCoulombValueL2 ActualNormalLowerCoefficientOperators ActualNormalFourSourceL2
open ActualNormalCoulombDivergenceCorrection ActualSignedNormalCoulombData
open ActualCompactEndSupportBand ActualSignedEndSupportZero

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem actualSignedNormalData_zero_of_tensors
    (s : Completion.Surface disk) (z0 : Model 4) (c : ℝ) (circle0 : Circle)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : Model 4)
    (hA : nativeNormalTensorPullback S s (actualSignedBoundarySuspension S c circle0 side anchor u chi) z = 0)
    (hb : nativeNormalTensorPullback S s (actualSignedEndScalarSource S c side anchor u w chi chiTime) z = 0)
    (hB : nativeNormalTensorPullback S s (actualSignedEndTwoSource S c circle0 side anchor u w chi chiTime) z = 0) :
    (∀ (out : Fin ASDDomains.coefficientDimension) (j : Fin 4),
      actualSignedNormalValue S s z0 c circle0 side anchor u chi out j z = 0) ∧
    (∀ (out : Fin ASDDomains.coefficientDimension) (r : Fin 4),
      actualSignedNormalCoulombSource S hS s z0 c circle0 side anchor u w chi chiTime out r z = 0) := by
  have hu (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) :
      actualSignedNormalValue S s z0 c circle0 side anchor u chi out j z = 0 := by
    simp only [actualSignedNormalValue,actualNormalFrozenScalarCoefficient,
      actualNormalOneFormFrozenComponent,hA,ContinuousMultilinearMap.zero_apply,
      smul_zero,Finset.sum_const_zero,map_zero,Finsupp.zero_apply]
  refine ⟨hu,?_⟩
  intro out r
  have hfour : actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r z = 0 := by
    refine Fin.cases ?_ (fun k => ?_) r
    · simp only [actualSignedEndNormalFourSource,actualNormalTensorSourceRows,Fin.cases_zero,hb,
        ContinuousMultilinearMap.zero_apply,neg_zero]
    · simp only [actualSignedEndNormalFourSource,actualNormalTensorSourceRows,Fin.cases_succ,hB,
        ContinuousMultilinearMap.zero_apply,smul_zero]
  simp only [actualSignedNormalCoulombSource,actualSignedNormalLower,hfour,hA,map_zero,
    Finsupp.zero_apply,sub_zero,zero_add,actualNormalCoulombDivergenceCorrection,hu,mul_zero,
    Finset.sum_const_zero]

theorem exists_actualNormalSignedData_zero_patch
    (s : Completion.Surface disk) (z0 : Model 4) (c : ℝ) (circle0 : Circle)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hz : coverPoint nu (S.atlas.charts s).chart z ∉ actualPhysicalTailSet S side) :
    ∃ V : Set (Model 4), IsOpen V ∧ z.val ∈ V ∧
      V ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (y : Model 4), y ∈ V →
        (∀ (out : Fin ASDDomains.coefficientDimension) (j : Fin 4),
          actualSignedNormalValue S s z0 c circle0 side anchor u chi out j y = 0) ∧
        (∀ (out : Fin ASDDomains.coefficientDimension) (r : Fin 4),
          actualSignedNormalCoulombSource S hS s z0 c circle0 side anchor u w chi chiTime out r y = 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hcontain,hCtail⟩ := exists_actualCompactCutoffEndBand S side chi hc hs
  let q := coverPoint nu (S.atlas.charts s).chart z
  let b := coverBaseExtension S.bundle (S.atlas.charts s) q
  have hb : ContinuousAt (fun y : Model 4 => (b y).val) z.val :=
    continuous_subtype_val.continuousAt.comp (coverBaseExtension_contMDiffAt S.bundle
      (S.atlas.charts s) q z).continuousAt
  have hnot : (b z.val).val ∉ C := by
    have he : b z.val = q := coverBaseExtension_apply S.bundle (S.atlas.charts s) q z
    intro hh
    apply hz
    exact hCtail q ((congrArg (fun x : ASDGeometry.Complement S.completion => x.val ∈ C) he).mp hh)
  have houtside : ∀ᶠ y in 𝓝 z.val, (b y).val ∉ C :=
    hb.eventually (hC.isClosed.isOpen_compl.mem_nhds hnot)
  have hoff : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart ∈ 𝓝 z.val :=
    (S.atlas.charts s).offAxis_open.mem_nhds z.property
  obtain ⟨V,hV,hVopen,hzV⟩ := mem_nhds_iff.mp (inter_mem hoff houtside)
  refine ⟨V,hVopen,hzV,(fun y hy => (hV hy).1),?_⟩
  intro u w y hy
  let yy : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart := ⟨y,(hV hy).1⟩
  have hnoty : (coverPoint nu (S.atlas.charts s).chart yy).val ∉ C := by
    have he : b y = coverPoint nu (S.atlas.charts s).chart yy :=
      coverBaseExtension_apply S.bundle (S.atlas.charts s) q yy
    exact fun hh => (hV hy).2 ((congrArg (fun x : ASDGeometry.Complement S.completion => x.val ∈ C) he).mpr hh)
  have hzero := actualSignedEndData_zero_outside_band S hS c circle0 side anchor
    u w chi chiTime hchi C hcontain _ hnoty
  have hpull {p : ℕ} (T : CovariantTensor S.bundle p)
      (hT : T (coverPoint nu (S.atlas.charts s).chart yy) = 0) :
      nativeNormalTensorPullback S s T y = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [nativeNormalTensorPullback_offAxis S s T yy,hT]
    change (S.atlas.charts s).fiberIsometry yy 0 = 0
    exact map_zero _
  exact actualSignedNormalData_zero_of_tensors S hS s z0 c circle0 side anchor u w chi chiTime y
    (hpull _ hzero.1) (hpull _ hzero.2.1) (hpull _ hzero.2.2)

#print axioms actualSignedNormalData_zero_of_tensors
#print axioms exists_actualNormalSignedData_zero_patch
end KnotHolonomy.ContractRevision20261029.ActualNormalSignedZeroPatch
end
