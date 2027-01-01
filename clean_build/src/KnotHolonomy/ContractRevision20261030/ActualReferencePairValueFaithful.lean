import KnotHolonomy.ContractRevision20261030.ActualReferencePairOrdinaryWeak
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryTargetCoefficientReconstruction

set_option synthInstance.maxHeartbeats 1000000

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Faithfulness of the SAME original value/output pair.  A pair with zero
original H0 value has zero logarithmic contribution.  The already proved
ordinary compact-test equation then makes its genuine scalar/SD rows
zero almost everywhere.  The actual inverse-Gram reconstruction recovers
all original scalar and ordered rank-two coefficients, with the original
metric, trace sign, and doubled self-dual rows unchanged.

The original chart-measure equivalence and original H0 faithfulness give
zero genuine output.  Finally the actual pair norm gives zero pair.
No maximal-domain identification, normal-axis regularity, new PDE input,
or smoothness of a pair representative is assumed.  The last direction
identifies an admitted original high element with a pair solely from
their same physical zero jet, as needed by the genuine high lift.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairValueFaithful
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricVolume NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2)
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open ActualOrdinaryRankTwoGreen
open ActualOrdinaryRowFormalIdentification ActualFiniteFormalAdjointIdentification
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure
open ActualReferencePairClosure ActualReferencePairLogTensor ActualReferencePairUnweightedSource
open ActualReferencePairOrdinaryWeak ActualH0OrdinaryReadouts
open ActualCanonicalH0PhysicalReadout ActualAuxiliaryTargetZeroOrder ActualAuxiliaryTargetH0Linear
open ActualOrdinaryDualScalarL2 ActualOrdinaryAdjointScalarData
open ActualOrdinaryTargetCoefficientReconstruction FiniteLocalSmoothFormalTranspose

/-- Only scalar test uniqueness is used here.  The finite principal and
lower terms are left opaque, and their exact off-test-support vanishing
is supplied by the already proved formal-transpose formula. -/
private theorem source_zero_of_zero_value_flux
    {I : Type*} [Fintype I]
    (U : Set (Model 4)) (hU : IsOpen U)
    (f : I → Model 4 → ℝ) (g : Model 4 → ℝ)
    (tau : (Model 4 → ℝ) → I → Model 4 → ℝ)
    (hf : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ i, f i z = 0)
    (hg : LocallyL2 U g)
    (htau : ∀ psi z, z ∉ tsupport psi → ∀ i, tau psi i z = 0)
    (hflux : ∀ psi : Model 4 → ℝ, ContDiff ℝ ∞ psi → HasCompactSupport psi →
      tsupport psi ⊆ U →
        (∫ z, ∑ i, f i z * tau psi i z) = ∫ z, g z * psi z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → g z = 0 := by
  classical
  apply nativeLocallyL2_ae_zero_of_test_identity U hU g hg
  intro psi hpsi hcompact hsupport
  have hleft : (fun z => ∑ i, f i z * tau psi i z) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hf] with z hz
    by_cases hzU : z ∈ U
    · apply Finset.sum_eq_zero
      intro i _
      rw [hz hzU i,zero_mul]
    · have hzsupport : z ∉ tsupport psi := fun hzpsi => hzU (hsupport hzpsi)
      apply Finset.sum_eq_zero
      intro i _
      rw [htau psi z hzsupport i,mul_zero]
  have he := hflux psi hpsi hcompact hsupport
  rw [integral_congr_ae hleft,integral_zero] at he
  simpa only [mul_comm] using he.symm

private theorem zero_of_pair_norm_bound
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (v : E) (a : F) (b : G) (h : ‖v‖ ≤ ‖a‖+‖b‖) (ha : a = 0) (hb : b = 0) :
    v = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [ha,hb,norm_zero,zero_add] using h) (norm_nonneg v)

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle
local instance (p k : ℕ) : NormedAddCommGroup
    (Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :=
  inferInstanceAs (NormedAddCommGroup (OriginalTensorSobolevModule S p k))

/-- Chart-a.e. zero is transported using the SAME physical measure.
This wraps the existing physical H0 uniqueness, not a converse Sobolev
admission theorem. -/
private theorem actualH0_zero_of_all_chart_scalars_zero (p : ℕ)
    (v : OriginalTensorSobolevModule S p 0)
    (hcoeff : ∀ (q : ASDGeometry.Complement S.completion)
      (index : Fin p → Fin 4) (out : Fin coefficientDimension),
      ∀ᵐ z ∂(volume : Measure (Model 4)),
        z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
          actualCanonicalChartScalar S hS q p 0 0 index out v z = 0) :
    v = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let T := actualCanonicalTensor S hS p 0 0 v
  have hT : ∀ᵐ q ∂S.measure, T q = (0 : CovariantTensor S.bundle p) q := by
    apply (actual_ae_iff_nativeWeakChart_ae S.completion S.metricData.metric S.measure
      AdjointModel (V := Fiber S.bundle) hS.volume _).mpr
    intro q
    have hall := ae_all_iff.mpr (fun index : Fin p → Fin 4 =>
      ae_all_iff.mpr (fun out : Fin coefficientDimension => hcoeff q index out))
    filter_upwards [hall] with z hz
    intro hzU
    apply nativeTensor_eq_of_chartCoefficient_eq AdjointModel coefficientBasis T 0 q z hzU
    intro index out
    have he := hz index out hzU
    change tensorCoefficient AdjointModel coefficientBasis T q index out z = 0 at he
    exact he.trans (nativeTensorCoefficient_zero_of_mem AdjointModel coefficientBasis
      q index out z hzU).symm
  have hphysical := originalPhysical_congr S p 0 (fun _ => 1) v T 0
    (actualCanonicalH0_physical S hS p v) hT
  have hzero : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1)
      (0 : OriginalTensorSobolevModule S p 0) (0 : CovariantTensor S.bundle p) :=
    revisedPhysicalRealization_zero S.bundle S.atlas S.adjoint S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p 0 (fun _ => 1)
  exact originalUnweightedPhysical_injective S hS p 0 v 0 0 hphysical hzero

/-- A zero H0 class need only have zero chart scalars almost everywhere;
no pointwise property of its selected Lp representative is assumed. -/
private theorem actualPairOrdinaryValue_zero_ae
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0)
    (hx : actualReferencePairValue S D0 x = 0)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
        ∀ (j : Fin 4) (out : Fin coefficientDimension),
          actualReferencePairOrdinaryValue S hS D0 q z0 x j out z = 0 := by
  have hscalar (i : Fin 4) (out : Fin coefficientDimension) :
      ∀ᵐ z ∂(volume : Measure (Model 4)),
        z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
          actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out
            (actualReferencePairValue S D0 x) z = 0 := by
    rw [hx]
    simpa only [zero_smul,zero_mul] using
      actualCanonicalChartScalar_smul_ae S hS q 1 0 0 (fun _ => i) out
        (0 : ℝ) (0 : OriginalTensorSobolevModule S 1 0)
  have hall := ae_all_iff.mpr (fun i : Fin 4 =>
    ae_all_iff.mpr (fun out : Fin coefficientDimension => hscalar i out))
  filter_upwards [hall] with z hz
  intro hzU j out
  change (∑ i : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 i j *
    actualCanonicalChartScalar S hS q 1 0 0 (fun _ => i) out
      (actualReferencePairValue S D0 x) z) = 0
  apply Finset.sum_eq_zero
  intro i _
  rw [hz i out hzU,mul_zero]

/-- Four actual source rows determine the genuine lower target.  The
existing inverse-Gram and original self-duality reconstruction are used
before the original H0 faithfulness theorem. -/
private theorem actualAuxiliaryTarget_zero_of_ordinary_source_rows
    (y : actualAuxiliaryTarget S)
    (hrows : ∀ (q : ASDGeometry.Complement S.completion) (z0 : Model 4),
      z0 ∈ (extChartAt (𝓡 4) q).target →
      ∀ᵐ z ∂(volume : Measure (Model 4)),
        z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
        ∀ (r : Fin 4) (out : Fin coefficientDimension),
          actualH0OrdinarySourceRows S hS q z0
            (actualLowerTargetScalarH0 S y) (actualLowerTargetTwoH0 S y) r out z = 0) :
    y = 0 := by
  have hvalue (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
      (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) :
      ∀ᵐ z ∂(volume : Measure (Model 4)),
        z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
        ∀ (r : Fin 4) (out : Fin coefficientDimension),
          actualReferenceOrdinaryAdjointValue S hS q z0 y out r z = 0 := by
    filter_upwards [hrows q z0 hz0] with z hz
    intro hzU r out
    have hdual : actualH0OrdinaryDualScalar S hS q z0
        (actualLowerTargetScalarH0 S y) (actualLowerTargetTwoH0 S y) r out z = 0 := by
      refine Fin.cases ?_ (fun i => ?_) r
      · exact hz hzU 0 out
      · change (∑ j : Fin 3, actualOrdinaryDualScalarCoefficient S q z0 i j z *
          actualH0OrdinarySourceRows S hS q z0
            (actualLowerTargetScalarH0 S y) (actualLowerTargetTwoH0 S y) j.succ out z) = 0
        apply Finset.sum_eq_zero
        intro j _
        rw [hz hzU j.succ out,mul_zero]
    change ordinaryVolumeDensity S.metricData.metric q z *
      actualH0OrdinaryDualScalar S hS q z0
        (actualLowerTargetScalarH0 S y) (actualLowerTargetTwoH0 S y) r out z = 0
    rw [hdual,mul_zero]
  have h0 : actualLowerTargetScalarH0 S y = 0 := by
    apply actualH0_zero_of_all_chart_scalars_zero S hS 0
    intro q index out
    let z0 := (extChartAt (𝓡 4) q) q
    have hz0 : z0 ∈ (extChartAt (𝓡 4) q).target := mem_extChartAt_target q
    filter_upwards [hvalue q z0 hz0] with z hz
    intro hzU
    rw [actualOrdinaryTargetScalar_coefficient_reconstruct S hS q z0 y index out z hzU.1,
      hz hzU 0 out,mul_zero]
  have h2 : actualLowerTargetTwoH0 S y = 0 := by
    apply actualH0_zero_of_all_chart_scalars_zero S hS 2
    intro q index out
    let z0 := (extChartAt (𝓡 4) q) q
    have hz0 : z0 ∈ (extChartAt (𝓡 4) q).target := mem_extChartAt_target q
    filter_upwards [hvalue q z0 hz0,
      actualOrdinaryTargetTwo_coefficient_reconstruct_ae S hS q z0 hz0 y index out] with z hz he
    intro hzU
    rw [he hzU]
    apply Finset.sum_eq_zero
    intro r _
    rw [hz hzU r out,mul_zero]
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change y.val.ofLp.1 = 0
    exact (actualLowerTargetH0_zeroJets S y).1.symm.trans
      (congrArg (fun v : OriginalTensorSobolevModule S 0 0 => v.val 0) h0)
  · change y.val.ofLp.2 = 0
    exact (actualLowerTargetH0_zeroJets S y).2.symm.trans
      (congrArg (fun v : OriginalTensorSobolevModule S 2 0 => v.val 0) h2)

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- Closability in the required direction only: zero SAME physical H0
value implies zero genuine scalar/SD output in the original pair closure. -/
theorem actualReferencePairOutput_eq_zero_of_value_eq_zero
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0)
    (hx : actualReferencePairValue S D0 x = 0) :
    actualReferencePairOutput S D0 x = 0 := by
  have hlog : actualReferencePairLogTensorMap S hS hphi D0 x = 0 := by
    change (KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorLinearMap.actualWeightLogTensorMap
      S hphi hS 0) (actualReferencePairValue S D0 x) = 0
    rw [hx,map_zero]
  have hs0 : actualReferencePairScalarSourceMap S hS hphi D0 x =
      actualLowerTargetScalarH0 S (actualReferencePairOutput S D0 x) := by
    simp only [actualReferencePairScalarSourceMap,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply,hlog,map_zero,sub_zero]
    rfl
  have hs2 : actualReferencePairTwoSourceMap S hS hphi D0 x =
      actualLowerTargetTwoH0 S (actualReferencePairOutput S D0 x) := by
    simp only [actualReferencePairTwoSourceMap,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply,hlog,map_zero,sub_zero]
    rfl
  apply actualAuxiliaryTarget_zero_of_ordinary_source_rows S hS
  intro q z0 hz0
  have hs (r : Fin 4) (out : Fin coefficientDimension) :
      ∀ᵐ z ∂(volume : Measure (Model 4)),
        z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
          actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out z = 0 := by
    let U : Set (Model 4) := chartDomain AdjointModel (V := Fiber S.bundle) q
    let f := fun i : Fin 4 × Fin coefficientDimension =>
      actualReferencePairOrdinaryValue S hS D0 q z0 x i.1 i.2
    let tau := fun (psi : Model 4 → ℝ) (i : Fin 4 × Fin coefficientDimension) =>
      finiteFormalTranspose
        (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
        (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
        psi (EuclideanSpace.basisFun (Fin 4) ℝ)
    apply source_zero_of_zero_value_flux U
      (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)
      f (actualReferencePairOrdinarySource S hS hphi D0 q z0 x r out) tau
    · filter_upwards [actualPairOrdinaryValue_zero_ae S hS D0 x hx q z0] with z hz
      intro hzU i
      exact hz hzU i.1 i.2
    · exact actualReferencePairOrdinarySource_locallyL2 S hS hphi D0 q z0 x r out
    · intro psi z hz i
      exact finiteFormalTranspose_zero_off_testSupport _ _ psi _ z hz
    · intro psi hpsi hcompact hsupport
      exact actualReferencePairOrdinary_compact_test S hS hphi D0 hD0 q z0 hz0
        r out psi hpsi hcompact hsupport x
  have hall := ae_all_iff.mpr (fun r : Fin 4 =>
    ae_all_iff.mpr (fun out : Fin coefficientDimension => hs r out))
  filter_upwards [hall] with z hz
  intro hzU r out
  have he := hz r out hzU
  change actualH0OrdinarySourceRows S hS q z0
    (actualReferencePairScalarSourceMap S hS hphi D0 x)
    (actualReferencePairTwoSourceMap S hS hphi D0 x) r out z = 0 at he
  rw [hs0,hs2] at he
  exact he

include hS hphi in
theorem actualReferencePairValue_injective
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0) :
    Function.Injective (actualReferencePairValue S D0) := by
  intro x y hxy
  have hvalue : actualReferencePairValue S D0 (x-y) = 0 := by
    rw [map_sub,hxy,sub_self]
  have houtput := actualReferencePairOutput_eq_zero_of_value_eq_zero S hS hphi D0 hD0
    (x-y) hvalue
  have hnorm := actualReferencePair_norm_le_value_add_output S D0 (x-y)
  exact sub_eq_zero.mp (zero_of_pair_norm_bound (x-y) _ _ hnorm hvalue houtput)

include hS hphi in
/-- An actual admitted high element and an actual pair need only agree
in the original zero L2 jet.  Their output equality is a consequence,
not an assumption supplied to the high-lift construction. -/
theorem actualReferenceHighToPair_eq_of_same_zeroJet
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (v : actualGraphSource S) (x : actualReferencePairSpace S D0)
    (hvalue : v.val 0 = (actualReferencePairValue S D0 x).val 0) :
    actualReferenceHighToPair S D0 v = x := by
  apply actualReferencePairValue_injective S hS hphi D0 hD0
  rw [actualReferencePairValue_high]
  apply Subtype.ext
  apply PiLp.ext
  intro j
  have hj : j = (0 : Fin 1) := by omega
  subst j
  exact hvalue

#print axioms actualReferencePairOutput_eq_zero_of_value_eq_zero
#print axioms actualReferencePairValue_injective
#print axioms actualReferenceHighToPair_eq_of_same_zeroJet
end KnotHolonomy.ContractRevision20261030.ActualReferencePairValueFaithful
end
