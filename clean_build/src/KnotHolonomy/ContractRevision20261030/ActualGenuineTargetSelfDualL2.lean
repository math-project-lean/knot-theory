import KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the genuine target condition required by the actual L2-adjoint
nullspace. At each physical point the E21 coefficients of actual
alternating/self-dual tensors form a finite-dimensional image subspace,
which is closed. L2 convergence has an AE convergent subsequence, so the
original target-core condition survives its SAME zero-jet closure.

The output is an actual alternating/self-dual representative of the SAME
original target L2 class, with the original metric and exact E21
coefficient equality AE. No replacement target norm, canonical frame
equality, global new Hodge projection, or adjoint-domain input is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
open KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference
open KnotHolonomy.ContractRevision20261030.ActualOriginalLowerClosure

private theorem isClosed_L2_ae_mem_closed_family {A E : Type*}
    [MeasurableSpace A] [NormedAddCommGroup E] (mu : Measure A)
    (P : A → Set E) (hP : ∀ x, IsClosed (P x)) :
    IsClosed {v : Lp E 2 mu | ∀ᵐ x ∂mu, v x ∈ P x} := by
  apply IsSeqClosed.isClosed
  intro v w hv hconv
  obtain ⟨ns,_,hns⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.mpr hv,hns] with x hx hnx
  exact (hP x).mem_of_tendsto hnx
    (Eventually.of_forall (fun n => Set.mem_iInter.mp hx (ns n)))

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

abbrev actualRankTwoZeroCoefficient :=
  EuclideanSpace ℝ ((Fin 2 → Fin 4) ×
    Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)

/-- Only the algebraic original alternating/self-dual condition. No
regularity, norm or completion is introduced on this auxiliary set. -/
def actualGlobalSelfDualTensorSubmodule :
    Submodule ℝ (ASDAdjoint.CovariantTensor S.bundle 2) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine
    { carrier := {T | ∃ F : ASDClosedGraph.TwoForm S.bundle,
        T = (fun q => (F q).toContinuousMultilinearMap) ∧
          ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q}
      zero_mem' := by
        refine ⟨0,rfl,?_⟩
        intro q
        exact nativeHodgeAt_zero S.completion S.metricData.metric q
      add_mem' := by
        intro T U hT hU
        obtain ⟨F,rfl,hF⟩ := hT
        obtain ⟨G,rfl,hG⟩ := hU
        refine ⟨F+G,?_,?_⟩
        · funext q
          exact (ContinuousAlternatingMap.toContinuousMultilinearMap_add (F q) (G q)).symm
        · intro q
          change ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q+G q) = F q+G q
          rw [nativeHodgeAt_add,hF,hG]
      smul_mem' := by
        intro c T hT
        obtain ⟨F,rfl,hF⟩ := hT
        refine ⟨c • F,?_,?_⟩
        · funext q
          exact (ContinuousAlternatingMap.toContinuousMultilinearMap_smul c (F q)).symm
        · intro q
          change ASDGeometry.hodgeAt S.completion S.metricData.metric q (c • F q) = c • F q
          rw [nativeHodgeAt_smul,hF] }

/-- The point coefficient is the retained E21 Borel coefficient map. -/
def actualRankTwoCoefficientLinear (q : ASDGeometry.Complement S.completion) :
    ASDAdjoint.CovariantTensor S.bundle 2 →ₗ[ℝ] actualRankTwoZeroCoefficient := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact
    { toFun := fun T => nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q
      map_add' := fun T U => congrFun
        (weightedTensor_add ASDAdjoint.AdjointModel S.metricData.metric
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) T U) q
      map_smul' := fun c T => congrFun
        (weightedTensor_smul ASDAdjoint.AdjointModel S.metricData.metric
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) c T) q }

def actualSelfDualCoefficientSubspace (q : ASDGeometry.Complement S.completion) :
    Submodule ℝ actualRankTwoZeroCoefficient :=
  (actualGlobalSelfDualTensorSubmodule S).map (actualRankTwoCoefficientLinear S q)

theorem actualSelfDualCoefficientSubspace_isClosed
    (q : ASDGeometry.Complement S.completion) :
    IsClosed (actualSelfDualCoefficientSubspace S q : Set actualRankTwoZeroCoefficient) :=
  Submodule.closed_of_finiteDimensional _

private theorem genuineCore_zeroJet_mem_selfDualCoefficient
    (v : KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order) :
    ∀ᵐ q ∂S.measure,
      (actualTargetZeroJetReadout S (⟨v.val,subset_closure v.property⟩ : actualGraphTarget S)).ofLp.2 q ∈
        actualSelfDualCoefficientSubspace S q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨b0,b2,F,hv,hF⟩ := v.property
  have hT : b2.val.val ∈ actualGlobalSelfDualTensorSubmodule S := by
    exact ⟨F,funext (fun q => (hF q).1),fun q => (hF q).2⟩
  have hcoef : ((KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (S.order-1) b2 0) :
        ASDGeometry.Complement S.completion → actualRankTwoZeroCoefficient) =ᵐ[S.measure]
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric b2.val.val := by
    have hraw := (b2.val.property.2 (0 : Fin ((S.order-1)+1))).coeFn_toLp
    have he := nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint b2.val.val
    exact hraw.trans (Eventually.of_forall (fun q => congrFun he q))
  filter_upwards [hcoef] with q hq
  change (WithLp.toLp 2 (v.val.ofLp.1 0,v.val.ofLp.2 0)).ofLp.2 q ∈ _
  rw [hv]
  change (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 (S.order-1) b2 0) q ∈ _
  rw [hq]
  exact ⟨b2.val.val,hT,rfl⟩

/-- The original genuine target condition survives its literal L2 closure.
Only a subsequence in the existing L2 norm is used. -/
theorem actualAuxiliaryTarget_selfDualCoefficient_ae
    (y : actualAuxiliaryTarget S) :
    ∀ᵐ q ∂S.measure, y.val.ofLp.2 q ∈ actualSelfDualCoefficientSubspace S q := by
  have hc : IsClosed {v : actualTargetZeroJetAmbient S |
      ∀ᵐ q ∂S.measure, v.ofLp.2 q ∈ actualSelfDualCoefficientSubspace S q} :=
    (isClosed_L2_ae_mem_closed_family S.measure
      (fun q => (actualSelfDualCoefficientSubspace S q : Set actualRankTwoZeroCoefficient))
      (actualSelfDualCoefficientSubspace_isClosed S)).preimage (by fun_prop)
  have hy : y.val ∈ closure (range (fun v :
      KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order =>
      actualTargetZeroJetReadout S (⟨v.val,subset_closure v.property⟩ : actualGraphTarget S))) := by
    rw [←actualAuxiliaryTarget_eq_genuineCore_closure S]
    exact y.property
  apply closure_minimal ?_ hc hy
  rintro v ⟨w,rfl⟩
  exact genuineCore_zeroJet_mem_selfDualCoefficient S w

/-- An actual alternating/self-dual representative of the SAME original
rank-two target class. No regularity or measurability of a new choice is
assumed; the literal coefficient equality AE is part of the conclusion. -/
theorem actualAuxiliaryTarget_exists_selfDual_representative
    (y : actualAuxiliaryTarget S) :
    ∃ F : ASDClosedGraph.TwoForm S.bundle,
      (∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q) = F q) ∧
      nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun q => (F q).toContinuousMultilinearMap) =ᵐ[S.measure] y.val.ofLp.2 := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let Good := fun q => y.val.ofLp.2 q ∈ actualSelfDualCoefficientSubspace S q
  have hw (q : ASDGeometry.Complement S.completion) (hq : Good q) :
      ∃ F : ASDClosedGraph.TwoForm S.bundle,
        (∀ x, ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x) ∧
        nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun x => (F x).toContinuousMultilinearMap) q = y.val.ofLp.2 q := by
    obtain ⟨T,hT,hqT⟩ := hq
    obtain ⟨F,hTF,hF⟩ := hT
    refine ⟨F,hF,?_⟩
    rw [←hTF]
    exact hqT
  let F : ASDClosedGraph.TwoForm S.bundle := fun q =>
    if hq : Good q then (Classical.choose (hw q hq)) q else 0
  refine ⟨F,?_,?_⟩
  · intro q
    by_cases hq : Good q
    · simpa only [F,dif_pos hq] using (Classical.choose_spec (hw q hq)).1 q
    · simpa only [F,dif_neg hq] using nativeHodgeAt_zero S.completion S.metricData.metric q
  · filter_upwards [actualAuxiliaryTarget_selfDualCoefficient_ae S y] with q hq
    have hqG : Good q := hq
    have hpoint : (F q).toContinuousMultilinearMap =
        ((Classical.choose (hw q hqG)) q).toContinuousMultilinearMap := by
      simp only [F,dif_pos hqG]
    rw [KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound.nativeOutputTensorCoefficient_congr_at
      S.bundle S.adjoint S.metricData.metric
      (fun x => (F x).toContinuousMultilinearMap)
      (fun x => ((Classical.choose (hw q hqG)) x).toContinuousMultilinearMap) q hpoint]
    exact (Classical.choose_spec (hw q hqG)).2

#print axioms actualSelfDualCoefficientSubspace_isClosed
#print axioms actualAuxiliaryTarget_selfDualCoefficient_ae
#print axioms actualAuxiliaryTarget_exists_selfDual_representative
end KnotHolonomy.ContractRevision20261030.ActualGenuineTargetSelfDualL2
end
