import Lean
import KnotHolonomy.ProofExecution20261113.OriginalMovingChargedAtomsHaveTheirTrueStrongPhysicalJet
import KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
import KnotHolonomy.ProofExecution20261113.OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport

noncomputable section
open Set Filter Function Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
open OriginalCompactBodyAffineAtomFirstJet
open OriginalSignedNativeTransportDuhamel

open OriginalChargedProbesOfTheSameCompactBodyAtom
open OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
open OriginalMovingCrossFramePathsHaveTheirActualSmoothSpatialJets
attribute [local instance] LieRing.ofAssociativeRing
open MeasureTheory B2853ActualPhysicalSelfDualAtom
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
open PhysicalTangentMetric PhysicalTangent OriginalASDSelectedSourceUsesItsActualFrames
open CovariantSobolev FirstCovariantTensor LeviCivitaSmooth
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open private actualRead actualRead_eq actualRead_injective actualProject skewTracePart_fixed from KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open private spanX from KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
open private projectRead from KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
open private normalizedActualAdjoint_read_smoothAt from KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
open private regular_end_bump from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
open private measured_tensor_readout_injective from KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private unweighted_tensor_readout from KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

namespace KnotHolonomy.ProofExecution20261113.OriginalChargedDualSuppliesItsTwoPhysicalSelfDualTests
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

def SmoothPhysicalDual (S : ASDSetup.Raw.{u} disk ν omega)
    (Ψ : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber S.bundle) (p := 2)
    (fun v => (Ψ v).toContinuousMultilinearMap)

private def ScalarTests (S : ASDSetup.Raw.{u} disk ν omega)
    (η : ASDGeometry.TwoForm S.completion) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (W : Set (PhysicalPoint S)), IsOpen W →
    ∀ (Z : Fin 2 → VectorField (n := 4) (M := PhysicalPoint S)),
      (∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, Z j x⟩ : TangentBundle (𝓡 4) (PhysicalPoint S))) W) →
      ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun v => η v (fun j => Z j v)) W

private theorem smoothTests (S : ASDSetup.Raw.{u} disk ν omega)
    (η : ASDGeometry.TwoForm S.completion) (ht : ScalarTests S η) :
    smoothPhysicalTest S η := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro o ix χ z hz
  let Z : Fin 2 → VectorField (n := 4) (M := PhysicalPoint S) := fun j =>
    nativeChartCoordinateField (𝓡 4) o (EuclideanSpace.basisFun (Fin 4) ℝ (ix j))
  have hU : IsOpen χ.source := isOpen_extChartAt_source (I := 𝓡 4) o
  have hZ : ∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,Z j x⟩ : TangentBundle (𝓡 4) (PhysicalPoint S))) χ.source :=
    fun j x hx => (coordinateField_smoothAt o _ hx).contMDiffWithinAt
  have hx := χ.map_target hz
  have hat := (ht χ.source hU Z hZ _ hx).contMDiffAt (hU.mem_nhds hx)
  have he := (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) o z hz).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 4) o).mem_nhds hz)
  have hc := (hat.comp z he).contDiffAt
  apply (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) o).mem_nhds hz] with w hw
  have hv : (fun j => Z j (χ.symm w)) = (fun j => chartFrame o w (ix j)) := by
    funext j
    exact nativeChartCoordinateField_inverseChart (𝓡 4) o _ hw
  exact congrArg (η (χ.symm w)) hv.symm

private theorem offCut {P : Type*} [TopologicalSpace P] (ρ : P → ℝ) (v : P)
    (hv : v ∉ tsupport ρ) : ∀ᶠ w in 𝓝 v, ρ w = 0 := by
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hv] with w hw
  have h : w ∉ support ρ := fun hw' => hw (subset_closure hw')
  simpa [Function.mem_support] using h

private theorem cutTests (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (Ψ : ASDClosedGraph.TwoForm S.bundle)
    (η : ASDGeometry.TwoForm S.completion) (ρ : PhysicalPoint S → ℝ)
    (l : ASDAdjoint.AdjointModel →L[ℝ] ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    SmoothPhysicalDual S Ψ → ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ρ →
    tsupport ρ ⊆ active S.bundle a →
    (∀ v ξ, η v ξ = ρ v * l (normalizedActualAdjointFrame S.bundle a.center v (Ψ v ξ))) →
    ScalarTests S η := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hΨ hρ ha he W hW Z hZ v hv
  by_cases h : v ∈ tsupport ρ
  · have hy := (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations
      S.bundle S.adjoint (p := 2) (fun v => (Ψ v).toContinuousMultilinearMap)).mp hΨ W hW Z hZ
    have hj := normalizedActualAdjoint_read_smoothAt S.bundle S.adjoint a.center v (ha h).1.1
      (fun w => Ψ w (fun j => Z j w)) ((hy v hv).contMDiffAt (hW.mem_nhds hv))
    have hf := (hρ v).mul (l.contMDiff.contMDiffAt.comp v hj)
    apply (hf.congr_of_eventuallyEq ?_).contMDiffWithinAt
    exact Eventually.of_forall fun w => he w _
  · apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [offCut ρ v h] with w hw
    rw [he, hw, zero_mul]

private theorem physicalLift (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (η : ASDGeometry.TwoForm S.completion)
    (ρ : PhysicalPoint S → ℝ) (Y : ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ScalarTests S η → tsupport ρ ⊆ active S.bundle a →
    (∀ v, ρ v = 0 → ∀ ξ, η v ξ = 0) →
    SmoothPhysicalDual S (fun v =>
      (η v).smulRight ((normalizedActualAdjointFrame S.bundle a.center v).symm Y)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro ht ha hz
  unfold SmoothPhysicalDual
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations
    S.bundle S.adjoint _).mpr
  intro W hW Z hZ v hv
  by_cases h : v ∈ tsupport ρ
  · have hη := (ht W hW Z hZ v hv).contMDiffAt (hW.mem_nhds hv)
    have hj := normalizedActualAdjoint_inverse_smoothAt S.bundle S.adjoint a.center v
      (ha h).1.1 (fun _ => Y) contMDiffAt_const
    exact (hη.smul_section hj).contMDiffWithinAt
  · apply ContMDiffAt.contMDiffWithinAt
    apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
      (E := ASDAdjoint.Fiber S.bundle) (n := ∞) ℝ).congr_of_eventuallyEq
    filter_upwards [offCut ρ v h] with w hw
    simp only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
      ContinuousAlternatingMap.smulRight_apply, hz w hw, zero_smul, Bundle.zeroSection]

private theorem continuousDual {P : Type*} [TopologicalSpace P]
    (L : P → ASDAdjoint.AdjointModel →L[ℝ] ℝ) (U : Set P)
    (h : ∀ Y, ContinuousOn (fun v => L v Y) U) : ContinuousOn L U := by
  let b := ASDDomains.coefficientBasis
  have hsum : ContinuousOn
      (fun v => ∑ i, L v (b i) • (b.coord i).toContinuousLinearMap) U := by
    exact continuousOn_finsetSum _ fun i _ => (h (b i)).smul continuousOn_const
  refine hsum.congr ?_
  intro v _
  apply ContinuousLinearMap.ext
  intro Y
  have he := congrArg (L v) (b.sum_repr Y).symm
  rw [map_sum] at he
  have hcoord : ∀ i, (b.coord i).toContinuousLinearMap Y = b.repr Y i := fun i => rfl
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    hcoord, map_smul,
    smul_eq_mul, mul_comm] using he

private theorem continuousRead (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (U : Set (PhysicalPoint S))
    (Ψ : ASDClosedGraph.TwoForm S.bundle) (ψ₀ : PhysicalPoint S → ActualReadVector)
    (η : ASDGeometry.TwoForm S.completion) (ρ : PhysicalPoint S → ℝ)
    (hΨ : SmoothPhysicalDual S Ψ)
    (hψ : ∀ v ∈ U, (S.weight v)⁻¹ • ψ₀ v = readOriginalFullCurvature S Ψ v)
    (ht : ScalarTests S η) (ha : tsupport ρ ⊆ active S.bundle a)
    (hz : ∀ v, ρ v = 0 → ∀ ξ, η v ξ = 0) :
    ContinuousOn (normalizedL S a η ψ₀) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  apply continuousDual
  intro Y
  let T : ASDAdjoint.CovariantTensor S.bundle 2 := fun v => (Ψ v).toContinuousMultilinearMap
  let R : ASDAdjoint.CovariantTensor S.bundle 2 := fun v =>
    ((η v).smulRight ((normalizedActualAdjointFrame S.bundle a.center v).symm Y)).toContinuousMultilinearMap
  have hp := physicalLift S a η ρ Y ht ha hz
  have h := same_original_smooth_zero_readout_pairing_is_continuous S 2 T R hΨ hp
  refine h.continuousOn.congr ?_
  intro v hv
  change inner ℝ ((S.weight v)⁻¹ • ψ₀ v) (readAt S a η v Y) = _
  rw [hψ v hv]
  have hu : readOriginalFullCurvature S Ψ v = originalZeroRead S 2 T v :=
    unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric T v
  rw [hu]
  rfl

private theorem cutScalar (S : ASDSetup.Raw.{u} disk ν omega)
    (Ψ : ASDClosedGraph.TwoForm S.bundle)
    (hs : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric Ψ = Ψ)
    (v : PhysicalPoint S) (l : ASDAdjoint.Fiber S.bundle v →L[ℝ] ℝ) :
    letI := S.completion.ambientCharts
    ASDGeometry.hodgeAt S.completion S.metricData.metric v
      (l.compContinuousAlternatingMap (Ψ v)) = l.compContinuousAlternatingMap (Ψ v) := by
  letI := S.completion.ambientCharts
  have h := congrFun hs v
  change (1 / 2 : ℝ) •
    (Ψ v + ASDGeometry.hodgeAt S.completion S.metricData.metric v (Ψ v)) = Ψ v at h
  apply ContinuousAlternatingMap.ext
  intro ξ
  have he := congrArg (fun T => l (T ξ)) h
  change l ((1 / 2 : ℝ) • (Ψ v ξ +
    (ASDGeometry.hodgeAt S.completion S.metricData.metric v (Ψ v)) ξ)) = l (Ψ v ξ) at he
  rw [map_smul, map_add, smul_eq_mul] at he
  have hh : l ((ASDGeometry.hodgeAt S.completion S.metricData.metric v (Ψ v)) ξ) =
      l (Ψ v ξ) := by linarith only [he]
  simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
    map_sum, map_smul, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply] at hh ⊢
  exact hh

def ExpectedSmoothPhysicalDualCutB3081 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (a : NativePatch S.bundle) (U : Set (PhysicalPoint S))
      (Ψ : ASDClosedGraph.TwoForm S.bundle) (ψ₀ : PhysicalPoint S → ActualReadVector),
      IsOpen U → U ⊆ active S.bundle a →
      SmoothPhysicalDual S Ψ →
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric Ψ = Ψ →
      (∀ v ∈ U, (S.weight v)⁻¹ • ψ₀ v = readOriginalFullCurvature S Ψ v) →
      ∀ (ρ : PhysicalPoint S → ℝ) (l : ASDAdjoint.AdjointModel →L[ℝ] ℝ),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ρ → tsupport ρ ⊆ U →
        ∃ η : ASDGeometry.TwoForm S.completion,
          (∀ v ξ, η v ξ = ρ v * l (normalizedActualAdjointFrame S.bundle a.center v (Ψ v ξ))) ∧
          (∀ v, ASDGeometry.hodgeAt S.completion S.metricData.metric v (η v) = η v) ∧
          smoothPhysicalTest S η ∧
          ContinuousOn (normalizedL S a η ψ₀) U

theorem every_smooth_cut_read_of_the_original_selfdual_dual_is_an_actual_test :
    ExpectedSmoothPhysicalDualCutB3081.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro a U Ψ ψ₀ _ ha hΨ hsd hψ ρ l hρ hU
  let f (v : PhysicalPoint S) : ASDAdjoint.Fiber S.bundle v →L[ℝ] ℝ :=
    ρ v • l.comp (normalizedActualAdjointFrame S.bundle a.center v).toContinuousLinearEquiv.toContinuousLinearMap
  let η : ASDGeometry.TwoForm S.completion := fun v => (f v).compContinuousAlternatingMap (Ψ v)
  have he (v : PhysicalPoint S) (ξ : Fin 2 → TangentSpace (𝓡 4) v) :
      η v ξ = ρ v * l (normalizedActualAdjointFrame S.bundle a.center v (Ψ v ξ)) := rfl
  have hsub : tsupport ρ ⊆ active S.bundle a := hU.trans ha
  have ht := cutTests S a Ψ η ρ l hΨ hρ hsub he
  refine ⟨η, he, fun v => cutScalar S Ψ hsd v (f v),smoothTests S η ht,?_⟩
  apply continuousRead S a U Ψ ψ₀ η ρ hΨ hψ ht hsub
  intro v hv ξ
  rw [he,hv,zero_mul]

private def offDiag : ASDAdjoint.AdjointModel →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => actualRead Y 0 1
      map_add' := fun Y Z => by rw [map_add,Matrix.add_apply]
      map_smul' := fun c Y => by rw [map_smul,Matrix.smul_apply]; rfl }

private theorem offDiag_eq (Y : ASDAdjoint.AdjointModel) :
    offDiag Y = ASDAdjoint.modelMatrix Y 0 1 := by
  change actualRead Y 0 1 = _
  rw [actualRead_eq]

private theorem realAxis (w : ℂ) :
    ASDAdjoint.modelMatrix (actualProject (X w)) = X w := by
  rw [projectRead]
  exact skewTracePart_fixed _ ((mem_su2 _).mp (X_mem_su2 w))

private theorem decompose (Y Y₁ Y₂ : ASDAdjoint.AdjointModel)
    (h₁ : ASDAdjoint.modelMatrix Y₁ = X 1)
    (h₂ : ASDAdjoint.modelMatrix Y₂ = X Complex.I)
    (hy : ∃ w : ℂ, ASDAdjoint.modelMatrix Y = X w) :
    Y = (ASDAdjoint.modelMatrix Y 0 1).re • Y₁ + (ASDAdjoint.modelMatrix Y 0 1).im • Y₂ := by
  obtain ⟨w,hw⟩ := hy
  have h : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  rw [hw]
  change Y = w.re • Y₁ + w.im • Y₂
  apply actualRead_injective
  rw [map_add,map_smul,map_smul,actualRead_eq,actualRead_eq,actualRead_eq]
  change ASDAdjoint.modelMatrix Y =
    w.re • ASDAdjoint.modelMatrix Y₁ + w.im • ASDAdjoint.modelMatrix Y₂
  rw [hw,h₁,h₂,← spanX,h]

private theorem readAtSum (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (Ψ : ASDClosedGraph.TwoForm S.bundle)
    (p : PhysicalPoint S) (η₁ η₂ : ASDGeometry.TwoForm S.completion)
    (Y₁ Y₂ : ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    (∀ ξ, normalizedActualAdjointFrame S.bundle a.center p (Ψ p ξ) =
      η₁ p ξ • Y₁ + η₂ p ξ • Y₂) →
    readOriginalFullCurvature S Ψ p = readAt S a η₁ p Y₁ + readAt S a η₂ p Y₂ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro he
  let e := normalizedActualAdjointFrame S.bundle a.center p
  have h : (Ψ p).toContinuousMultilinearMap =
      ((η₁ p).smulRight (e.symm Y₁)).toContinuousMultilinearMap +
      ((η₂ p).smulRight (e.symm Y₂)).toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext
    intro ξ
    change Ψ p ξ = η₁ p ξ • e.symm Y₁ + η₂ p ξ • e.symm Y₂
    apply e.injective
    rw [map_add,map_smul,map_smul,e.apply_symm_apply,e.apply_symm_apply]
    exact he ξ
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
    ASDAdjoint.AdjointModel S.metricData.metric p ASDDomains.coefficientBasis
  have hu : readOriginalFullCurvature S Ψ p = R (Ψ p).toContinuousMultilinearMap :=
    unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric
      (fun v => (Ψ v).toContinuousMultilinearMap) p
  rw [hu,h,map_add]
  rfl

private theorem readNonzero (S : ASDSetup.Raw.{u} disk ν omega)
    (Ψ : ASDClosedGraph.TwoForm S.bundle) (p : PhysicalPoint S)
    (hp : Ψ p ≠ 0) : readOriginalFullCurvature S Ψ p ≠ 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
    ASDAdjoint.AdjointModel S.metricData.metric p ASDDomains.coefficientBasis
  have hu : readOriginalFullCurvature S Ψ p = R (Ψ p).toContinuousMultilinearMap :=
    unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric
      (fun v => (Ψ v).toContinuousMultilinearMap) p
  intro hz
  have he : (Ψ p).toContinuousMultilinearMap = 0 :=
    measured_tensor_readout_injective (V := ASDAdjoint.Fiber S.bundle) (p := 2)
      ASDAdjoint.AdjointModel S.metricData.metric ASDDomains.coefficientBasis p
      (hu.symm.trans (hz.trans (map_zero R).symm))
  apply hp
  apply ContinuousAlternatingMap.ext
  intro ξ
  exact congrArg (fun f => f ξ) he

def ExpectedChargedPairingSumB3081 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (a : NativePatch S.bundle) (U : Set (PhysicalPoint S))
      (Ψ : ASDClosedGraph.TwoForm S.bundle) (ψ₀ : PhysicalPoint S → ActualReadVector),
      IsOpen U → U ⊆ active S.bundle a →
      SmoothPhysicalDual S Ψ →
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric Ψ = Ψ →
      (∀ v ∈ U, (S.weight v)⁻¹ • ψ₀ v = readOriginalFullCurvature S Ψ v) →
      ∀ (p : PhysicalPoint S), p ∈ U → Ψ p ≠ 0 →
      (∀ ξ, ∃ w : ℂ, ASDAdjoint.modelMatrix
        (normalizedActualAdjointFrame S.bundle a.center p (Ψ p ξ)) = X w) →
      ∃ (ρ : PhysicalPoint S → ℝ) (η₁ η₂ : ASDGeometry.TwoForm S.completion)
        (Y₁ Y₂ : ASDAdjoint.AdjointModel),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ U ∧
        (∀ᶠ v in 𝓝 p, ρ v = 1) ∧
        (∀ v ξ, η₁ v ξ = ρ v *
          (ASDAdjoint.modelMatrix (normalizedActualAdjointFrame S.bundle a.center v (Ψ v ξ)) 0 1).re) ∧
        (∀ v ξ, η₂ v ξ = ρ v *
          (ASDAdjoint.modelMatrix (normalizedActualAdjointFrame S.bundle a.center v (Ψ v ξ)) 0 1).im) ∧
        (∀ η, η = η₁ ∨ η = η₂ →
          (∀ v, ASDGeometry.hodgeAt S.completion S.metricData.metric v (η v) = η v) ∧
          smoothPhysicalTest S η ∧ ContinuousOn (normalizedL S a η ψ₀) U) ∧
        ASDAdjoint.modelMatrix Y₁ = X 1 ∧ ASDAdjoint.modelMatrix Y₂ = X Complex.I ∧
        readOriginalFullCurvature S Ψ p = readAt S a η₁ p Y₁ + readAt S a η₂ p Y₂ ∧
        normalizedL S a η₁ ψ₀ p Y₁ + normalizedL S a η₂ ψ₀ p Y₂ =
          ‖readOriginalFullCurvature S Ψ p‖ ^ 2 ∧
        0 < ‖readOriginalFullCurvature S Ψ p‖ ^ 2 ∧
        ∃ η, (η = η₁ ∨ η = η₂) ∧
          ∃ (w : ℂ) (Y : ASDAdjoint.AdjointModel), ASDAdjoint.modelMatrix Y = X w ∧
            0 < normalizedL S a η ψ₀ p Y

theorem the_two_charged_physical_components_sum_to_the_original_squared_pairing :
    ExpectedChargedPairingSumB3081.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro a U Ψ ψ₀ ho ha hΨ hsd hψ p hp hn hc
  obtain ⟨ρ,F,hρ,hF,hρF,hFU,hρ1⟩ := regular_end_bump S.completion p U ho hp
  have hρU : tsupport ρ ⊆ U := hρF.trans hFU
  have hcp : HasCompactSupport ρ := hF.of_isClosed_subset (isClosed_tsupport _) hρF
  obtain ⟨η₁,h₁,t₁⟩ := every_smooth_cut_read_of_the_original_selfdual_dual_is_an_actual_test
    S a U Ψ ψ₀ ho ha hΨ hsd hψ ρ (Complex.reCLM.comp offDiag) hρ hρU
  obtain ⟨η₂,h₂,t₂⟩ := every_smooth_cut_read_of_the_original_selfdual_dual_is_an_actual_test
    S a U Ψ ψ₀ ho ha hΨ hsd hψ ρ (Complex.imCLM.comp offDiag) hρ hρU
  let Y₁ := actualProject (X 1)
  let Y₂ := actualProject (X Complex.I)
  have hy₁ : ASDAdjoint.modelMatrix Y₁ = X 1 := realAxis 1
  have hy₂ : ASDAdjoint.modelMatrix Y₂ = X Complex.I := realAxis Complex.I
  have he := readAtSum S a Ψ p η₁ η₂ Y₁ Y₂ (by
    intro ξ
    rw [h₁,h₂,hρ1.self_of_nhds,one_mul,one_mul]
    simp only [ContinuousLinearMap.comp_apply,offDiag_eq,Complex.reCLM_apply,Complex.imCLM_apply]
    exact decompose _ _ _ hy₁ hy₂ (hc ξ))
  have hsq : normalizedL S a η₁ ψ₀ p Y₁ + normalizedL S a η₂ ψ₀ p Y₂ =
      ‖readOriginalFullCurvature S Ψ p‖ ^ 2 := by
    change inner ℝ ((S.weight p)⁻¹ • ψ₀ p) (readAt S a η₁ p Y₁) +
      inner ℝ ((S.weight p)⁻¹ • ψ₀ p) (readAt S a η₂ p Y₂) = _
    rw [← inner_add_right,← he,hψ p hp,real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖readOriginalFullCurvature S Ψ p‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (readNonzero S Ψ p hn)) _
  refine ⟨ρ,η₁,η₂,Y₁,Y₂,hρ,hcp,hρU,hρ1,?_,?_,?_,hy₁,hy₂,he,hsq,hpos,?_⟩
  · intro v ξ
    rw [h₁,ContinuousLinearMap.comp_apply,offDiag_eq]
    rfl
  · intro v ξ
    rw [h₂,ContinuousLinearMap.comp_apply,offDiag_eq]
    rfl
  · intro η h
    rcases h with rfl | rfl
    · exact t₁
    · exact t₂
  · by_cases h : 0 < normalizedL S a η₁ ψ₀ p Y₁
    · exact ⟨η₁,Or.inl rfl,1,Y₁,hy₁,h⟩
    · exact ⟨η₂,Or.inr rfl,Complex.I,Y₂,hy₂,by linarith only [h,hsq,hpos]⟩

end KnotHolonomy.ProofExecution20261113.OriginalChargedDualSuppliesItsTwoPhysicalSelfDualTests
