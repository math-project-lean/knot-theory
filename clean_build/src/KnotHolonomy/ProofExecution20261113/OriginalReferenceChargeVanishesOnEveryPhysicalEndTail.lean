import KnotHolonomy.ProofExecution20261113.OriginalZeroConfigurationReadsTheActualSmoothReferenceCharge
import KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
import KnotHolonomy.ProofExecution20261113.OriginalTrueEndReciprocalWeightTestsItsActualLowEquation
import KnotHolonomy.ProofExecution20261113.OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open OriginalSameReferenceWeakPairHasItsStrongRelativeTransgression
open OriginalASDFlatReferenceHasItsActualFiniteJetEnergy
open KnotHolonomy.ProofExecution20261113.OriginalZeroConfigurationReadsTheActualSmoothReferenceCharge
open KnotHolonomy.ProofExecution20261113.OriginalEveryRegionReadsItsActualSignedChargeAndEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalReferenceChargeVanishesOnEveryPhysicalEndTail

universe u

open private zero_physical_realization from
  KnotHolonomy.ProofExecution20261113.OriginalZeroConfigurationReadsTheActualSmoothReferenceCharge

theorem the_original_reference_is_the_actual_zero_read_and_has_zero_charge_on_every_end_tail :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    let h := fun p : NativeP S => actualCompletedHeight disk p.val
    ∃ (x₀ : S.Configuration) (F₀ : ASDClosedGraph.TwoForm S.bundle), x₀.val = 0 ∧
      originalPairOneRealization S x₀ 0 ∧
      ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F₀ ∧
      sameNativeWeakCurvature S x₀ F₀ ∧
      MemLp (readOriginalFullCurvature S F₀) 2 S.measure ∧
      let κ₀ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F₀
      Integrable κ₀ S.measure ∧
      (∀ p : NativeP S, 1 < h p → F₀ p = 0 ∧ κ₀ p = 0) ∧
      (∀ t : ℝ, 1 < t → (∫ p in {p | t ≤ h p}, κ₀ p ∂S.measure) = 0) ∧
      ∀ (x : S.Configuration) (F : ASDClosedGraph.TwoForm S.bundle),
        sameNativeWeakCurvature S x F →
        ∃ a : ASDAdjoint.CovariantTensor S.bundle 1,
          originalPairOneRealization S x a ∧
          Integrable (ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F) S.measure := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let E := S.bundle
  let g := S.metricData.metric
  intro hν hGeom hNormal hFlat hFrames h
  obtain ⟨_,x₀,hx₀,hweak,_⟩ :=
    the_original_zero_configuration_reads_the_actual_smooth_reference_charge
      S hν hGeom hNormal hFlat hFrames
  obtain ⟨F₀,href,_,_,_,hEnd,hFin,_⟩ :=
    the_same_original_flat_reference_curvature_has_all_native_finite_jets
      S hν hGeom hNormal hFlat hFrames
  have hreal : originalPairOneRealization S x₀ 0 :=
    zero_physical_realization S 1 (S.order-1) (fun _ => 1) x₀ hx₀
  have hw := hweak F₀ href
  obtain ⟨_,_,hInt,_,hSplit,_⟩ :=
    the_same_original_weak_curvature_has_its_signed_energy_on_every_region
      S hν hGeom hNormal hFlat hFrames x₀ F₀ hw
  let κ₀ := ASDClosedGraph.curvatureKappaDensity S.bundle S.metricData.metric F₀
  have hReadZero (F : ASDClosedGraph.TwoForm S.bundle) (q : P) (hq : F q = 0) :
      readOriginalFullCurvature S F q = 0 := by
    ext i
    simp [readOriginalFullCurvature, CovariantWeakSobolev.weightedTensor, hq,
      CovariantSobolev.metricFiberCoefficient]
  have hzero (q : P) (hq : 1 < h q) : F₀ q = 0 ∧ κ₀ q = 0 := by
    obtain ⟨side,p,_,he⟩ :=
      actual_completed_height_above_core_is_on_an_original_end disk 1 (by norm_num) q.val hq
    change ASDGeometry.openEndMap (d := disk) side p = q.val at he
    have hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk) := by
      rw [he]
      exact q.property
    have ht : 1 < p.2.val := by
      change 1 < actualCompletedHeight disk q.val at hq
      rwa [← he, actualCompletedHeight_openEnd] at hq
    have heq : ASDGeometry.endPoint G side p hp = q := Subtype.ext he
    have hFq := hEnd side p ht hp
    rw [heq] at hFq
    refine ⟨hFq,?_⟩
    have hEval (w : Fin 2 → TangentSpace (𝓡 4) q) : F₀ q w = 0 :=
      DFunLike.congr_fun hFq w
    have hRaised (i j : Fin 4) : ASDGeometry.raisedCoefficient G g q (F₀ q) i j = 0 := by
      unfold ASDGeometry.raisedCoefficient
      apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro l _
      rw [hEval, smul_zero]
    have hH : ASDGeometry.hodgeAt G g q (F₀ q) = 0 := by
      unfold ASDGeometry.hodgeAt
      apply Finset.sum_eq_zero
      intro i _
      rw [hRaised]
      apply ContinuousAlternatingMap.ext
      intro v
      change (ASDGeometry.twoFormBasis G q i v) •
        (ASDGeometry.volumeCoefficient G g q • (0 : ASDAdjoint.Fiber E q)) = 0
      rw [smul_zero, smul_zero]
    have hPlus : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F₀ q = 0 := by
      change (1 / 2 : ℝ) • (F₀ q + ASDGeometry.hodgeAt G g q (F₀ q)) = 0
      rw [hH,hFq,add_zero]
      apply ContinuousAlternatingMap.ext
      intro v
      change (1 / 2 : ℝ) • (0 : ASDAdjoint.Fiber E q) = 0
      exact smul_zero _
    have hs : ‖readOriginalFullCurvature S F₀ q‖^2 / 2 =
        4 * Real.pi^2 * κ₀ q + 2 * (‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F₀) q‖^2 / 2) := hSplit q
    rw [hReadZero F₀ q hFq,hReadZero _ q hPlus] at hs
    have hprod : 4 * Real.pi^2 * κ₀ q = 0 := by
      simpa only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,mul_zero,add_zero]
        using hs.symm
    exact (mul_eq_zero.mp hprod).resolve_left (by positivity)
  refine ⟨x₀,F₀,hx₀,hreal,href,hw,hFin,hInt,hzero,?_,?_⟩
  · intro t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro q hq
    exact (hzero q (ht.trans_le hq)).2
  · intro x F hF
    obtain ⟨_,_,hκ,_⟩ :=
      the_same_original_weak_curvature_has_its_signed_energy_on_every_region
        S hν hGeom hNormal hFlat hFrames x F hF
    obtain ⟨a,_,_,ha,_⟩ := hF
    exact ⟨a,ha,hκ⟩

end KnotHolonomy.ProofExecution20261113.OriginalReferenceChargeVanishesOnEveryPhysicalEndTail
