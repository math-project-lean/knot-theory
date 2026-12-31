import KnotHolonomy.ProofExecution20261113.OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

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
open KnotHolonomy.ProofExecution20261113.OriginalHeightSlabsDisintegrateInTheTwoActualUncutEndCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryForcingIsRelativeOnEveryWholePhysicalTail

universe u

open private norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private uncut_signed_curvature_transport from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

theorem the_same_actual_boundary_forcing_satisfies_its_relative_energy_bound_on_every_whole_tail :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
          (F W : ASDClosedGraph.TwoForm S.bundle) (f z : PhysicalBodyRead S),
          sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
          ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
          ((fun q => z q) =ᵐ[S.measure] readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W)) →
          ∀ r : ℝ, 1 < r →
            let E := {q : NativeP S | r ≤ actualCompletedHeight disk q.val}
            (∫ q in E, ‖z q‖^2 ∂S.measure) ≤ γ^2 * (∫ q in E, ‖f q‖^2 / 2 ∂S.measure) := by
  intro K disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  let _ : BorelSpace (NativeP S) := ⟨rfl⟩
  intro hS «Π₀» V path γ ε C M L B hγ a R F W f z hSlices hf hz r hr E
  let Z := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W
  let U := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
  let J := fun q => ‖readOriginalFullCurvature S Z q‖^2
  have hIU : Integrable U S.measure := (norm_sq_integrable (MemLp.ae_eq hf (Lp.memLp f))).div_const 2
  have hIJ : Integrable J S.measure := norm_sq_integrable (MemLp.ae_eq hz (Lp.memLp z))
  let h := fun q : NativeP S => actualCompletedHeight disk q.val
  have hh : Continuous h :=
    (actualCompletedHeight_continuous disk).comp
      (continuous_subtype_val : Continuous (fun q : NativeP S => q.val))
  have hClosed : IsClosed E :=
    isClosed_le (continuous_const : Continuous (fun _ : NativeP S => r)) hh
  have hE : MeasurableSet E := hClosed.measurableSet
  let g := (Ici r).indicator (fun _ : ℝ => (1 : ℝ))
  have hg (t : ℝ) (ht : t ≤ 1) : g t = 0 :=
    Set.indicator_of_notMem (show t ∉ Ici r from not_le.mpr (lt_of_le_of_lt ht hr)) _
  obtain ⟨c, hc, _, _, htest⟩ :=
    the_original_physical_height_tests_disintegrate_on_the_two_actual_uncut_ends S hS
  let pt := fun (e : Bool) (t : ℝ) (y : EndBase K e) => (c e (endTimeCylinder K e (t,y))).val
  let slice := fun (H : NativeP S → ℝ) (e : Bool) (t : ℝ) =>
    ∫ y, H (pt e t y) ∂endBaseVolume K ν e
  let total := fun (H : NativeP S → ℝ) (t : ℝ) =>
    g t * (slice H false t + slice H true t)
  have htotal (H : NativeP S → ℝ) (hH : Integrable H S.measure) :
      Integrable (total H) volume ∧ (∫ q in E, H q ∂S.measure) = ∫ t, total H t := by
    have heq : (fun q => g (h q) * H q) = E.indicator H := by
      funext q
      by_cases hq : r ≤ h q
      · rw [Set.indicator_of_mem (show q ∈ E from hq)]
        unfold g
        rw [Set.indicator_of_mem (show h q ∈ Ici r from hq), one_mul]
      · rw [Set.indicator_of_notMem (show q ∉ E from hq)]
        unfold g
        rw [Set.indicator_of_notMem (show h q ∉ Ici r from hq), zero_mul]
    have hi : Integrable (fun q => g (h q) * H q) S.measure := by
      rw [heq]
      exact hH.indicator hE
    obtain ⟨hends, ht⟩ := htest H g hg hi
    constructor
    · have hsum : Integrable (fun t => g t * slice H false t + g t * slice H true t) volume :=
        (hends false).add (hends true)
      simpa only [total, mul_add] using hsum
    · rw [← integral_indicator hE, ← heq]
      exact ht
  have hEnd (e : Bool) : ∀ᵐ t : ℝ, 1 < t → slice J e t ≤ γ^2 * slice U e t := by
    let _ : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
    have hU := (uncut_signed_curvature_transport S e (c e) (hc e) U hIU).1
    unfold uncutRealTimeProduct at hU
    apply (ae_restrict_iff' measurableSet_Ioi).mp
    filter_upwards [hSlices e (c e) (hc e), hU.prod_right_ae,
      ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht hu ht'
    obtain ⟨F₀,G₀,han,hrow⟩ := ht ht'
    obtain ⟨hε,hC,_,hL,hB,hbound⟩ := hγ e
    have hcomp := actual_slice_comparison _ _ _ _ _ _ _ _ γ F₀ G₀ han hε hC hL hB (hbound t ht')
    let yq := fun y => (c e (endTimeCylinder K e (t,y))).val
    have hLeft : (∫ y, J (yq y) ∂endBaseVolume K ν e) = (2 * Real.pi^2)^2 * ‖G₀‖^2 := by
      rw [← read_integral_sq G₀ (fun y => G₀ y) Filter.EventuallyEq.rfl, ← integral_const_mul]
      exact integral_congr_ae (hrow.mono fun y hy => hy.1)
    have hRight : ‖F₀‖^2 ≤ ∫ y, U (yq y) ∂endBaseVolume K ν e := by
      rw [← read_integral_sq F₀ (fun y => F₀ y) Filter.EventuallyEq.rfl]
      apply integral_mono_ae (norm_sq_integrable (Lp.memLp F₀)) hu
      filter_upwards [hrow] with y hy
      obtain ⟨T,hT⟩ := hy.2
      exact (le_add_of_nonneg_right (sq_nonneg ‖T‖)).trans_eq hT.symm
    exact hLeft.le.trans (hcomp.trans (mul_le_mul_of_nonneg_left hRight (sq_nonneg _)))
  obtain ⟨hTJ, hJ⟩ := htotal J hIJ
  obtain ⟨hTU, hU⟩ := htotal U hIU
  have hzE : (∫ q in E, ‖z q‖^2 ∂S.measure) = ∫ q in E, J q ∂S.measure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hz] with q hq
    exact congrArg (fun v => ‖v‖^2) hq
  have hfE : (∫ q in E, ‖f q‖^2 / 2 ∂S.measure) = ∫ q in E, U q ∂S.measure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hf] with q hq
    exact congrArg (fun v => ‖v‖^2 / (2 : ℝ)) hq
  rw [hzE, hfE, hJ, hU, ← integral_const_mul]
  apply integral_mono_ae hTJ (hTU.const_mul _)
  filter_upwards [hEnd false, hEnd true] with t hL hR
  change g t * (slice J false t + slice J true t) ≤
    γ^2 * (g t * (slice U false t + slice U true t))
  by_cases ht : r ≤ t
  · have ht' := lt_of_lt_of_le hr ht
    have hgt : g t = 1 := Set.indicator_of_mem (show t ∈ Ici r from ht) _
    rw [hgt, one_mul, one_mul, mul_add]
    exact add_le_add (hL ht') (hR ht')
  · have hgt : g t = 0 := Set.indicator_of_notMem (show t ∉ Ici r from ht) _
    rw [hgt, zero_mul, zero_mul, mul_zero]

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryForcingIsRelativeOnEveryWholePhysicalTail
