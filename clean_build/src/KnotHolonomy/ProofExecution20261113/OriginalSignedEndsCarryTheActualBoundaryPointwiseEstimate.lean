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

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedEndsCarryTheActualBoundaryPointwiseEstimate

universe u

open private uncut_signed_curvature_transport original_b2238_regions_supply_their_actual_uncut_b2481_reads
  mem_nativeEndRegion from
  KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open private norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa

private theorem excess_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Integrable g μ) (h0 : ∀ x, 0 ≤ g x) (k : ℝ) :
    Integrable (fun x => max (g x - k^2) 0) μ := by
  have hc : Continuous (fun r : ℝ => max (r - k^2) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  refine hg.mono' (hc.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (sq_nonneg _)) (h0 x)

theorem the_actual_uncut_end_read_has_the_pointwise_bound_of_the_original_boundary_gradient :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    S.GeometryConditions →
    ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ D : ℝ, 0 ≤ D →
        (∀ (e : Bool) (t : ℝ), 1 < t →
          ∀ A : SmoothConnection (ASDGeometry.endKnot (K := Knot) e),
            ∀ᵐ y ∂endBaseVolume Knot ν e, ‖formRows ν ((V e).gradient (path e t) A) y‖ ≤ D) →
        ∀ (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
          (F W : ASDClosedGraph.TwoForm S.bundle) (f z : PhysicalBodyRead S),
          actualTimedLift S «Π₀» V path (coreConnection S a) R W →
          sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
          ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
          ((fun q => z q) =ᵐ[S.measure] readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W)) →
          ∀ᵐ q ∂S.measure, ‖z q‖ ≤ 2 * Real.pi^2 * D := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  let : BorelSpace (NativeP S) := ⟨rfl⟩
  intro hS «Π₀» V path γ ε C M L B hγ D hD hgrad a R F W f z hLift hSlices hf hz
  have hoff := (actual_integrated_end_control S hS «Π₀» V path γ ε C M L B
    a R F W f z hγ hLift hSlices hf hz).1
  obtain ⟨hOpen, _hSep, c, hc⟩ :=
    original_b2238_regions_supply_their_actual_uncut_b2481_reads S hS
  let Z := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W
  let k := 2 * Real.pi^2 * D
  have hk : 0 ≤ k := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hD
  let J := fun q => max (‖readOriginalFullCurvature S Z q‖^2 - k^2) 0
  have hi : Integrable J S.measure :=
    excess_integrable (norm_sq_integrable (MemLp.ae_eq hz (Lp.memLp z)))
      (fun _ => sq_nonneg _) k
  have hend (e : Bool) : ∀ᵐ q ∂S.measure, q ∈ nativeEndRegion S.completion e → J q = 0 := by
    let : SFinite (endBaseVolume Knot ν e) := by dsimp [endBaseVolume]; infer_instance
    apply (ae_restrict_iff' (hOpen e).measurableSet).mp
    change J =ᵐ[S.measure.restrict (nativeEndRegion S.completion e)] 0
    have hJ0 : 0 ≤ J := fun _ => le_max_right _ _
    apply (integral_eq_zero_iff_of_nonneg hJ0 hi.restrict).mp
    obtain ⟨hJ, htransport⟩ := uncut_signed_curvature_transport S e (c e) (hc e) J hi
    rw [htransport]
    unfold uncutRealTimeProduct at hJ ⊢
    rw [integral_prod _ hJ]
    apply integral_eq_zero_of_ae
    filter_upwards [hSlices e (c e) (hc e),
      ae_restrict_mem (isOpen_Ioi : IsOpen (Ioi (1 : ℝ))).measurableSet] with t ht ht'
    obtain ⟨_U, G, han, hrow⟩ := ht ht'
    let A := R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht'⟩ ht'
    have hG : ∀ᵐ y ∂endBaseVolume Knot ν e, G y = formRows ν ((V e).gradient (path e t) A) y :=
      han.2.1
    apply integral_eq_zero_of_ae
    filter_upwards [hrow, hG, hgrad e t ht' A] with y hy hGy hDy
    have hGD : ‖G y‖ ≤ D := by rw [hGy]; exact hDy
    have hsq : (2 * Real.pi^2)^2 * ‖G y‖^2 ≤ k^2 := by
      unfold k
      rw [mul_pow (2 * Real.pi^2) D]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGD 2) (sq_nonneg _)
    exact max_eq_right (sub_nonpos.mpr (hy.1.le.trans hsq))
  filter_upwards [hz, hoff, hend false, hend true] with q hq hzero hleft hright
  by_cases h : ActiveEnd S q
  · obtain ⟨e, p, ht, hp, he⟩ := h
    have hreg := (mem_nativeEndRegion S.completion e q).mpr ⟨p, hp, ht, he.symm⟩
    have hj : J q = 0 := by
      cases e
      · exact hleft hreg
      · exact hright hreg
    change z q = readOriginalFullCurvature S Z q at hq
    rw [hq]
    have hle : ‖readOriginalFullCurvature S Z q‖^2 - k^2 ≤ J q := le_max_left _ _
    exact le_of_sq_le_sq (sub_nonpos.mp (hle.trans_eq hj)) hk
  · rw [hzero h, norm_zero]
    exact hk

end KnotHolonomy.ProofExecution20261113.OriginalSignedEndsCarryTheActualBoundaryPointwiseEstimate
