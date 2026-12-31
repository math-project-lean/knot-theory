import KnotHolonomy.ProofExecution20261113.OriginalSignedEndsCarryTheActualBoundaryPointwiseEstimate
import KnotHolonomy.ProofExecution20261113.OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound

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
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalSignedEndsCarryTheActualBoundaryPointwiseEstimate
open KnotHolonomy.ProofExecution20261113.OriginalDominatedBoundaryGradientsHaveAnActualPhysicalPointwiseBound

namespace KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds

universe u

private theorem path_bound {K : Representative} (P : CobordismPerturbations.Data K)
    (h : P.CutoffConditions) (e : Bool) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ,
      ‖P.cutoff e t • P.fixed e + P.bump e t • P.transition e‖ ≤ R := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (1 : ℝ) 3)).exists_bound_of_continuousOn
    (h.bump_smooth e).continuous.continuousOn
  have hb (t : ℝ) : ‖P.bump e t‖ ≤ max C 0 := by
    by_cases ht : t ∈ tsupport (P.bump e)
    · have ht' := h.bump_support e ht
      exact (hC t ⟨ht'.1.le, ht'.2.le⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_right _ _
  refine ⟨‖P.fixed e‖ + max C 0 * ‖P.transition e‖,
    add_nonneg (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _)), ?_⟩
  intro t
  obtain ⟨h0, h1⟩ := h.cutoff_bounds e t
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1)
    (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

theorem the_same_original_boundary_divisors_control_both_actual_uncut_ends_before_all_traces :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions →
    ∃ budget : ∀ e : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) e) → ℝ,
      (∀ e g, 0 ≤ budget e g) ∧
      (∀ (e : Bool), let K := ASDGeometry.endKnot (K := Knot) e
       ∀ (P : WeightedFamily K) (V : SmoothGradientOutput ν P),
        ∃ (Q : WeightedFamily K) (T : Perturbation →L[ℝ] Perturbation) (VQ : SmoothGradientOutput ν Q),
          Q.generator = P.generator ∧
          (∀ i, Q.weight i = max (P.weight i) (budget e (P.generator i))) ∧
          (∀ i, P.weight i ≤ Q.weight i ∧ budget e (Q.generator i) ≤ Q.weight i) ∧
          ‖T‖ ≤ 1 ∧
          (∀ p i, coefficient P (T p) i = coefficient Q p i) ∧
          (∀ p A, seriesValue P (T p) A = seriesValue Q p A) ∧
          (∀ p A, VQ.gradient p A = V.gradient (T p) A) ∧
          (∀ (i : ℕ) (A : SmoothConnection K), VQ.gradient (lp.single 1 i (Q.weight i)) A =
            V.gradient (lp.single 1 i (P.weight i)) A) ∧
          (∀ (p : Perturbation) (A : SmoothConnection K),
            ∀ᵐ y ∂patchedConeMeasure K (ν : ℝ), ‖formRows ν (VQ.gradient p A) y‖ ≤ 2 * ‖p‖)) ∧
      ∀ P : CobordismPerturbations.Data Knot, P.CutoffConditions →
      (∀ e i, budget e ((P.family e).generator i) ≤ (P.family e).weight i) →
      ∀ V : ∀ e, SmoothGradientOutput ν (P.family e),
        let path := fun e t => P.cutoff e t • P.fixed e + P.bump e t • P.transition e
      ∃ D : ℝ, 0 ≤ D ∧
        (∀ (e : Bool) (t : ℝ), 1 < t →
          ∀ A : SmoothConnection (ASDGeometry.endKnot (K := Knot) e),
            ∀ᵐ y ∂endBaseVolume Knot ν e, ‖formRows ν ((V e).gradient (path e t) A) y‖ ≤ D) ∧
        ∀ (γ : ℝ) (ε C M L B : Bool → ℝ), smallSelection γ path ε C M L B →
        ∀ (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
          (F W : ASDClosedGraph.TwoForm S.bundle) (f z : PhysicalBodyRead S),
          actualTimedLift S P.family V path (coreConnection S a) R W →
          sameUncutPhysicalSlices S P.family V path γ ε C M L B a R F W →
          ((fun q => f q) =ᵐ[S.measure] readOriginalFullCurvature S F) →
          ((fun q => z q) =ᵐ[S.measure] readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W)) →
          ∀ᵐ q ∂S.measure, ‖z q‖ ≤ 2 * Real.pi^2 * D := by
  classical
  intro Knot disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let : MeasurableSpace (NativeP S) := borel _
  intro hν hS
  have hside := fun e : Bool =>
    the_same_weighted_boundary_family_has_its_actual_physical_pointwise_gradient_estimate
      (ASDGeometry.endKnot (K := Knot) e) ν (Nat.cast_pos.mpr hν)
  choose budget hbudget using hside
  refine ⟨budget, fun e => (hbudget e).1, fun e => (hbudget e).2.2, ?_⟩
  intro P hcut hdom V path
  choose R hR hpath using path_bound P hcut
  let D := 2 * max (R false) (R true)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) ((hR false).trans (le_max_left _ _))
  have hgrad (e : Bool) (t : ℝ) (_ht : 1 < t)
      (A : SmoothConnection (ASDGeometry.endKnot (K := Knot) e)) :
      ∀ᵐ y ∂endBaseVolume Knot ν e, ‖formRows ν ((V e).gradient (path e t) A) y‖ ≤ D := by
    have hle : R e ≤ max (R false) (R true) := by
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hb := ((hbudget e).2.1 (P.family e) (hdom e) (V e) (path e t) A).2
    exact hb.mono fun _ hy => hy.trans
      (mul_le_mul_of_nonneg_left ((hpath e t).trans hle) (by norm_num))
  refine ⟨D, hD, hgrad, ?_⟩
  intro γ ε C M L B hsmall
  exact the_actual_uncut_end_read_has_the_pointwise_bound_of_the_original_boundary_gradient
    S hS P.family V path γ ε C M L B hsmall D hD hgrad

end KnotHolonomy.ProofExecution20261113.OriginalDominatingDivisorsControlBothActualUncutEnds
