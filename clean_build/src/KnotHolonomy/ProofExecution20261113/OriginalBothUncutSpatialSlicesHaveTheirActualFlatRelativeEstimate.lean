import KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral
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
open KnotHolonomy.ProofExecution20261113.OriginalSmallSpatialRowsControlTheirActualFlatRelativeChernIntegral

namespace KnotHolonomy.ProofExecution20261113.OriginalBothUncutSpatialSlicesHaveTheirActualFlatRelativeEstimate

universe u

open private norm_sq_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa

theorem the_actual_smooth_restrictions_on_both_sides_have_the_flat_relative_estimate_at_small_cuts :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    ∀ (c : ∀ e : Bool, NativeEndCylinder Knot e ≃ₜ ↥(nativeEndRegion S.completion e)),
      (∀ e, ActualUncutEndRead S e (c e)) →
      let pt := fun (e : Bool) (t : ℝ) (y : EndBase Knot e) => (c e (endTimeCylinder Knot e (t,y))).val
      let slice := fun (f : NativeP S → ℝ) (e : Bool) (t : ℝ) => ∫ y, f (pt e t y) ∂endBaseVolume Knot ν e
      ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (γ : ℝ) (ε C M L B : Bool → ℝ),
      smallSelection γ path ε C M L B →
      ∀ (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
          (F W : ASDClosedGraph.TwoForm S.bundle),
          sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
          let d := fun q => ‖readOriginalFullCurvature S F q‖^2 / (2 : ℝ)
          let E := slice d
          ∀ᵐ t : ℝ, ∀ ht : 1 < t, ∀ e : Bool,
            Integrable (fun y => d (pt e t y)) (endBaseVolume Knot ν e) →
            let A := R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
            let K := ASDGeometry.endKnot (K := Knot) e
            let μ := endBaseVolume Knot ν e
            MemLp (spatialRows ν A) 2 μ ∧
            (∫ y, ‖spatialRows ν A y‖^2 ∂μ) ≤ E e t ∧
            (E e t < (ε e)^2 →
              ∃ A₀ : SmoothConnection K,
              let δ := fun y => formRows ν A y - formRows ν A₀ y
              let q := quadraticRows ν A A₀
              let J := fun y => inner ℝ (δ y) (spatialRows ν A y - (1/3 : ℝ) • q y)
              (∀ y, spatialRows ν A₀ y = 0) ∧
              (∀ y, formRows ν ((V e).gradient (path e t) A₀) y = 0) ∧
              MemLp δ 2 μ ∧ MemLp q 2 μ ∧
              (∫ y, ‖δ y‖^2 ∂μ) ≤ (2 * C e)^2 * E e t ∧
              (∫ y, ‖q y‖^2 ∂μ) ≤ E e t ∧
              Integrable J μ ∧ |∫ y, J y ∂μ| ≤ (8/3 : ℝ) * C e * E e t) := by
  intro Knot disk ν omega S
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro c hc pt slice «Π₀» V path γ ε C M L B hsel a R F W hslices d E
  have hboth := ae_all_iff.mpr (fun e => hslices e (c e) (hc e))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hboth] with t ht'
  intro ht e hi A K μ
  obtain ⟨U, G, han, hrow⟩ := ht' ht e ht
  obtain ⟨hε, hC, hM, _⟩ := hsel e
  have hU : ‖U‖^2 ≤ E e t := by
    rw [← read_integral_sq U (fun y => U y) Filter.EventuallyEq.rfl]
    apply integral_mono_ae (norm_sq_integrable (Lp.memLp U)) hi
    filter_upwards [hrow] with y hy
    obtain ⟨T, hT⟩ := hy.2
    exact (le_add_of_nonneg_right (sq_nonneg ‖T‖)).trans_eq hT.symm
  refine ⟨MemLp.ae_eq han.1 (Lp.memLp U), (read_integral_sq U _ han.1).trans_le hU, ?_⟩
  intro hsmall
  have hlt : ‖U‖ < ε e :=
    (sq_lt_sq₀ (norm_nonneg U) hε.le).mp (hU.trans_lt hsmall)
  obtain ⟨A₀, hf, hz, hδ, hq, hd2, hq2, hiJ, hJ⟩ :=
    the_same_actual_small_spatial_rows_control_the_flat_relative_cubic_integral
      (V e) (path e t) A (ε e) (C e) (M e) (L e) (B e) U G hC hM han hlt
  refine ⟨A₀, ?_⟩
  intro δ q J
  exact ⟨hf, hz, hδ, hq,
    hd2.trans (mul_le_mul_of_nonneg_left hU (sq_nonneg _)),
    hq2.trans hU, hiJ,
    hJ.trans (mul_le_mul_of_nonneg_left hU (mul_nonneg (by norm_num) hC))⟩

end KnotHolonomy.ProofExecution20261113.OriginalBothUncutSpatialSlicesHaveTheirActualFlatRelativeEstimate
