import KnotHolonomy.ProofExecution20261113.OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
import KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
import KnotHolonomy.Dots.Development.GaugeGeometry.GlobalCurvatureCovariance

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
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood


open GaugeGeometry
open OriginalVanishingConeRowsAreLiteralFlatnessAndZeroOneForms
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
open OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
set_option maxHeartbeats 17100000
set_option maxRecDepth 12300

namespace KnotHolonomy.ProofExecution20261113.OriginalSimultaneousSmoothGaugePreservesThePhysicalNormAndRelativeCubic

theorem the_same_smooth_gauge_preserves_flatness_bounded_differences_and_the_entire_physical_cubic :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun (A B : SmoothConnection K) p => formRows ν A p - formRows ν B p
    let M := fun (A B : SmoothConnection K) =>
      MemLp (a A B) 2 μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖a A B p‖ ≤ C
    let D := fun (A B : SmoothConnection K) =>
      -(1/3 : ℝ) * ∫ p, inner ℝ (a A B p) (quadraticRows ν A B p) ∂μ
    let flat := fun (A : SmoothConnection K) => ∀ p, spatialRows ν A p = 0
    ∀ g : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K,
      let T := fun A : SmoothConnection K => (act g A : SmoothConnection K)
      (∀ A, flat (T A) ↔ flat A) ∧
      ∀ A B, (∀ p, ‖a (T A) (T B) p‖ = ‖a A B p‖) ∧
        (M A B → M (T A) (T B)) ∧
        (∀ p, inner ℝ (a (T A) (T B) p) (quadraticRows ν (T A) (T B) p) =
          inner ℝ (a A B p) (quadraticRows ν A B p)) ∧
        D (T A) (T B) = D A B := by
  intro K ν hν μ a M D flat g T
  constructor
  · intro A
    have hf :=
      (the_original_cone_frame_detects_every_matrix_entry_and_both_full_native_curvature_slots
        K ν (Nat.cast_pos.mp hν)).2.2.2.1
    apply forall_congr'
    intro p
    rw [hf (T A) p, hf A p]
    exact complementCurvature_manifoldGaugeTransform_eq_zero_iff K A.val A.property.1
      A.property.2 g.val g.property p
  intro A B
  have hpoint (p : Complement K) :
      ‖a (T A) (T B) p‖ = ‖a A B p‖ ∧
      inner ℝ (a (T A) (T B) p) (quadraticRows ν (T A) (T B) p) =
        inner ℝ (a A B p) (quadraticRows ν A B p) := by
    let e := patchedConeFrame K (ν : ℝ) 1 p
    let R := fun (X Y : SmoothConnection K) (i : Fin 3) => X.val p (e i) - Y.val p (e i)
    let q := fun (r : Fin 3 → Matrix2) (i : Fin 3) =>
      r (coneHodgeFirst i) * r (coneHodgeSecond i) -
      r (coneHodgeSecond i) * r (coneHodgeFirst i)
    have hR (X Y : SmoothConnection K) (i : Fin 3) : R X Y i ∈ su2 :=
      su2.sub_mem (X.property.1 p (e i)) (Y.property.1 p (e i))
    have hread (X Y : SmoothConnection K) : a X Y p = traceRows (R X Y) := by
      apply PiLp.ext
      intro i
      change (Real.sqrt 2)⁻¹ • X.val p (e i.1) i.2.1 i.2.2 -
          (Real.sqrt 2)⁻¹ • Y.val p (e i.1) i.2.1 i.2.2 =
        (Real.sqrt 2)⁻¹ • (X.val p (e i.1) i.2.1 i.2.2 - Y.val p (e i.1) i.2.1 i.2.2)
      rw [smul_sub]
    let U : Matrix2 := g.val p
    let V : Matrix2 := ((g.val p)⁻¹ : SU2)
    let J := fun X : Matrix2 => U * X * V
    have hinv : V * U = 1 := by
      change (((g.val p)⁻¹ * g.val p : SU2) : Matrix2) = 1
      simp
    have hmul (X Y : Matrix2) : J X * J Y = J (X * Y) := by
      change U * X * V * (U * Y * V) = U * (X * Y) * V
      calc
        _ = U * X * (V * U) * Y * V := by simp only [mul_assoc]
        _ = _ := by rw [hinv, mul_one, mul_assoc U X Y]
    have hsub (X Y : Matrix2) : J X - J Y = J (X - Y) := by
      simp only [J, mul_sub, sub_mul]
    have htrace (X : Matrix2) : Matrix.trace (J X) = Matrix.trace X := by
      change Matrix.trace (U * X * V) = Matrix.trace X
      rw [Matrix.trace_mul_comm, ← mul_assoc, hinv, one_mul]
    let r := R A B
    let s := R (T A) (T B)
    have hs (i : Fin 3) : s i = J (r i) := by
      change (act g A).val p (e i) - (act g B).val p (e i) = J (A.val p (e i) - B.val p (e i))
      rw [KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act_apply,
        KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act_apply, ← hsub]
      exact sub_sub_sub_cancel_right _ _ _
    have hq (i : Fin 3) : q s i = J (q r i) := by
      unfold q
      rw [hs, hs, hmul, hmul, hsub]
    have hpair :=
      the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients
        s r 0 (hR (T A) (T B)) (hR A B)
    have hinner (X Y : Fin 3 → Matrix2) (hXY : ∀ i, X i = J (Y i)) :
        inner ℝ (traceRows s) (traceRows X) = inner ℝ (traceRows r) (traceRows Y) := by
      rw [hpair.1 X, hpair.2.1 Y]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs, hXY, hmul, htrace]
    rw [hread, hread]
    constructor
    · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hinner s r hs
    · exact hinner (q s) (q r) hq
  refine ⟨fun p => (hpoint p).1, ?_, fun p => (hpoint p).2, ?_⟩
  · rintro ⟨hLp, C, hC, hb⟩
    have hc : Continuous (a (T A) (T B)) :=
      (the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control
        K ν hν (T A) (T B)).1
    exact ⟨hLp.of_le hc.aestronglyMeasurable (Eventually.of_forall fun p => (hpoint p).1.le),
      C, hC, fun p => (hpoint p).1.le.trans (hb p)⟩
  · unfold D
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun p => (hpoint p).2)

end KnotHolonomy.ProofExecution20261113.OriginalSimultaneousSmoothGaugePreservesThePhysicalNormAndRelativeCubic
