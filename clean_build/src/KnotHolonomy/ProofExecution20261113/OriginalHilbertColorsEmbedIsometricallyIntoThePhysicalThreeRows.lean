import KnotHolonomy.ProofExecution20261113.OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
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
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement
open SingularAnalysis SU2HilbertTrace
open OriginalNormalizedThreeRowCubicHasTheExactMixedTransgression

namespace KnotHolonomy.ProofExecution20261113.OriginalHilbertColorsEmbedIsometricallyIntoThePhysicalThreeRows

private theorem isometric_lift {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : V → W) (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ x y) :
    ∃ e : V →ₗᵢ[ℝ] W, ∀ x, e x = f x := by
  have ha (x y : V) : f (x + y) = f x + f y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h]
    ring
  have hs (r : ℝ) (x : V) : f (r • x) = r • f x := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h]
    ring
  let L : V →ₗ[ℝ] W := { toFun := f, map_add' := ha, map_smul' := hs }
  exact ⟨L.isometryOfInner h, fun _ => rfl⟩

theorem the_actual_three_color_rows_preserve_inner_products_norms_and_square_integrability_in_both_directions :
  let V := PiLp 2 (fun _ : Fin 3 => HilbertSU2)
    let E := fun a : V => traceRows (fun i => SU2HilbertTrace.toMatrix (a i))
    (∀ a b : V, inner ℝ (E a) (E b) = inner ℝ a b) ∧
    (∀ a : V, ‖E a‖ = ‖a‖) ∧
    ∃ (e : V →ₗᵢ[ℝ] Triples) (r : Triples →L[ℝ] V),
      (∀ a : V, e a = E a) ∧
      (∀ a : V, r (E a) = a) ∧
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (a : X → V),
        MemLp (fun p => E (a p)) 2 μ ↔ MemLp a 2 μ := by
  intro V E
  let rows := fun (a : V) (i : Fin 3) => SU2HilbertTrace.toMatrix (a i)
  have hm (a : V) (i : Fin 3) : rows a i ∈ su2 := (SU2HilbertTrace.toActual (a i)).property
  have hi (a b : V) : inner ℝ (E a) (E b) = inner ℝ a b := by
    have ht :=
      the_original_three_row_inner_product_and_the_flat_triangle_have_the_exact_trace_coefficients
        (rows a) (rows b) 0 (hm a) (hm b)
    refine (ht.1 (rows b)).trans ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => (SU2HilbertTrace.inner_eq_neg_half_trace (a i) (b i)).symm
  obtain ⟨e, he⟩ := isometric_lift E hi
  obtain ⟨R, hR⟩ := LinearMap.exists_leftInverse_of_injective e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)
  let r : Triples →L[ℝ] V := R.toContinuousLinearMap
  have hr (a : V) : r (E a) = a := by
    rw [← he a]
    exact DFunLike.congr_fun hR a
  refine ⟨hi, fun a => by rw [← he a, e.norm_map], e, r, he, hr, ?_⟩
  intro X _ μ a
  constructor
  · intro h
    have heq : r ∘ (fun p => E (a p)) = a := funext fun p => hr (a p)
    rw [← heq]
    exact r.comp_memLp' h
  · intro h
    have heq : (fun p => E (a p)) = e.toContinuousLinearMap ∘ a :=
      funext fun p => (he (a p)).symm
    rw [heq]
    exact e.toContinuousLinearMap.comp_memLp' h

end KnotHolonomy.ProofExecution20261113.OriginalHilbertColorsEmbedIsometricallyIntoThePhysicalThreeRows
