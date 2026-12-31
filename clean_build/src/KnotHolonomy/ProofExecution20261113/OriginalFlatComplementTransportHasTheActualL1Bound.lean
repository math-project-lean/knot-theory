import KnotHolonomy.ProofExecution20261113.OriginalUnitaryParallelSolutionsAreStableUnderTheActualL1Difference
import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalUnitaryParallelSolutionsAreStableUnderTheActualL1Difference
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatComplementTransportHasTheActualL1Bound

theorem actual_flat_transport_on_the_full_curve_has_the_same_uniform_l1_bound :
  ∀ (K : Representative) (A D : FlatConnection K) (γ : C(ℝ, Complement K)),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ →
      let T := fun F : FlatConnection K =>
        complementFlatTransport K F.val.val F.val.property.1 F.val.property.2 F.property
          (Path.Homotopic.Quotient.mk (frameRealCurvePath γ))
      ‖(T A : Matrix2) - (T D : Matrix2)‖ ≤ 8 *
        ∫ t : unitInterval, ‖A.val.val (γ t) (realCurveTangent (𝓡 3) γ t) -
          D.val.val (γ t) (realCurveTangent (𝓡 3) γ t)‖ ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ)) := by
  intro K A D γ hγ T
  let B (F : FlatConnection K) := curveCoefficient (𝓡 3) F.val.val γ
  let R (F : FlatConnection K) := parallelFrameRealTransport (E := ComplementCoordinates)
    (complementParallelCover K F.val.val F.val.property.1 F.val.property.2 F.property)
    F.val.val (complementParallelFrame K F.val.val F.val.property.1 F.val.property.2 F.property)
    (complementParallelFrame_mdifferentiableAt K F.val.val F.val.property.1 F.val.property.2 F.property)
    (complementParallelFrame_mvfderiv K F.val.val F.val.property.1 F.val.property.2 F.property) γ
  let U (F : FlatConnection K) (t : ℝ) : Matrix2 := R F t
  have hc (F : FlatConnection K) : Continuous (B F) :=
    (curveCoefficient_contDiff (𝓡 3) F.val.val F.val.property.2 γ hγ).continuous
  have hs (F : FlatConnection K) (t : ℝ) : B F t ∈ su2 :=
    F.val.property.1 (γ t) (realCurveTangent (𝓡 3) γ t)
  have hzero (F : FlatConnection K) : U F 0 = 1 := by
    unfold U R
    exact congrArg (fun u : SU2 => (u : Matrix2))
      (parallelFrameRealTransport_zero (E := ComplementCoordinates) _ _ _ _ _ γ)
  have hone (F : FlatConnection K) : U F 1 = (T F : Matrix2) := by
    unfold U R
    exact congrArg (fun u : SU2 => (u : Matrix2))
      (parallelFrameRealTransport_one (E := ComplementCoordinates) _ _ _ _ _ γ)
  have hd (F : FlatConnection K) (t : ℝ) :
      HasDerivAt (U F) (-(B F t * U F t)) t :=
    parallelFrameRealTransport_hasDerivAt (E := ComplementCoordinates)
      (complementParallelCover K F.val.val F.val.property.1 F.val.property.2 F.property)
      F.val.val (complementParallelFrame K F.val.val F.val.property.1 F.val.property.2 F.property)
      (complementParallelFrame_mdifferentiableAt K F.val.val F.val.property.1 F.val.property.2 F.property)
      (complementParallelFrame_mvfderiv K F.val.val F.val.property.1 F.val.property.2 F.property)
      γ ((hγ t).mdifferentiableAt (by simp))
  have h := unitary_parallel_transport_has_an_absolute_linear_bound_in_the_l1_change_of_the_coefficient
    (B A) (B D) (U A) (U D) (hc A) (hc D) (hs A) (hs D) (hzero A) (hzero D)
    (fun t => (R A t).property) (fun t => (R D t).property) (hd A) (hd D)
  rw [hone A, hone D] at h
  let f := fun t => ‖B A t - B D t‖
  have hi : (∫ t : unitInterval, f t
      ∂(Measure.comap ((↑) : unitInterval → ℝ) (volume : Measure ℝ))) =
      ∫ t in (0 : ℝ)..1, f t := by
    calc
      _ = ∫ t in Icc (0 : ℝ) 1, f t := integral_subtype_comap measurableSet_Icc f
      _ = _ := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  exact h.trans_eq (congrArg (fun x : ℝ => 8 * x) hi.symm)

end KnotHolonomy.ProofExecution20261113.OriginalFlatComplementTransportHasTheActualL1Bound
