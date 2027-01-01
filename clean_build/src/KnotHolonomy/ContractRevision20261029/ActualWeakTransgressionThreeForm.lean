import KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPointwise
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
The actual relative Chern--Simons polynomial is a genuine alternating
three-form on the original tangent and adjoint fibers. Its coefficient
bound is exactly the previously proved intrinsic bound, for the SAME weak
zero/first jet and represented reference curvature.

This constructs a form from those already supplied physical tensors;
it does not give a smooth representative of a weak solution or assume
the exterior derivative / global Stokes identity still required by R2.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionL1
open KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionPointwise

universe u v
variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    {T : Type v} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

/-- The original trace pairing, applied to a one-form and a two-form,
as a continuous linear map into alternating two-forms. -/
def traceOneTwoPre
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) :
    T →L[ℝ] (T [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    (((ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ T (AdjointFiber V) ℝ).flip B).comp
      ((((-2 : ℝ) • innerSL ℝ (E := AdjointFiber V)).comp
        (connectionLinear V a)).toLinearMap))

theorem traceOneTwoPre_apply
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) (X : T) (w : Fin 2 → T) :
    traceOneTwoPre V a B X w = realTraceProduct V (a ![X]) (B w) := by
  change (-2 : ℝ) * ⟪connectionLinear V a X, B w⟫_ℝ = _
  rw [connectionLinear_apply, realTraceProduct_eq]

/-- The genuine alternating form tr(a wedge B), with the standard three
signed shuffles and the unchanged physical trace. -/
def traceOneTwoWedge
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) : T [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (traceOneTwoPre V a B)

theorem traceOneTwoWedge_apply
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => T) (AdjointFiber V))
    (B : T [⋀^Fin 2]→L[ℝ] AdjointFiber V) (w : Fin 3 → T) :
    traceOneTwoWedge V a B w =
      realTraceProduct V (a ![w 0]) (B ![w 1, w 2]) -
      realTraceProduct V (a ![w 1]) (B ![w 0, w 2]) +
      realTraceProduct V (a ![w 2]) (B ![w 0, w 1]) := by
  have h0 : Fin.removeNth (0 : Fin 3) w = ![w 1, w 2] := by
    ext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) w = ![w 0, w 2] := by
    ext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) w = ![w 0, w 1] := by
    ext i; fin_cases i <;> rfl
  simp only [traceOneTwoWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ,
    pow_zero, pow_one, one_smul, neg_smul, smul_eq_mul]
  norm_num
  change Fin.tail w = ![w 1, w 2] at h0
  rw [h0, h1, h2]
  simp only [traceOneTwoPre_apply]
  ring

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G)

/-- The actual relative three-form for arbitrary genuine physical tensors.
Its definition contains neither a weak derivative conclusion nor an
integrated characteristic identity. -/
def relativeTransgressionThreeForm
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  exact (2 : ℝ) • traceOneTwoWedge (E.Fiber q) (T := TangentSpace (𝓡 4) q) (a q) (Fref q) +
    traceOneTwoWedge (E.Fiber q) (T := TangentSpace (𝓡 4) q) (a q)
      (antisymmetricDerivative (E.Fiber q) (da q)) +
    (2 / 3 : ℝ) • traceOneTwoWedge (E.Fiber q) (T := TangentSpace (𝓡 4) q) (a q)
      (connectionCommutator (E.Fiber q) (T := TangentSpace (𝓡 4) q) (a q))

/-- Every coefficient from the analytic bound is literally an evaluation
of this same genuine alternating three-form. -/
theorem relativeTransgressionThreeForm_metricFrame
    (g : ASDGeometry.Metric G)
    (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
    (Fref : ASDClosedGraph.TwoForm E) (q : ASDGeometry.Complement G)
    (i j k : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    relativeTransgressionThreeForm E a da Fref q
      ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q j,
        CovariantSobolev.metricFrame g q k] =
      relativeTransgressionMetricCoefficient E g a da Fref q i j k := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedSpace ℝ (Model 4))
  simp only [relativeTransgressionThreeForm, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, traceOneTwoWedge_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    antisymmetricDerivative_apply, connectionCommutator_apply]
  unfold relativeTransgressionMetricCoefficient relativeTransgressionTerm
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail]
  ring

variable {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The very same weak solution's true relative three-form is controlled
by the scalar envelope whose global L1 and attached-tail vanishing were
proved from the unchanged original hypotheses. -/
theorem actualWeakTransgressionThreeForm_bound
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (i j k : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    |relativeTransgressionThreeForm S.bundle
      (canonicalBackground S hS u.val) (canonicalDerivative S hS u.val)
      (referenceCurvature S u) q
      ![CovariantSobolev.metricFrame S.metricData.metric q i,
        CovariantSobolev.metricFrame S.metricData.metric q j,
        CovariantSobolev.metricFrame S.metricData.metric q k]| ≤
      12 * actualWeakTransgressionMajorant S hS u q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [relativeTransgressionThreeForm_metricFrame]
  exact actualWeakTransgressionMetricCoefficient_bound S hS u q i j k

#print axioms traceOneTwoWedge_apply
#print axioms relativeTransgressionThreeForm_metricFrame
#print axioms actualWeakTransgressionThreeForm_bound
end KnotHolonomy.ContractRevision20261029.ActualWeakTransgressionThreeForm
end
