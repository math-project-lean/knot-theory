import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

/-! The original boundary-flatness predicate forces the literal matrix
curvature in every original boundary chart to vanish. The same holds after
an actual smooth coordinate pullback, including the spatial projection of
an original cylindrical end. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The actual chart differential and actual inverse chart differential
cancel on every coordinate vector. -/
theorem boundaryChartVelocity_inverse (K : Representative) (a : Complement K)
    (x : ComplementCoordinates) (hx : x ∈ (extChartAt (𝓡 3) a).target)
    (v : ComplementCoordinates) :
    chartVelocity K a ((extChartAt (𝓡 3) a).symm x)
      (mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = v := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 3) hx
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) h
  change chartVelocity K a ((extChartAt (𝓡 3) a).symm x)
      (mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) = v at hv
  exact hv

/-- No chart-flatness assumption is added: this follows from the original
globally defined boundary curvature and its verified chart independence. -/
theorem originalFlatBoundary_chart_curvature {K : Representative}
    (A : ModuliSmoothComplement.Connection K) (hA : ModuliSmoothComplement.IsFlat A)
    (a : Complement K) (x : ComplementCoordinates)
    (hx : x ∈ (extChartAt (𝓡 3) a).target) (v w : ComplementCoordinates) :
    matrixFormCurvature (complementChartForm K A.val a) x v w = 0 := by
  let p := (extChartAt (𝓡 3) a).symm x
  let V (u : ComplementCoordinates) : TangentSpace (𝓡 3) p :=
    mfderiv 𝓘(ℝ,ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) a).symm x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
  have hp : p ∈ (extChartAt (𝓡 3) a).source := (extChartAt (𝓡 3) a).map_target hx
  have h := complementCurvature_in_chart K A.val A.property.2 a p hp (V v) (V w)
  have hc : extChartAt (𝓡 3) a p = x := (extChartAt (𝓡 3) a).right_inv hx
  have hv := boundaryChartVelocity_inverse K a x hx v
  have hw := boundaryChartVelocity_inverse K a x hx w
  rw [hc, hv, hw] at h
  exact h.symm.trans (hA p (V v) (V w))

/-- Curvature of the literal coordinate pullback of a flat original
boundary connection is zero. Both derivatives are the actual ones. -/
theorem originalFlatBoundary_pullback_chart_curvature {K : Representative}
    (A : ModuliSmoothComplement.Connection K) (hA : ModuliSmoothComplement.IsFlat A)
    (a : Complement K) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (y : P → ComplementCoordinates) (z v w : P)
    (hy : ContDiffAt ℝ 2 y z) (hz : y z ∈ (extChartAt (𝓡 3) a).target) :
    matrixFormCurvature (pullbackForm y (complementChartForm K A.val a)) z v w = 0 := by
  rw [matrixFormCurvature_pullback y (complementChartForm K A.val a) z v w
    ((complementChartForm_contDiffAt K A.val A.property.2 a hz).differentiableAt (by simp)) hy]
  exact originalFlatBoundary_chart_curvature A hA a (y z) hz _ _

/-- The native manifold pullback is locally the coordinate pullback in
one genuine original boundary chart; all germ and chart conditions follow
from the given smooth map on its actual open domain. -/
theorem originalFlatBoundary_coordinatePullback_curvature {K : Representative}
    (A : ModuliSmoothComplement.Connection K) (hA : ModuliSmoothComplement.IsFlat A)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → Complement K) (U : Set P) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,P) (𝓡 3) ∞ f U)
    (z : P) (hz : z ∈ U) (v w : P) :
    matrixFormCurvature (coordinatePullback (𝓡 3) A.val f) z v w = 0 := by
  let a := f z
  let y : P → ComplementCoordinates := (extChartAt (𝓡 3) a) ∘ f
  have hsrc : ∀ᶠ p in 𝓝 z, f p ∈ (extChartAt (𝓡 3) a).source :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds
      (extChartAt_source_mem_nhds a)
  have he : (extChartAt (𝓡 3) a).symm ∘ y =ᶠ[𝓝 z] f := by
    filter_upwards [hsrc] with p hp
    exact (extChartAt (𝓡 3) a).left_inv hp
  have hform : coordinatePullback (𝓡 3) A.val f =ᶠ[𝓝 z]
      pullbackForm y (complementChartForm K A.val a) := by
    filter_upwards [hsrc, hU.mem_nhds hz, he.eventuallyEq_nhds] with p hp hpU hpEq
    have hfp := (hf.contMDiffAt (hU.mem_nhds hpU))
    have hcp : ContMDiffAt (𝓡 3) 𝓘(ℝ,ComplementCoordinates) ∞
        (extChartAt (𝓡 3) a) (f p) :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
    have hyp : DifferentiableAt ℝ y p :=
      ((hcp.comp p hfp).contDiffAt).differentiableAt (by simp)
    have hi := (complementChartInverse_contMDiffAt K a
      ((extChartAt (𝓡 3) a).map_source hp)).mdifferentiableAt (by simp)
    calc
      coordinatePullback (𝓡 3) A.val f p =
          coordinatePullback (𝓡 3) A.val ((extChartAt (𝓡 3) a).symm ∘ y) p :=
        (coordinatePullback_congr_of_eventuallyEq (𝓡 3) A.val hpEq).symm
      _ = pullbackForm y (complementChartForm K A.val a) p :=
        coordinatePullback_comp (𝓡 3) A.val _ y p hi hyp
  rw [matrixFormCurvature_congr_of_eventuallyEq hform v w]
  apply originalFlatBoundary_pullback_chart_curvature A hA a y z v w
  · have hcp : ContMDiffAt (𝓡 3) 𝓘(ℝ,ComplementCoordinates) ∞
        (extChartAt (𝓡 3) a) (f z) :=
      contMDiffAt_extChartAt' (by
        change a ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) a).source
        exact mem_chart_source (EuclideanSpace ℝ (Fin 3)) a)
    exact ((hcp.comp z (hf.contMDiffAt (hU.mem_nhds hz))).contDiffAt).of_le (by simp)
  · exact mem_extChartAt_target a

#print axioms originalFlatBoundary_chart_curvature
#print axioms originalFlatBoundary_coordinatePullback_curvature

end KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature
