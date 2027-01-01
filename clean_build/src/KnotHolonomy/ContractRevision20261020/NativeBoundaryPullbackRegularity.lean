import KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature

/-! Regularity of the actual boundary connection after a genuine smooth
map from an open Euclidean domain. The pullback is the original native
coordinatePullback, in one common actual boundary chart. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeBoundaryPullbackRegularity
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

theorem originalBoundary_coordinatePullback_germ {K : Representative}
    (A : ModuliSmoothComplement.Connection K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → Complement K) (U : Set P) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,P) (𝓡 3) ∞ f U)
    (z : P) (hz : z ∈ U) :
    coordinatePullback (𝓡 3) A.val f =ᶠ[𝓝 z]
      pullbackForm ((extChartAt (𝓡 3) (f z)) ∘ f)
        (complementChartForm K A.val (f z)) := by
  let a := f z
  let y : P → ComplementCoordinates := (extChartAt (𝓡 3) a) ∘ f
  have hsrc : ∀ᶠ p in 𝓝 z, f p ∈ (extChartAt (𝓡 3) a).source :=
    (hf.continuousOn.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds
      (extChartAt_source_mem_nhds a)
  have he : (extChartAt (𝓡 3) a).symm ∘ y =ᶠ[𝓝 z] f := by
    filter_upwards [hsrc] with p hp
    exact (extChartAt (𝓡 3) a).left_inv hp
  filter_upwards [hsrc, hU.mem_nhds hz, he.eventuallyEq_nhds] with p hp hpU hpEq
  have hfp := hf.contMDiffAt (hU.mem_nhds hpU)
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

theorem originalBoundary_coordinatePullback_differentiableAt {K : Representative}
    (A : ModuliSmoothComplement.Connection K)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → Complement K) (U : Set P) (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ,P) (𝓡 3) ∞ f U)
    (z : P) (hz : z ∈ U) :
    DifferentiableAt ℝ (coordinatePullback (𝓡 3) A.val f) z := by
  let a := f z
  let y : P → ComplementCoordinates := (extChartAt (𝓡 3) a) ∘ f
  have hcp : ContMDiffAt (𝓡 3) 𝓘(ℝ,ComplementCoordinates) ∞
      (extChartAt (𝓡 3) a) (f z) :=
    contMDiffAt_extChartAt' (by
      change a ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) a).source
      exact mem_chart_source (EuclideanSpace ℝ (Fin 3)) a)
  have hy : ContDiffAt ℝ ∞ y z :=
    (hcp.comp z (hf.contMDiffAt (hU.mem_nhds hz))).contDiffAt
  have hA := (complementChartForm_contDiffAt K A.val A.property.2 a
    (mem_extChartAt_target a)).differentiableAt (by simp)
  exact (pullbackForm_differentiableAt y (complementChartForm K A.val a) z hA
    (hy.of_le (by simp))).congr_of_eventuallyEq
      (originalBoundary_coordinatePullback_germ A f U hU hf z hz)

#print axioms originalBoundary_coordinatePullback_differentiableAt

end KnotHolonomy.ContractRevision20261020.NativeBoundaryPullbackRegularity
