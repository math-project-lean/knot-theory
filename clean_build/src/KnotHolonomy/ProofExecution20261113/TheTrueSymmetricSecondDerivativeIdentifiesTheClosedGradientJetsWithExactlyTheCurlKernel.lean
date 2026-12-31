import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Jet := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev Skew := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev ballMeasure := (volume : Measure Space).restrict (Metric.ball 0 1)
private abbrev JetL2 := Lp Jet 2 ballMeasure
private abbrev SkewL2 := Lp Skew 2 ballMeasure

private def axis (i : Fin 3) : Space :=
  EuclideanSpace.single i (1 : ℝ)

private def gradient (u : Space → ℝ) (p : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ u p (axis i))

private def firstJet (b : Space → Space) (p : Space) : Jet :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space)
    (b p) (fun i => fderiv ℝ b p (axis i)))

private def skew (v : Jet) : Skew :=
  WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
    v ij.1.succ ij.2 - v ij.2.succ ij.1)

/-- The derivative slot of the first jet is the Hessian applied to the coordinate axis. -/
private theorem gradient_jet_derivative {u : Space → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (gradient u) ∧
    ∀ (p : Space) (i j : Fin 3),
      firstJet (gradient u) p i.succ j =
        fderiv ℝ (fderiv ℝ u) p (axis i) (axis j) := by
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hGrad : ContDiff ℝ 1 (gradient u) := by
    apply (contDiff_piLp 2).2
    intro j
    exact hDu.clm_apply contDiff_const
  refine ⟨hGrad, ?_⟩
  intro p i j
  have hGradientAt := (hGrad.differentiable one_ne_zero p).hasFDerivAt
  have hDuAt := (hDu.differentiable one_ne_zero p).hasFDerivAt
  have hLeft := (innerSL ℝ (axis j)).hasFDerivAt.comp p hGradientAt
  have hRight := (ContinuousLinearMap.apply ℝ ℝ (axis j)).hasFDerivAt.comp p hDuAt
  change HasFDerivAt (fun q => ⟪axis j, gradient u q⟫_ℝ) _ p at hLeft
  change HasFDerivAt (fun q => fderiv ℝ u q (axis j)) _ p at hRight
  have hCoordinate (q : Space) :
      ⟪axis j, gradient u q⟫_ℝ = fderiv ℝ u q (axis j) := by
    simp [axis, EuclideanSpace.inner_single_left, gradient]
  simp only [hCoordinate] at hLeft
  have hMaps := hLeft.fderiv.symm.trans hRight.fderiv
  have hEntry := congrArg (fun D : Space →L[ℝ] ℝ => D (axis i)) hMaps
  change ⟪axis j, fderiv ℝ (gradient u) p (axis i)⟫_ℝ =
    fderiv ℝ (fderiv ℝ u) p (axis i) (axis j) at hEntry
  change (fderiv ℝ (gradient u) p (axis i)) j = _
  simpa [axis, EuclideanSpace.inner_single_left] using hEntry

private theorem gradient_jet_skew {u : Space → ℝ} (hu : ContDiff ℝ 2 u) (p : Space) :
    skew (firstJet (gradient u) p) = 0 := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  change firstJet (gradient u) p i.succ j - firstJet (gradient u) p j.succ i = 0
  rw [(gradient_jet_derivative hu).2 p i j, (gradient_jet_derivative hu).2 p j i]
  exact sub_eq_zero.mpr ((hu.contDiffAt (x := p)).isSymmSndFDerivAt (by norm_num) |>.eq _ _)

private theorem represented_gradient_in_kernel
    (C : JetL2 →L[ℝ] SkewL2)
    (hC : ∀ z, ⇑(C z) =ᵐ[ballMeasure] fun p => skew (z p))
    {u : Space → ℝ} (hu : ContDiff ℝ 2 u) {z : JetL2}
    (hz : ⇑z =ᵐ[ballMeasure] firstJet (gradient u)) :
    C z = 0 := by
  apply Lp.ext
  filter_upwards [hC z, hz, Lp.coeFn_zero Skew 2 ballMeasure] with p hp hz' hZero
  calc
    (C z) p = skew (z p) := hp
    _ = skew (firstJet (gradient u) p) := congrArg skew hz'
    _ = 0 := gradient_jet_skew hu p
    _ = (0 : SkewL2) p := hZero.symm

private theorem fixed_of_kernel
    (R : JetL2 →L[ℝ] JetL2) (C : JetL2 →L[ℝ] SkewL2)
    (hCR : ∀ z, C (R z) = 0) {z : JetL2}
    (hEstimate : ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2)
    (hz : C z = 0) :
    R z = z := by
  have hCurl : C (z - R z) = 0 := by rw [map_sub, hz, hCR, sub_self]
  have hSquare : ‖z - R z‖ ^ 2 ≤ 0 := by simpa [hCurl] using hEstimate
  have hNorm : ‖z - R z‖ = 0 := by
    by_contra hNonzero
    have hPositive : 0 < ‖z - R z‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNonzero)
    exact (not_lt_of_ge hSquare) (sq_pos_of_pos hPositive)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hNorm)).symm

private theorem residual_difference
    (W : Submodule ℝ JetL2)
    (R : JetL2 →L[ℝ] JetL2) (C : JetL2 →L[ℝ] SkewL2)
    (hCR : ∀ z, C (R z) = 0)
    (hEstimate : ∀ z ∈ closure (W : Set JetL2),
      ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2)
    {x y : JetL2} (hx : x ∈ closure (W : Set JetL2)) (hy : y ∈ closure (W : Set JetL2)) :
    ‖(x - R x) - (y - R y)‖ ^ 2 ≤ (3/4 : ℝ) * ‖C x - C y‖ ^ 2 := by
  have hxy : x - y ∈ closure (W : Set JetL2) :=
    W.topologicalClosure.sub_mem (show x ∈ W.topologicalClosure from hx)
      (show y ∈ W.topologicalClosure from hy)
  have hResidual : (x - R x) - (y - R y) = (x - y) - R (x - y) := by
    rw [map_sub]
    abel
  have hCurl : C ((x - y) - R (x - y)) = C x - C y := by
    rw [map_sub C, hCR, sub_zero, map_sub]
  rw [hResidual, ← hCurl]
  exact hEstimate (x - y) hxy


theorem symmetric_derivatives_and_the_closed_div_curl_estimate_identify_every_curl_free_jet_as_a_fixed_gradient :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let sk := fun (v : V) => (WithLp.toLp 2
      (fun ij : Fin 3 × Fin 3 => v ij.1.succ ij.2 - v ij.2.succ ij.1) : Y)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let A := {z : H | ∃ u : E → ℝ, ContDiff ℝ 2 u ∧ (⇑z =ᵐ[μ] jet (grad u))}
    ∀ (W G : Submodule ℝ H) (R : H →L[ℝ] H) (C : H →L[ℝ] Lp Y 2 μ),
      closure (W : Set H) = closure Z → G ≤ W → (G : Set H) ⊆ A →
      Set.range R = closure (G : Set H) → (∀ x, R (R x) = R x) →
      (∀ z, ⇑(C z) =ᵐ[μ] fun p => sk (z p)) →
      (∀ z ∈ closure (W : Set H), ‖z - R z‖ ^ 2 ≤ (3/4 : ℝ) * ‖C (z - R z)‖ ^ 2) →
      closure (G : Set H) = closure A ∧
      (∀ z, C (R z) = 0) ∧
      (∀ z ∈ closure (W : Set H), (C z = 0 ↔ R z = z) ∧
        (z ∈ closure (G : Set H) ↔ C z = 0)) ∧
      (∀ x ∈ closure (W : Set H), ∀ y ∈ closure (W : Set H),
        ‖(x - R x) - (y - R y)‖ ^ 2 ≤ (3/4 : ℝ) * ‖C x - C y‖ ^ 2) ∧
      ∀ u : E → ℝ, ContDiff ℝ 2 u → ContDiff ℝ 1 (grad u) ∧
        (∀ p, sk (jet (grad u) p) = 0) ∧
        ∀ z : H, (⇑z =ᵐ[μ] jet (grad u)) → z ∈ closure (G : Set H) ∧ R z = z := by
  dsimp only
  intro W G R C hW hGW hGA hRange hIdem hC hEstimate
  have hClosedKernel : IsClosed {z : JetL2 | C z = 0} :=
    isClosed_eq C.continuous continuous_const
  have hKernelOnG : (G : Set JetL2) ⊆ {z : JetL2 | C z = 0} := by
    intro z hz
    obtain ⟨u, hu, hRep⟩ := hGA hz
    exact represented_gradient_in_kernel C hC hu hRep
  have hKernelOnClosure : closure (G : Set JetL2) ⊆ {z : JetL2 | C z = 0} :=
    closure_minimal hKernelOnG hClosedKernel
  have hCR (z : JetL2) : C (R z) = 0 := by
    apply hKernelOnClosure
    rw [← hRange]
    exact ⟨z, rfl⟩
  have hFixed (z : JetL2) (hz : z ∈ closure (W : Set JetL2)) :
      C z = 0 ↔ R z = z := by
    constructor
    · exact fixed_of_kernel R C hCR (hEstimate z hz)
    · intro hR
      exact hR ▸ hCR z
  have hRangeFixed (z : JetL2) : z ∈ closure (G : Set JetL2) ↔ R z = z := by
    rw [← hRange]
    constructor
    · rintro ⟨w, rfl⟩
      exact hIdem w
    · intro hz
      exact ⟨z, hz⟩
  have hRepresented {u : Space → ℝ} (hu : ContDiff ℝ 2 u) {z : JetL2}
      (hRep : ⇑z =ᵐ[ballMeasure] firstJet (gradient u)) :
      z ∈ closure (G : Set JetL2) ∧ R z = z := by
    have hzW : z ∈ closure (W : Set JetL2) := by
      rw [hW]
      exact subset_closure ⟨gradient u, (gradient_jet_derivative hu).1, hRep⟩
    have hzC := represented_gradient_in_kernel C hC hu hRep
    have hzR := (hFixed z hzW).1 hzC
    exact ⟨(hRangeFixed z).2 hzR, hzR⟩
  refine ⟨?_, hCR, ?_, ?_, ?_⟩
  · apply subset_antisymm (closure_mono hGA)
    apply closure_minimal _ isClosed_closure
    intro z hz
    obtain ⟨u, hu, hRep⟩ := hz
    exact (hRepresented hu hRep).1
  · intro z hz
    exact ⟨hFixed z hz, (hRangeFixed z).trans (hFixed z hz).symm⟩
  · intro x hx y hy
    exact residual_difference W R C hCR hEstimate hx hy
  · intro u hu
    exact ⟨(gradient_jet_derivative hu).1, gradient_jet_skew hu,
      fun z hRep => hRepresented hu hRep⟩

end KnotHolonomy.ProofExecution20261113.TheTrueSymmetricSecondDerivativeIdentifiesTheClosedGradientJetsWithExactlyTheCurlKernel

