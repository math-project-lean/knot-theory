import KnotHolonomy.FullContracts20261013.FloerConstruction
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy
import KnotHolonomy.Analysis.SU2BoundaryPlane
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention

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
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.ReferenceConnection
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 14000000
set_option maxRecDepth 10800

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatDiagonalCurveTransportReadsItsActualScalarIntegral

theorem the_actual_diagonal_coefficient_on_a_smooth_real_curve_gives_the_exact_deck_element_on_the_interval_and_every_matching_loop :
  ∀ (K : Representative) (A : FlatConnection K) (γ : C(ℝ, Complement K)),
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ →
    ∀ (c : ℝ → ℝ), Continuous c →
    (∀ t, A.val.val (γ t) (realCurveTangent (𝓡 3) γ t) =
      c t • KnotHolonomy.Analysis.SU2AngularConnection.H) →
    ∀ (freq v : ℝ) (k l : ℤ),
    (∫ t in (0 : ℝ)..1, c t) = -(2 * Real.pi) * (freq * (k : ℝ) + v * (l : ℝ)) →
      let d := deckHolonomy freq v (Multiplicative.ofAdd (k, l))
      complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
        (Path.Homotopic.Quotient.mk (frameRealCurvePath γ)) = d ∧
      ∀ (y : Complement K) (p : Path y y), (∀ t : unitInterval, p t = γ t) →
        holonomy A y (FundamentalGroup.fromPath ⟦p⟧) = d := by
  intro K A γ hγ c hc hcoeff freq v k l hphase d
  let T := complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
    (Path.Homotopic.Quotient.mk (frameRealCurvePath γ))
  let R := parallelFrameRealTransport (E := ComplementCoordinates)
    (complementParallelCover K A.val.val A.val.property.1 A.val.property.2 A.property)
    A.val.val (complementParallelFrame K A.val.val A.val.property.1 A.val.property.2 A.property)
    (complementParallelFrame_mdifferentiableAt K A.val.val A.val.property.1 A.val.property.2 A.property)
    (complementParallelFrame_mvfderiv K A.val.val A.val.property.1 A.val.property.2 A.property) γ
  let U := fun t : ℝ => (R t : Matrix2)
  have hzero : U 0 = 1 :=
    congrArg (fun u : SU2 => (u : Matrix2))
      (parallelFrameRealTransport_zero (E := ComplementCoordinates) _ _ _ _ _ γ)
  have hone : U 1 = (T : Matrix2) :=
    congrArg (fun u : SU2 => (u : Matrix2))
      (parallelFrameRealTransport_one (E := ComplementCoordinates) _ _ _ _ _ γ)
  have hd (t : ℝ) : HasDerivAt U
      (-(A.val.val (γ t) (realCurveTangent (𝓡 3) γ t) * U t)) t :=
    parallelFrameRealTransport_hasDerivAt (E := ComplementCoordinates)
      (complementParallelCover K A.val.val A.val.property.1 A.val.property.2 A.property)
      A.val.val (complementParallelFrame K A.val.val A.val.property.1 A.val.property.2 A.property)
      (complementParallelFrame_mdifferentiableAt K A.val.val A.val.property.1 A.val.property.2 A.property)
      (complementParallelFrame_mvfderiv K A.val.val A.val.property.1 A.val.property.2 A.property)
      γ ((hγ t).mdifferentiableAt (by simp))
  let P := fun t : ℝ => (-(∫ r in (0 : ℝ)..t, c r), (0 : ℝ))
  have hP (t : ℝ) : HasDerivAt P (-c t, 0) t := by
    have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact hint.neg.prodMk (hasDerivAt_const t (0 : ℝ))
  have hode (t : ℝ) : deriv U t + constantConnection 1 0 (deriv P t) * U t = 0 := by
    rw [(hd t).deriv, hcoeff, (hP t).deriv, constantConnection_apply]
    simp only [one_mul, zero_mul, add_zero, neg_neg, neg_add_cancel]
  have hnormal := normalizedTransport_unique_solution 1 0 P U
    (fun t => (hP t).differentiableAt) (fun t => (hd t).differentiableAt) hode 0 hzero 1
  have hscalar : phaseFunctional 1 0 (P 1 - P 0) =
      phaseFunctional freq v (deckEmbedding (k, l)) := by
    change 1 * (-(∫ r in (0 : ℝ)..1, c r) - -(∫ r in (0 : ℝ)..0, c r)) + 0 * (0 - 0) =
      freq * (2 * Real.pi * (k : ℝ)) + v * (2 * Real.pi * (l : ℝ))
    rw [hphase, intervalIntegral.integral_same]
    ring
  have hdeck : normalizedTransport 1 0 (P 0) (P 1) = d :=
    congrArg (KnotHolonomy.Analysis.SU2BoundaryAngular.boundaryTransport 1) hscalar
  have hT : T = d := by
    apply Subtype.ext
    exact hone.symm.trans (hnormal.trans (congrArg (fun u : SU2 => (u : Matrix2)) hdeck))
  refine ⟨hT, ?_⟩
  intro y p hp
  have h₀ : y = γ 0 := p.source.symm.trans (hp 0)
  have h₁ : y = γ 1 := p.target.symm.trans (hp 1)
  have hloop : p = (frameRealCurvePath γ).cast h₀ h₁ := by
    apply Path.ext
    exact funext hp
  change complementFlatTransport K A.val.val A.val.property.1 A.val.property.2 A.property
    (Path.Homotopic.Quotient.mk p) = d
  unfold complementFlatTransport
  rw [hloop, Path.Homotopic.Quotient.mk_cast, parallelFrameTransport_cast]
  exact hT

end KnotHolonomy.ProofExecution20261113.OriginalFlatDiagonalCurveTransportReadsItsActualScalarIntegral
