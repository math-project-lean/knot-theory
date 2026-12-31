import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import KnotHolonomy.ProofExecution20261113.S4ClosedRoundDivergenceIntegral
import KnotHolonomy.ProofExecution20261113.S4RoundJetCoordinates
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4ProjectedScalarIntegrationByParts

open Manifold Module Bundle MeasureTheory
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric
open scoped Manifold ContDiff InnerProductSpace BigOperators

private abbrev X (j : Fin 5) (p : S4StereographicMetric.S4) :
    TangentSpace (𝓡 4) p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single j (1 : ℝ))

private abbrev c (j : Fin 5) (p : S4StereographicMetric.S4) : ℝ :=
  inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single j (1 : ℝ))

private abbrev μ := S4RoundVolume.roundVolume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B242:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_164600cd971d_B242_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B242" then
    IO.FS.withFile "B242_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private theorem roundInner_smul (p : S4) (a : ℝ) (v w : TangentSpace (𝓡 4) p) :
    roundInner p (a • v) w = a * roundInner p v w := by
  unfold roundInner
  rw [map_smul, map_smul, real_inner_smul_left]

private theorem roundInner_add (p : S4) (v w u : TangentSpace (𝓡 4) p) :
    roundInner p (v + w) u = roundInner p v u + roundInner p w u := by
  unfold roundInner
  rw [map_add, map_add, inner_add_left]

private theorem roundInner_comm (p : S4) (v w : TangentSpace (𝓡 4) p) :
    roundInner p v w = roundInner p w v := by
  unfold roundInner
  exact real_inner_comm _ _

private theorem projected_field_smooth (i : Fin 5) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (X i p)) :=
  S4TwistedDiracSmooth.projected_constant_field_smooth (EuclideanSpace.single i (1 : ℝ))

private theorem projected_trace (p : S4) :
    (∑ j : Fin 5, roundInner p (X j p) (X j p)) = 4 := by
  obtain ⟨hSquares, hGram, _⟩ := S4RoundJetCoordinates.round_projected_jet_coordinates ℂ p
  have hDiag (j : Fin 5) : roundInner p (X j p) (X j p) = 1 - (c j p) ^ 2 := by
    simpa [X, c, pow_two] using hGram j j
  have hc : (∑ j : Fin 5, (c j p) ^ 2) = 1 := hSquares
  simp_rw [hDiag]
  rw [Finset.sum_sub_distrib, hc]
  norm_num [Finset.sum_const]

run_cmd recordBoundary "PROJECTED_TRACE_END"

theorem round_projected_divergence_and_product :
  ∀ (i : Fin 5) (p : S4StereographicMetric.S4),
    let X := fun q : S4StereographicMetric.S4 =>
      S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
    let c := inner ℝ (p : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
    S4RoundWeightedDivergence.roundDivergence X p = -(4 * c) ∧
    ∀ g : S4StereographicMetric.S4 → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g →
      S4RoundWeightedDivergence.roundDivergence (fun q => g q • X q) p =
        mvfderiv (𝓡 4) g p (X p) - (4 * c) * g p := by
  intro i p
  change S4RoundWeightedDivergence.roundDivergence (X i) p = -(4 * c i p) ∧
    ∀ g : S4 → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g →
      S4RoundWeightedDivergence.roundDivergence (fun q => g q • X i q) p =
        mvfderiv (𝓡 4) g p (X i p) - (4 * c i p) * g p
  have hDeriv (j : Fin 5) : S4NativeProjectedConnection.projectedConnection (X i) p (X j p) = -(c i p) • X j p :=
    S4ProjectedCoordinateCovariantDerivative.projectedField_covariantDerivative
      (EuclideanSpace.single i (1 : ℝ)) p (X j p)
  have hTrace (V : (q : S4) → TangentSpace (𝓡 4) q) :
      S4RoundWeightedDivergence.roundDivergence V p = ∑ j : Fin 5, roundInner p
        (S4NativeProjectedConnection.projectedConnection V p (X j p)) (X j p) :=
    (S4RoundWeightedDivergence.roundDivergence_exact V).1 p
  constructor
  · rw [hTrace]
    simp_rw [hDeriv, roundInner_smul]
    rw [← Finset.mul_sum, projected_trace]
    ring
  · intro g hg
    let L := mvfderiv (𝓡 4) g p
    have hCov : S4NativeProjectedConnection.projectedConnection (fun q => g q • X i q) p =
        g p • S4NativeProjectedConnection.projectedConnection (X i) p + L.smulRight (X i p) :=
      S4NativeProjectedConnection.projectedConnection.isCovariantDerivativeOnUniv.leibniz
        ((projected_field_smooth i).contMDiffAt.mdifferentiableAt (by simp))
        (hg.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ p)
    have hAt (j : Fin 5) : S4NativeProjectedConnection.projectedConnection (fun q => g q • X i q) p (X j p) =
        g p • (-(c i p) • X j p) + L (X j p) • X i p := by
      rw [hCov]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, hDeriv]
    have hTerm (j : Fin 5) : roundInner p
        (S4NativeProjectedConnection.projectedConnection (fun q => g q • X i q) p (X j p)) (X j p) =
        (g p * -(c i p)) * roundInner p (X j p) (X j p) +
          roundInner p (X j p) (X i p) * L (X j p) := by
      rw [hAt, roundInner_add]
      simp only [roundInner_smul]
      rw [roundInner_comm p (X i p) (X j p)]
      ring
    have hFrame : (∑ j : Fin 5, roundInner p (X j p) (X i p) • X j p) = X i p :=
      (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2
        (X i p)
    have hLinear : (∑ j : Fin 5, roundInner p (X j p) (X i p) * L (X j p)) =
        L (X i p) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun v => L v) hFrame
    change S4RoundWeightedDivergence.roundDivergence (fun q => g q • X i q) p = L (X i p) - (4 * c i p) * g p
    rw [hTrace]
    simp_rw [hTerm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, projected_trace, hLinear]
    ring

run_cmd recordBoundary "REAL_PRODUCT_END"

private theorem correction_continuous (i : Fin 5) : Continuous (fun p : S4 => 4 * c i p) := by
  have h : Continuous (c i) := continuous_subtype_val.inner continuous_const
  exact continuous_const.mul h

private theorem real_integration_by_parts (i : Fin 5) (g : S4 → ℝ)
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) :
    Continuous (fun p => mvfderiv (𝓡 4) g p (X i p)) ∧
      (∫ p, mvfderiv (𝓡 4) g p (X i p) ∂μ) = ∫ p, (4 * c i p) * g p ∂μ := by
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let V : (p : S4) → TangentSpace (𝓡 4) p := fun p => g p • X i p
  have hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)) :=
    hg.smul_section (projected_field_smooth i)
  obtain ⟨hDivC, hDivI, hDivZero⟩ :=
    S4ClosedRoundDivergenceIntegral.round_integral_divergence_eq_zero V hV
  let w : S4 → ℝ := fun p => (4 * c i p) * g p
  have hWC : Continuous w := (correction_continuous i).mul hg.continuous
  have hWI : Integrable w μ := hWC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSplit : (fun p => mvfderiv (𝓡 4) g p (X i p)) =
      fun p => S4RoundWeightedDivergence.roundDivergence V p + w p := by
    funext p
    exact (eq_sub_iff_add_eq.mp ((round_projected_divergence_and_product i p).2 g hg)).symm
  rw [hSplit]
  refine ⟨hDivC.add hWC, ?_⟩
  change (∫ p, S4RoundWeightedDivergence.roundDivergence V p + w p ∂μ) = ∫ p, w p ∂μ
  rw [integral_add hDivI hWI, hDivZero, zero_add]

run_cmd recordBoundary "REAL_INTEGRAL_END"

private theorem complex_component_derivative (K : ℂ →L[ℝ] ℝ) (f : S4 → ℂ) (p : S4)
    (v : TangentSpace (𝓡 4) p) (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f p) :
    mvfderiv (𝓡 4) (fun q => K (f q)) p v = K (mvfderiv (𝓡 4) f p v) := by
  have hSmooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ K := K.contDiff.contMDiff
  have hK : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) K (f p) :=
    hSmooth.mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply p hK hf v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

run_cmd recordBoundary "COMPLEX_COMPONENT_CHAIN_END"

theorem round_projected_complex_integration_by_parts :
  ∀ (i : Fin 5) (f : S4StereographicMetric.S4 → ℂ),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    let X := fun q : S4StereographicMetric.S4 =>
      S4NativeProjectedConnection.tangentProjection q (EuclideanSpace.single i (1 : ℝ));
    let c := fun q : S4StereographicMetric.S4 =>
      inner ℝ (q : S4StereographicMetric.E5) (EuclideanSpace.single i (1 : ℝ));
    Integrable (fun p => mvfderiv (𝓡 4) f p (X p)) S4RoundVolume.roundVolume ∧
    Integrable (fun p => (4 * c p) • f p) S4RoundVolume.roundVolume ∧
    (∫ p, mvfderiv (𝓡 4) f p (X p) ∂S4RoundVolume.roundVolume) =
      ∫ p, (4 * c p) • f p ∂S4RoundVolume.roundVolume := by
  intro i f hf
  let d : S4 → ℂ := fun p => mvfderiv (𝓡 4) f p (X i p)
  let w : S4 → ℂ := fun p => (4 * c i p) • f p
  change Integrable d μ ∧ Integrable w μ ∧ (∫ p, d p ∂μ) = ∫ p, w p ∂μ
  letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let fRe : S4 → ℝ := fun p => (f p).re
  let fIm : S4 → ℝ := fun p => (f p).im
  have hRe : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fRe :=
    Complex.reCLM.contDiff.contMDiff.comp hf
  have hIm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fIm :=
    Complex.imCLM.contDiff.contMDiff.comp hf
  have hReD : (fun p => (d p).re) = fun p => mvfderiv (𝓡 4) fRe p (X i p) := by
    funext p
    exact (complex_component_derivative Complex.reCLM f p (X i p)
      (hf.contMDiffAt.mdifferentiableAt (by simp))).symm
  have hImD : (fun p => (d p).im) = fun p => mvfderiv (𝓡 4) fIm p (X i p) := by
    funext p
    exact (complex_component_derivative Complex.imCLM f p (X i p)
      (hf.contMDiffAt.mdifferentiableAt (by simp))).symm
  have hReW : (fun p => (w p).re) = fun p => (4 * c i p) * fRe p := by
    funext p
    change Complex.reCLM ((4 * c i p) • f p) = (4 * c i p) * Complex.reCLM (f p)
    rw [map_smul, smul_eq_mul]
  have hImW : (fun p => (w p).im) = fun p => (4 * c i p) * fIm p := by
    funext p
    change Complex.imCLM ((4 * c i p) • f p) = (4 * c i p) * Complex.imCLM (f p)
    rw [map_smul, smul_eq_mul]
  obtain ⟨hReC, hReIntegral⟩ := real_integration_by_parts i fRe hRe
  obtain ⟨hImC, hImIntegral⟩ := real_integration_by_parts i fIm hIm
  have hDR : Continuous (fun p => (d p).re) := by rw [hReD]; exact hReC
  have hDI : Continuous (fun p => (d p).im) := by rw [hImD]; exact hImC
  have hReconstruct : d = fun p => ((d p).re : ℂ) + ((d p).im : ℂ) * Complex.I :=
    funext fun p => (RCLike.re_add_im (d p)).symm
  have hDC : Continuous d := by
    have hComplex : Continuous (fun p => ((d p).re : ℂ) + ((d p).im : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hDR).add ((Complex.continuous_ofReal.comp hDI).mul continuous_const)
    exact hReconstruct.symm ▸ hComplex
  have hWC : Continuous w := (correction_continuous i).smul hf.continuous
  have hDInt : Integrable d μ := hDC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hWInt : Integrable w μ := hWC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hDInt, hWInt, ?_⟩
  apply Complex.ext
  · calc
      _ = ∫ p, (d p).re ∂μ := (integral_re hDInt).symm
      _ = ∫ p, (w p).re ∂μ := by rw [hReD, hReW]; exact hReIntegral
      _ = _ := integral_re hWInt
  · calc
      _ = ∫ p, (d p).im ∂μ := (integral_im hDInt).symm
      _ = ∫ p, (w p).im ∂μ := by rw [hImD, hImW]; exact hImIntegral
      _ = _ := integral_im hWInt

run_cmd recordBoundary "FULL_COMPLEX_INTEGRAL_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ProjectedScalarIntegrationByParts
