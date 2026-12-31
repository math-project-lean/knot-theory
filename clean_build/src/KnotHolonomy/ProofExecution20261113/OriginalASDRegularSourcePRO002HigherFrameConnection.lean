import KnotHolonomy.ProofExecution20261113.LocalMetricFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul

noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFrameConnection

/-- Metric compatibility of the actual Levi-Civita connection gives a skew
matrix in the same anchored orthonormal frame. No preferred selector is used
as a smooth field: the anchor stays fixed throughout the neighborhood. -/
theorem actual_anchored_frame_connection_coefficients_are_skew
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric M) (a q : M)
    (hq : q ∈ (extChartAt (𝓡 4) a).source) (i j l : Fin 4) :
    LocalMetricFrame.correctionCoefficient g a i j l q =
      -LocalMetricFrame.correctionCoefficient g a i l j q := by
  classical
  let e := LocalMetricFrame.frameField g a
  have hDiff (k : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p, e k p⟩ : TangentBundle (𝓡 4) M)) q :=
    ((LocalMetricFrame.frameField_contMDiffOn g a k).contMDiffAt
      ((isOpen_extChartAt_source a).mem_nhds hq)).mdifferentiableAt (by simp)
  have hPair (x : M) (hx : x ∈ (extChartAt (𝓡 4) a).source) (b c : Fin 4) :
      g.tensor x (e b x) (e c x) = if b = c then 1 else 0 :=
    LocalMetricFrame.frameField_pair g a x hx b c
  have hLocal : (fun x => g.tensor x (e j x) (e l x)) =ᶠ[𝓝 q]
      fun _ => (if j = l then (1 : ℝ) else 0) := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hq] with x hx
    exact hPair x hx j l
  have hZero : mfderiv (𝓡 4) 𝓘(ℝ, ℝ)
      (fun x => g.tensor x (e j x) (e l x)) q = 0 := by
    simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using
      hLocal.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))
  have hSymm (k : Fin 4) (v : TangentSpace (𝓡 4) q) :
      g.tensor q (e k q) v = g.tensor q v (e k q) := by
    calc
      g.tensor q (e k q) v =
          g.tensor q (e k q) (∑ b : Fin 4, g.tensor q v (e b q) • e b q) :=
        congrArg (g.tensor q (e k q)) (LocalMetricFrame.frameField_expansion g a q hq v)
      _ = ∑ b : Fin 4, g.tensor q v (e b q) * g.tensor q (e k q) (e b q) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = g.tensor q v (e k q) := by simp [hPair q hq]
  have hc := LeviCivitaKoszul.metric_compatible g q (e i) (e j) (e l)
    (hDiff i) (hDiff j) (hDiff l)
  simp only [mvfderiv, hZero, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_apply] at hc
  rw [hSymm] at hc
  simp only [LocalMetricFrame.correctionCoefficient_full_value]
  change g.tensor q (CovariantSobolev.leviCivitaFormula g (e j) (e i) q) (e l q) =
    -g.tensor q (CovariantSobolev.leviCivitaFormula g (e l) (e i) q) (e j q)
  linarith

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFrameConnection
