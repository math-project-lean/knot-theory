import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4NativeStereographicVectorCoordinates
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import KnotHolonomy.ProofExecution20261113.S4ChartCompactlySupportedDivergence
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open Manifold Module MeasureTheory Set Function Filter Bundle
open KnotHolonomy.ProofExecution20261113
open scoped Manifold ENNReal ContDiff BigOperators InnerProductSpace Topology Bundle
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B216:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8914bedfc1c0_B216_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B216" then
    IO.FS.withFile "B216_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

namespace KnotHolonomy.ProofExecution20261113.S4ClosedRoundDivergenceIntegral

open S4StereographicMetric

private abbrev Field := (p : S4) → TangentSpace (𝓡 4) p
private abbrev SmoothField (V : Field) : Prop :=
  ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p))

private abbrev divRound := S4RoundWeightedDivergence.roundDivergence
private abbrev roundMeasure := S4RoundVolume.roundVolume

run_cmd recordBoundary "BEGIN"

private def stereoChart : Bool → OpenPartialHomeomorph S4 E4
  | false => RoundS4CyclicGeometry.chartZeroOPH
  | true => RoundS4CyclicGeometry.chartInfinityOPH

private theorem sphereMap_eq_inverse (c : Bool) :
    sphereMap c = (stereoChart c).symm := by
  cases c
  · funext x
    calc
      sphereMap false x = RoundS4CyclicGeometry.chartZero x :=
        congrFun S4StereographicTransitionPositive.actual_chart_transition.1.symm x
      _ = (stereoChart false).symm x :=
        (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).symm
  · funext x
    calc
      sphereMap true x = RoundS4CyclicGeometry.chartInfinity x :=
        congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1.symm x
      _ = (stereoChart true).symm x :=
        (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).symm

private theorem stereo_target (c : Bool) : (stereoChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem stereo_covers (p : S4) : ∃ c, p ∈ (stereoChart c).source := by
  have h : p ∈ RoundS4CyclicGeometry.chartZeroOPH.source ∨
      p ∈ RoundS4CyclicGeometry.chartInfinityOPH.source := by
    rw [RoundS4CyclicGeometry.chartZero_source, RoundS4CyclicGeometry.chartInfinity_source]
    by_contra h
    push_neg at h
    have hn : RoundS4CyclicGeometry.north ≠ -RoundS4CyclicGeometry.north := by
      intro heq
      have h0 := congrArg (fun z : E5 => z 0) heq
      norm_num [RoundS4CyclicGeometry.north] at h0
    exact hn (h.2.symm.trans h.1)
  exact h.elim (fun h0 => ⟨false, h0⟩) (fun h1 => ⟨true, h1⟩)

run_cmd recordBoundary "ACTUAL_CHARTS_DONE"

private def roundDensity (x : E4) : ℝ := conformalFactor x ^ 4

private theorem roundDensity_smooth : ContDiff ℝ ∞ roundDensity := by
  have hd : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hf : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hd (fun x => ne_of_gt (denominator_positive x))
  exact hf.pow 4

private theorem roundDensity_positive (x : E4) : 0 < roundDensity x :=
  pow_pos (conformalFactor_positive x) 4

private def weightedChart (c : Bool) (V : Field) (x : E4) : E4 :=
  roundDensity x • S4NativeStereographicVectorCoordinates.roundChartVector c V x

private theorem weightedChart_smooth (c : Bool) (V : Field) (hV : SmoothField V) :
    ContDiff ℝ ∞ (weightedChart c V) :=
  roundDensity_smooth.smul ((S4NativeStereographicVectorCoordinates.roundChartVector_exact c V).2.2 hV)

private def chartTrace (W : E4 → E4) (x : E4) : ℝ :=
  ∑ i : Fin 4, inner ℝ (fderiv ℝ W x (basis i)) (basis i)

private theorem chartTrace_smooth (W : E4 → E4) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (chartTrace W) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ W) := hW.fderiv_right (m := ∞) (by simp)
  unfold chartTrace
  apply ContDiff.sum
  intro i _
  exact (hD.clm_apply (contDiff_const (c := basis i))).inner ℝ
    (contDiff_const (c := basis i))

private theorem weighted_trace (c : Bool) (V : Field) (hV : SmoothField V) (x : E4) :
    roundDensity x * divRound V (sphereMap c x) = chartTrace (weightedChart c V) x :=
  (S4RoundWeightedDivergence.roundDivergence_exact V).2 hV c x

private theorem divergence_continuous_in_chart (c : Bool) (V : Field) (hV : SmoothField V) :
    Continuous (fun x : E4 => divRound V (sphereMap c x)) := by
  have hEq : (fun x : E4 => divRound V (sphereMap c x)) =
      fun x => chartTrace (weightedChart c V) x / roundDensity x := by
    funext x
    apply (eq_div_iff (ne_of_gt (roundDensity_positive x))).2
    rw [mul_comm]
    exact weighted_trace c V hV x
  rw [hEq]
  exact (chartTrace_smooth _ (weightedChart_smooth c V hV)).continuous.div
    roundDensity_smooth.continuous (fun x => ne_of_gt (roundDensity_positive x))

private theorem divergence_continuous (V : Field) (hV : SmoothField V) :
    Continuous (divRound V) := by
  have hOn (c : Bool) : ContinuousOn (divRound V) (stereoChart c).source := by
    apply ((divergence_continuous_in_chart c V hV).comp_continuousOn
      (stereoChart c).continuousOn).congr
    intro p hp
    change divRound V p = divRound V (sphereMap c (stereoChart c p))
    rw [sphereMap_eq_inverse c, (stereoChart c).left_inv hp]
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨c, hp⟩ := stereo_covers p
  exact (hOn c p hp).continuousAt ((stereoChart c).open_source.mem_nhds hp)

private theorem divergence_integrable (V : Field) (hV : SmoothField V) :
    Integrable (divRound V) roundMeasure := by
  letI : IsFiniteMeasure roundMeasure :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  exact (divergence_continuous V hV).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

run_cmd recordBoundary "DIVERGENCE_REGULARITY_DONE"

-- The chart image of a subordinate support is compact and contains the weighted section's support.
private theorem localized_weighted_compact (c : Bool) (V : Field) (ψ : S4 → ℝ)
    (hψ : tsupport ψ ⊆ (stereoChart c).source) :
    HasCompactSupport (weightedChart c (ψ • V)) := by
  have hK : IsCompact (stereoChart c '' tsupport ψ) :=
    (isClosed_tsupport ψ).isCompact.image_of_continuousOn ((stereoChart c).continuousOn.mono hψ)
  have hSupport : support (weightedChart c (ψ • V)) ⊆ stereoChart c '' tsupport ψ := by
    intro x hx
    by_contra hout
    have hs : sphereMap c x ∉ tsupport ψ := by
      intro hin
      apply hout
      refine ⟨sphereMap c x, hin, ?_⟩
      rw [sphereMap_eq_inverse c]
      exact (stereoChart c).right_inv (by rw [stereo_target c]; exact Set.mem_univ x)
    have h0 : ψ (sphereMap c x) = 0 := image_eq_zero_of_notMem_tsupport hs
    have hm : S4NativeProjectedConnection.ambientField (ψ • V) (sphereMap c x) = 0 := by
      change S4OutwardNativeOrientation.ambientColumn (sphereMap c x)
        (ψ (sphereMap c x) • V (sphereMap c x)) = 0
      rw [h0, zero_smul]
      simp [S4OutwardNativeOrientation.ambientColumn]
    have hw : S4NativeStereographicVectorCoordinates.roundChartVector c (ψ • V) x = 0 := by
      rw [(S4NativeStereographicVectorCoordinates.roundChartVector_exact c (ψ • V)).1 x, hm]
      simp
    exact hx (by simp [weightedChart, hw])
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hSupport hK.isClosed)

run_cmd recordBoundary "LOCAL_COMPACT_SUPPORT_DONE"

private theorem localized_integral_zero (c : Bool) (V : Field) (ψ : S4 → ℝ)
    (hψ : tsupport ψ ⊆ (stereoChart c).source) (hW : SmoothField (ψ • V)) :
    (∫ p, divRound (ψ • V) p ∂roundMeasure) = 0 := by
  let W := ψ • V
  calc
    (∫ p, divRound W p ∂roundMeasure) =
        ∫ x, roundDensity x * divRound W (sphereMap c x) ∂(volume : Measure E4) :=
      (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).2 (divRound W)
        (divergence_continuous W hW).measurable
    _ = ∫ x, chartTrace (weightedChart c W) x ∂(volume : Measure E4) :=
      integral_congr_ae (Filter.Eventually.of_forall (weighted_trace c W hW))
    _ = 0 :=
      S4ChartCompactlySupportedDivergence.chart_integral_divergence_eq_zero_of_compactSupport
        (weightedChart c W) ((weightedChart_smooth c W hW).of_le (by simp))
        (localized_weighted_compact c V ψ hψ)

run_cmd recordBoundary "LOCAL_INTEGRALS_DONE"

private theorem roundInner_add_left (p : S4) (u v w : TangentSpace (𝓡 4) p) :
    roundInner p (u + v) w = roundInner p u w + roundInner p v w := by
  unfold roundInner
  simp only [map_add, inner_add_left]

private theorem divergence_add (U V : Field) (hU : SmoothField U) (hV : SmoothField V) :
    divRound (U + V) = divRound U + divRound V := by
  funext p
  have hAdd :
      S4NativeProjectedConnection.projectedConnection (U + V) p =
        S4NativeProjectedConnection.projectedConnection U p +
          S4NativeProjectedConnection.projectedConnection V p :=
    (S4NativeProjectedConnection.projectedConnection.isCovariantDerivativeOnUniv.add
      (hU.contMDiffAt.mdifferentiableAt (by simp))
      (hV.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ p))
  simp only [Pi.add_apply, (S4RoundWeightedDivergence.roundDivergence_exact (U + V)).1 p,
    (S4RoundWeightedDivergence.roundDivergence_exact U).1 p,
    (S4RoundWeightedDivergence.roundDivergence_exact V).1 p]
  rw [hAdd]
  simp only [add_apply, roundInner_add_left, Finset.sum_add_distrib]

run_cmd recordBoundary "DIVERGENCE_ADDITIVITY_DONE"

theorem round_integral_divergence_eq_zero :
∀ (V : (p : S4StereographicMetric.S4) → TangentSpace (𝓡 4) p),
  ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' S4StereographicMetric.E4 p (V p)) →
  Continuous (S4RoundWeightedDivergence.roundDivergence V) ∧
  Integrable (S4RoundWeightedDivergence.roundDivergence V) S4RoundVolume.roundVolume ∧
  (∫ p, S4RoundWeightedDivergence.roundDivergence V p ∂S4RoundVolume.roundVolume) = 0 := by
  intro V hV
  refine ⟨divergence_continuous V hV, divergence_integrable V hV, ?_⟩
  let U (c : Bool) : Set S4 := (stereoChart c).source
  have hcover : (Set.univ : Set S4) ⊆ ⋃ c, U c := by
    intro p _
    exact Set.mem_iUnion.mpr (stereo_covers p)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : SmoothPartitionOfUnity Bool (𝓡 4) S4 Set.univ, ψ.IsSubordinate U :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ U
      (fun c => (stereoChart c).open_source) hcover
  let W (c : Bool) : Field := (ψ c : S4 → ℝ) • V
  have hW (c : Bool) : SmoothField (W c) := (ψ c).contMDiff.smul_section hV
  have hSplit : V = W true + W false := by
    funext p
    have hOne : ψ true p + ψ false p = 1 := by
      simpa only [finsum_eq_sum_of_fintype, Fintype.sum_bool] using ψ.sum_eq_one (Set.mem_univ p)
    change V p = ψ true p • V p + ψ false p • V p
    rw [← add_smul, hOne, one_smul]
  have hDiv : divRound V = divRound (W true) + divRound (W false) :=
    (congrArg divRound hSplit).trans (divergence_add _ _ (hW true) (hW false))
  have hZero (c : Bool) : (∫ p, divRound (W c) p ∂roundMeasure) = 0 :=
    localized_integral_zero c V (ψ c) (hψ c) (hW c)
  change (∫ p, divRound V p ∂roundMeasure) = 0
  rw [hDiv]
  change (∫ p, divRound (W true) p + divRound (W false) p ∂roundMeasure) = 0
  rw [integral_add (divergence_integrable _ (hW true)) (divergence_integrable _ (hW false)),
    hZero true, hZero false, add_zero]

run_cmd recordBoundary "GLOBAL_INTEGRAL_DONE"

end KnotHolonomy.ProofExecution20261113.S4ClosedRoundDivergenceIntegral

run_cmd recordBoundary "SOURCE_EOF"
