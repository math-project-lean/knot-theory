import KnotHolonomy.ProofExecution20261113.OriginalMetricFrameAndTheChartHaveOneActualSignedDensity

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff BigOperators Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 350000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryRegularScalarProbeHasOnePhysicalOrientationSignLocally

universe u

/- A disconnected target need not carry a single sign.  Intermediate values
   suffice on each preconnected set and require no regularity of the selected
   tangent frames as the base point varies. -/
private theorem one_sign_on_preconnected
    {U : Set (Model 4)} (hne : U.Nonempty) (hc : IsPreconnected U)
    (w : Model 4 → ℝ) (hw : ContinuousOn w U) (hn : ∀ z ∈ U, w z ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ z ∈ U, (if 0 < w z then (1 : ℝ) else -1) = s := by
  have hcross (x y : Model 4) (hx : x ∈ U) (hy : y ∈ U)
      (hl : w x ≤ 0) (hr : 0 ≤ w y) : False := by
    obtain ⟨z, hz, hzero⟩ := hc.intermediate_value hx hy hw
      (show (0 : ℝ) ∈ Icc (w x) (w y) from ⟨hl, hr⟩)
    exact hn z hz hzero
  obtain ⟨x, hx⟩ := hne
  rcases lt_or_gt_of_ne (hn x hx) with h | h
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro z hz
    have hnonpos : ¬ 0 < w z := fun hpos => hcross x z hx hz h.le hpos.le
    exact ite_eq_right hnonpos
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro z hz
    apply ite_eq_left
    exact lt_of_not_ge (fun hle => hcross z x hz hx hle h.le)

theorem every_regular_scalar_probe_has_one_physical_orientation_sign_locally :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict c.target ∧
    (∀ U : Set (Model 4), U.Nonempty → IsPreconnected U → U ⊆ c.target →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ z ∈ U, 0 < ρ z ∧ (ε (c.symm z) * ρ z) * Matrix.det (mat (F z)) = s) ∧
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ z ∈ Metric.closedBall x r,
          0 < ρ z ∧ (ε (c.symm z) * ρ z) * Matrix.det (mat (F z)) = s := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  intro g μ ε e hS hFrames p c j F mat ρ
  let chartOrientation := fun z => ASDGeometry.orientationForm G (c.symm z) (chartFrame p z)
  obtain ⟨hChartOrientation, hpoint⟩ :=
    OriginalMetricFrameAndTheChartHaveOneActualSignedDensity.metric_frame_and_the_chart_have_one_actual_signed_density
      S hFrames p
  have hc : ContinuousOn chartOrientation c.target := hChartOrientation
  have hn (z : Model 4) (hz : z ∈ c.target) : chartOrientation z ≠ 0 := (hpoint z hz).2.2.2
  have hsign (U : Set (Model 4)) (hU : U.Nonempty) (hconn : IsPreconnected U)
      (hsub : U ⊆ c.target) :
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ z ∈ U, 0 < ρ z ∧ (ε (c.symm z) * ρ z) * Matrix.det (mat (F z)) = s := by
    obtain ⟨s, hs, hw⟩ := one_sign_on_preconnected hU hconn chartOrientation (hc.mono hsub)
      (fun z hz => hn z (hsub hz))
    refine ⟨s, hs, ?_⟩
    intro z hz
    obtain ⟨hρ, _, hid, _⟩ := hpoint z (hsub hz)
    refine ⟨hρ, ?_⟩
    rw [mul_assoc]
    exact hid.trans (hw z hz)
  refine ⟨hS.volume p, hsign, ?_⟩
  intro x hx
  have htarget : c.target ∈ 𝓝 x :=
    (isOpen_extChartAt_target (I := 𝓡 4) p).mem_nhds hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp htarget
  have hne : (Metric.closedBall x r).Nonempty :=
    ⟨x, Metric.mem_closedBall_self hr.le⟩
  exact ⟨r, hr, hsub, hsign (Metric.closedBall x r) hne
    (convex_closedBall x r).isPreconnected hsub⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ε := fun q : P => if 0 < ASDGeometry.orientationForm G q
    (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ p : P,
    let c := extChartAt (𝓡 4) p;
    let j : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] Model 4 :=
      fun q => mfderiv (𝓡 4) (𝓡 4) c q;
    let F : Model 4 → Fin 4 → Model 4 := fun z i => j (c.symm z) (e (c.symm z) i);
    let mat : (Fin 4 → Model 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun V i k => (V k).ofLp i;
    let ρ := fun z => Real.sqrt (ASDGeometry.chartMetricGram G g p z).det;
    Measure.map c (μ.restrict c.source) =
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict c.target ∧
    (∀ U : Set (Model 4), U.Nonempty → IsPreconnected U → U ⊆ c.target →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ z ∈ U, 0 < ρ z ∧ (ε (c.symm z) * ρ z) * Matrix.det (mat (F z)) = s) ∧
    ∀ x ∈ c.target, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ c.target ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ z ∈ Metric.closedBall x r,
          0 < ρ z ∧ (ε (c.symm z) * ρ z) * Matrix.det (mat (F z)) = s := every_regular_scalar_probe_has_one_physical_orientation_sign_locally.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryRegularScalarProbeHasOnePhysicalOrientationSignLocally
