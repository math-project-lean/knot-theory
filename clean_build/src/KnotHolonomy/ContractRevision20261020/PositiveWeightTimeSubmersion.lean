import KnotHolonomy.ContractRevision20261020.PositiveWeightActualTime
import KnotHolonomy.ContractRevision20261020.PositiveWeightAxisBumps

/-!
The tangential differential of the SAME actual time is nonzero on the divisor.

The witness is the derivative of the literal original surface-end curve with
time t₀ exp(s).  The adapted chart sends this curve into its actual zero-normal
plane, while reading actualAttachedTime along it gives exactly t₀ exp(s).
Thus this is a deduction from Completion.Geometry, not an added submersion
assumption for the endpoint-extension argument.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

def actualPositiveExponentialTime (t : Completion.PositiveTime) (s : ℝ) :
    Completion.PositiveTime :=
  ⟨t.val * Real.exp s, mul_pos t.property (Real.exp_pos s)⟩

theorem actualPositiveExponentialTime_zero (t : Completion.PositiveTime) :
    actualPositiveExponentialTime t 0 = t := by
  apply Subtype.ext
  simp [actualPositiveExponentialTime]

theorem actualPositiveExponentialTime_contMDiff (t : Completion.PositiveTime) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (actualPositiveExponentialTime t) := by
  apply (ContMDiff.subtypeVal_comp_iff Completion.positiveTimeOpen
    (actualPositiveExponentialTime t)).mp
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => t.val * Real.exp s)
  exact (contDiff_const.mul Real.contDiff_exp).contMDiff

variable {K : Representative} (d : ImmersedDisk K)

def actualSurfaceTimeCurve (side : Bool) (p : Circle × Completion.PositiveTime)
    (s : ℝ) : Completion.Ambient d :=
  Completion.surfaceMap d
    (actualOpenSurfaceEnd d side (p.1, actualPositiveExponentialTime p.2 s))

theorem actualSurfaceTimeCurve_zero (side : Bool)
    (p : Circle × Completion.PositiveTime) :
    actualSurfaceTimeCurve d side p 0 =
      Completion.surfaceMap d (actualOpenSurfaceEnd d side p) := by
  simp only [actualSurfaceTimeCurve, actualPositiveExponentialTime_zero]

theorem actualSurfaceTimeCurve_time (side : Bool)
    (p : Circle × Completion.PositiveTime) (s : ℝ) :
    actualAttachedTime d (actualSurfaceTimeCurve d side p s) =
      p.2.val * Real.exp s :=
  actualAttachedTime_openSurfaceEnd d side _

theorem actualSurfaceTimeCurve_mem_surface (side : Bool)
    (p : Circle × Completion.PositiveTime) (s : ℝ) :
    actualSurfaceTimeCurve d side p s ∈ range (Completion.surfaceMap d) :=
  ⟨_, rfl⟩

variable {d} (G : Completion.Geometry d)

theorem actualSurfaceTimeCurve_contMDiff (side : Bool)
    (p : Circle × Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.surfaceCharts
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ (actualSurfaceTimeCurve d side p) := by
  letI := G.ambientCharts
  letI := G.surfaceCharts
  exact G.surfaceEmbedding.contMDiff.comp
    ((actualOpenSurfaceEnd_contMDiff G side).comp
      (contMDiff_const.prodMk (actualPositiveExponentialTime_contMDiff p.2)))

theorem actualNormalProjection_eq_zero_of_coords {z : Model 4}
    (hz : z 2 = 0 ∧ z 3 = 0) : ASDGeometry.normalProjection z = 0 := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalProjection, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ, hz.1, hz.2]

include G in
theorem exists_actualOpenSurfaceEnd_of_attachedTime_pos
    {q : Completion.Ambient d} (hq : q ∈ range (Completion.surfaceMap d))
    (ht : 0 < actualAttachedTime d q) :
    ∃ (side : Bool) (p : Circle × Completion.PositiveTime),
      Completion.surfaceMap d (actualOpenSurfaceEnd d side p) = q := by
  obtain ⟨side, ⟨x, t⟩, hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d q ht
  rw [← hp] at hq
  cases side with
  | false =>
      have hx : x ∈ range unknotRepresentative := by
        have hpre : (x, t) ∈ Completion.innerOpenEnd d ⁻¹'
            range (Completion.surfaceMap d) := hq
        rw [G.innerOpenEnd_surface_preimage] at hpre
        exact hpre
      obtain ⟨c, hc⟩ := hx
      refine ⟨false, (c, t), ?_⟩
      rw [actualOpenSurfaceEnd_ambient]
      change ASDGeometry.openEndMap (d := d) false (unknotRepresentative c, t) = q
      rw [hc]
      exact hp
  | true =>
      have hx : x ∈ range K := by
        have hpre : (x, t) ∈ Completion.outerOpenEnd d ⁻¹'
            range (Completion.surfaceMap d) := hq
        rw [G.outerOpenEnd_surface_preimage] at hpre
        exact hpre
      obtain ⟨c, hc⟩ := hx
      refine ⟨true, (c, t), ?_⟩
      rw [actualOpenSurfaceEnd_ambient]
      change ASDGeometry.openEndMap (d := d) true (K c, t) = q
      rw [hc]
      exact hp

/-- Exact differential identity at any original surface-end point in this
actual adapted normal chart.  The witness lies in its zero-normal plane. -/
theorem actualNormalChartTime_tangential_derivative
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool)
    (p : Circle × Completion.PositiveTime)
    (hq : actualSurfaceTimeCurve d side p 0 ∈ C.chart.target) :
    ∃ v : Model 4, ASDGeometry.normalProjection v = 0 ∧
      fderiv ℝ (actualNormalChartTime G C)
        (C.chart.symm (actualSurfaceTimeCurve d side p 0)) v = p.2.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  let γ := actualSurfaceTimeCurve d side p
  let f : ℝ → Model 4 := C.chart.symm ∘ γ
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ γ :=
    actualSurfaceTimeCurve_contMDiff G side p
  have hf : ContDiffAt ℝ ∞ f 0 :=
    ((C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hq)).comp 0
      hγ.contMDiffAt).contDiffAt
  have hfd := hf.differentiableAt (by simp)
  have hn : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ C.chart.target :=
    hγ.continuous.continuousAt.eventually (C.chart.open_target.mem_nhds hq)
  have hnormal : (fun s => ASDGeometry.normalProjection (f s)) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ => 0) := by
    filter_upwards [hn] with s hs
    apply actualNormalProjection_eq_zero_of_coords
    apply (C.surface_iff (f s) (C.chart.map_target hs)).mp
    change C.chart (C.chart.symm (γ s)) ∈ range (Completion.surfaceMap d)
    rw [C.chart.right_inv hs]
    exact actualSurfaceTimeCurve_mem_surface d side p s
  have hvnormal : ASDGeometry.normalProjection (deriv f 0) = 0 :=
    (ASDGeometry.normalProjection.hasFDerivAt.comp_hasDerivAt 0 hfd.hasDerivAt).unique
      ((hasDerivAt_const (0 : ℝ) (0 : Model 2)).congr_of_eventuallyEq hnormal)
  have hf0 : f 0 ∈ C.chart.source := C.chart.map_target hq
  have htime0 : actualNormalChartTime G C (f 0) = p.2.val := by
    change actualAttachedTime d (C.chart (C.chart.symm (γ 0))) = p.2.val
    rw [C.chart.right_inv hq]
    simpa only [Real.exp_zero, mul_one] using actualSurfaceTimeCurve_time d side p 0
  have htime : ContDiffAt ℝ ∞ (actualNormalChartTime G C) (f 0) :=
    actualNormalChartTime_contDiffAt G C hf0 (by rw [htime0]; exact p.2.property)
  have hread : (fun s => actualNormalChartTime G C (f s)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => p.2.val * Real.exp s) := by
    filter_upwards [hn] with s hs
    change actualAttachedTime d (C.chart (C.chart.symm (γ s))) = _
    rw [C.chart.right_inv hs]
    exact actualSurfaceTimeCurve_time d side p s
  have hexp : HasDerivAt (fun s => p.2.val * Real.exp s) p.2.val 0 := by
    simpa only [Real.exp_zero, mul_one] using (Real.hasDerivAt_exp 0).const_mul p.2.val
  have hderiv := ((htime.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 hfd.hasDerivAt).unique (hexp.congr_of_eventuallyEq hread)
  exact ⟨deriv f 0, hvnormal, hderiv⟩

/-- Every axis point of the original chart at positive literal time has an
actual tangential vector on which the derivative of that same time is 1.
No coordinate submersion is supplied as an extra input. -/
theorem actualNormalChartTime_tangential_submersion
    (C : ASDGeometry.AdaptedNormalChart G) {z : Model 4}
    (hz : z ∈ C.chart.source) (haxis : z 2 = 0 ∧ z 3 = 0)
    (ht : 0 < actualNormalChartTime G C z) :
    ∃ v : Model 4, ASDGeometry.normalProjection v = 0 ∧
      fderiv ℝ (actualNormalChartTime G C) z v = 1 := by
  have hsurf : C.chart z ∈ range (Completion.surfaceMap d) :=
    (C.surface_iff z hz).mpr haxis
  obtain ⟨side, p, hp⟩ := exists_actualOpenSurfaceEnd_of_attachedTime_pos G hsurf ht
  have hcurve : actualSurfaceTimeCurve d side p 0 = C.chart z :=
    (actualSurfaceTimeCurve_zero d side p).trans hp
  have hq : actualSurfaceTimeCurve d side p 0 ∈ C.chart.target := by
    rw [hcurve]
    exact C.chart.map_source hz
  obtain ⟨v, hv, hd⟩ := actualNormalChartTime_tangential_derivative G C side p hq
  have hz0 : C.chart.symm (actualSurfaceTimeCurve d side p 0) = z := by
    rw [hcurve]
    exact C.chart.left_inv hz
  rw [hz0] at hd
  have hp0 : p.2.val ≠ 0 := (show 0 < p.2.val from p.2.property).ne'
  refine ⟨p.2.val⁻¹ • v, ?_, ?_⟩
  · simp only [map_smul, hv, smul_zero]
  · simp only [map_smul, hd, smul_eq_mul, inv_mul_cancel₀ hp0]

end KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
