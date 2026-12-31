import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalVolumeHasItsExactInverseChartRead

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalVolumeHasItsExactInverseChartRead

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart

universe u

theorem the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    S.GeometryConditions →
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      ∀ K : Set (Model 4), IsCompact K → K ⊆ χ.target →
        let μ₀ := (volume : Measure (Model 4)).restrict K
        (∀ p : ASDGeometry.Complement G → Prop, (∀ᵐ q ∂S.measure, p q) →
          ∀ᵐ z ∂μ₀, p (χ.symm z)) ∧
        ∀ (f : ASDGeometry.Complement G → ℝ) (p : ℝ≥0∞),
          MemLp f p S.measure → MemLp (fun z => f (χ.symm z)) p μ₀ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro hS a χ K hK hsub μ₀
  obtain ⟨g, _, hpos, _, heq, hchart⟩ :=
    the_actual_ordinary_metric_gives_the_whole_positive_gram_and_each_inverse_measure_restriction
      S hS a
  let W := χ.source ∩ χ ⁻¹' K
  let ρ := fun z => Real.sqrt (g z).det
  let w := fun z => ENNReal.ofReal (ρ z)
  let η := μ₀.withDensity w
  obtain ⟨_, q, hq, hqin, hmap⟩ := hchart K hK.measurableSet hsub
  have hpush : Measure.map q η = S.measure.restrict W := hmap
  have hρ : ContinuousOn ρ K := by
    apply ((AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono hsub).congr
    intro z hz
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => Real.sqrt M.det) (heq z (hsub hz))
  have hρpos (z : Model 4) (_ : z ∈ K) : 0 < ρ z :=
    Real.sqrt_pos.mpr (hpos z).det_pos
  obtain ⟨m, hm, hmin⟩ := hK.exists_forall_le' hρ hρpos
  let c := ENNReal.ofReal m⁻¹
  have hc : c ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hdom : μ₀ ≤ c • η := by
    have hweight : (1 : Model 4 → ℝ≥0∞) ≤ᵐ[μ₀] c • w := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      change 1 ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (ρ z)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
      have hle : 1 ≤ m⁻¹ * ρ z :=
        (inv_mul_cancel₀ hm.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (hmin z hz) (inv_nonneg.mpr hm.le))
      exact (ENNReal.ofReal_one.symm.le).trans (ENNReal.ofReal_le_ofReal hle)
    have hle := withDensity_mono hweight
    rw [withDensity_one, withDensity_smul' c w hc] at hle
    exact hle
  have he : q =ᵐ[μ₀] χ.symm := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hqin z hz
  constructor
  · intro p hp
    have hpq : ∀ᵐ x ∂Measure.map q η, p x := by
      rw [hpush]
      exact ae_restrict_of_ae hp
    have hη : ∀ᵐ z ∂η, p (q z) := ae_of_ae_map hq.aemeasurable hpq
    filter_upwards [ae_mono hdom (Measure.ae_smul_measure hη c), he] with z hz hez
    exact hez ▸ hz
  · intro f p hf
    have hfm : MemLp f p (Measure.map q η) := by
      rw [hpush]
      exact hf.mono_measure Measure.restrict_le_self
    have hη : MemLp (f ∘ q) p η := hfm.comp_of_map hq.aemeasurable
    refine MemLp.ae_eq ?_ ((hη.smul_measure hc).mono_measure hdom)
    filter_upwards [he] with z hz
    exact congrArg f hz

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
