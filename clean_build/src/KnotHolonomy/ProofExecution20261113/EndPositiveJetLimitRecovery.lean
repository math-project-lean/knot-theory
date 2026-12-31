import KnotHolonomy.ProofExecution20261113.EndTensorBorelInverse
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:BEGIN:NOT_PASS"; e.flush

/-- A point-dependent continuous change of coordinates need not be measurable:
    two Lp convergent sequences with the pointwise relation still have related
    limits almost everywhere. The same measure and the same indices are used. -/
theorem ae_limit_through_pointwise_continuous
    {X A B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    (μ : Measure X) (f : ℕ → Lp A 2 μ) (g : ℕ → Lp B 2 μ)
    (F : Lp A 2 μ) (G : Lp B 2 μ)
    (L : X → A → B) (hL : ∀ x, Continuous (L x))
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (hfg : ∀ n, ∀ᵐ x ∂μ, L x (f n x) = g n x) :
    ∀ᵐ x ∂μ, L x (F x) = G x := by
  obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hgs : Tendsto (fun n => g (s n)) atTop (𝓝 G) := hg.comp hs.tendsto_atTop
  obtain ⟨t, ht, htae⟩ := (tendstoInMeasure_of_tendsto_Lp hgs).exists_seq_tendsto_ae
  filter_upwards [hsae, htae, ae_all_iff.mpr hfg] with x hfx hgx hrel
  have h₁ : Tendsto (fun n => L x (f (s (t n)) x)) atTop (𝓝 (L x (F x))) :=
    (hL x).continuousAt.tendsto.comp (hfx.comp ht.tendsto_atTop)
  have h₂ : Tendsto (fun n => L x (f (s (t n)) x)) atTop (𝓝 (G x)) := by
    simpa only [hrel] using hgx
  exact tendsto_nhds_unique h₁ h₂

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:AE_TRANSPORT:NOT_PASS"; e.flush
/-- Equal pointwise difference norms imply equality of actual Lp distances,
    even when the two readouts have different finite array types. -/
theorem lp_distance_of_point_norm
    {X A B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    {μ : Measure X} {f g : X → A} {F G : X → B}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (h : ∀ x, ‖f x - g x‖ = ‖F x - G x‖) :
    dist (hf.toLp f) (hg.toLp g) = dist (hF.toLp F) (hG.toLp G) := by
  rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub hf hg, ← MemLp.toLp_sub hF hG,
    Lp.norm_toLp, Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (hf.sub hg).aestronglyMeasurable
    (hF.sub hG).aestronglyMeasurable (Filter.Eventually.of_forall h)

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:LP_DISTANCE:NOT_PASS"; e.flush

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
universe u

/-- The actual old coordinate map after the actual B101 inverse is continuous
    at each point; no measurable field of old frames is asserted. -/
theorem actual_old_after_inverse_continuous
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (q : ASDGeometry.Complement G),
      Continuous (fun z : EuclideanSpace ℝ (Index 4 r p) =>
        CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E)
          ASDWeightedGauge.EndModel g q ASDWeightedGauge.endCoefficientBasis
          (EndTensorBorelInverse.pointInverse E H g bF q z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF q
  exact ((CFCMetricReadout.originalTensorReadout
    (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q
    ASDWeightedGauge.endCoefficientBasis).comp
      (EndTensorBorelInverse.pointInverse E H g bF q)).continuous_of_finiteDimensional

/-- The literal original weighted tensor of the B101 inverse is the old
    readout of that same inverse, with the original unit weight. -/
theorem weighted_inverse_full_value
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (f : ASDGeometry.Complement G → EuclideanSpace ℝ (Index 4 r p)),
      CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
        (fun q => EndTensorBorelInverse.pointInverse E H g bF q (f q)) =
      fun q => CFCMetricReadout.originalTensorReadout
        (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q
        ASDWeightedGauge.endCoefficientBasis
        (EndTensorBorelInverse.pointInverse E H g bF q (f q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro r p g bF f
  funext q
  ext i
  simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout]

/-- Actual End inverse recovery once the two original core coordinate
    sequences and their literal per-index relation have been supplied. -/
theorem actual_inverse_recovers_stored_ae
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r p : ℕ} (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (f : ℕ → Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ)
      (h : ℕ → Lp (EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDWeightedGauge.endCoefficientDimension)) 2 μ)
      (F : Lp (EuclideanSpace ℝ (Index 4 r p)) 2 μ)
      (J : Lp (EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDWeightedGauge.endCoefficientDimension)) 2 μ),
      Tendsto f atTop (𝓝 F) → Tendsto h atTop (𝓝 J) →
      (∀ n, ∀ᵐ q ∂μ,
        CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E)
          ASDWeightedGauge.EndModel g q ASDWeightedGauge.endCoefficientBasis
          (EndTensorBorelInverse.pointInverse E H g bF q (f n q)) = h n q) →
      CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
        (fun q => EndTensorBorelInverse.pointInverse E H g bF q (F q)) =ᵐ[μ] J := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r p g μ bF f h F J hf hh hrel
  rw [weighted_inverse_full_value E H g bF F]
  exact ae_limit_through_pointwise_continuous μ f h F J
    (fun q z => CFCMetricReadout.originalTensorReadout
      (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q
      ASDWeightedGauge.endCoefficientBasis
      (EndTensorBorelInverse.pointInverse E H g bF q z))
    (actual_old_after_inverse_continuous E H g bF) hf hh hrel

/-- B93/B96 smooth jet and B101 inverse give the original weighted jet
    pointwise, without changing either frame or measure. -/
theorem smooth_core_old_after_inverse
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDWeightedGauge.NativeEndConnection E H A) {r p : ℕ}
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (hT : CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T)
      (k : ℕ) (q : ASDGeometry.Complement G),
      CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E)
        ASDWeightedGauge.EndModel g q ASDWeightedGauge.endCoefficientBasis
        (EndTensorBorelInverse.pointInverse E H g bF q
          (EndHigherJetReadout.jetReadout E H g A D bF T hT k q)) =
      CovariantSobolev.weightedJet ASDWeightedGauge.EndModel g D.val
        ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro g A D r p bF T hT k q
  rw [EndHigherJetReadout.jetReadout_full_value,
    EndTensorBorelInverse.global_pointReadout,
    EndTensorBorelInverse.pointInverse_readout]
  have h := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDWeightedGauge.EndModel g D.val ASDWeightedGauge.endCoefficientBasis (fun _ => 1) T k q
    (EndHigherCovariantJets.smoothEndJetTensor E H g A D T hT k q)
    (EndHigherCovariantJets.smoothEndJetTensor_full_value E H g A D T hT k q).symm
  simpa only [one_smul] using h.symm

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:ACTUAL_POINT_CONTINUITY:NOT_PASS"; e.flush


/-- The actual finite orthonormal basis of the fixed original End model. -/
def standardEndBasis : OrthonormalBasis (Fin ASDWeightedGauge.endCoefficientDimension) ℝ
    ASDWeightedGauge.EndModel :=
  stdOrthonormalBasis ℝ ASDWeightedGauge.EndModel

theorem standardEndBasis_full_value :
    standardEndBasis = stdOrthonormalBasis ℝ ASDWeightedGauge.EndModel := rfl

/-- The literal B96 readout of one original positive smooth-core jet as L². -/
def coreNativeLp
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (v : ASDWeightedGauge.SmoothCore E H atlas g μ A D m) (j : Fin m),
      Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 (j.val + 1)) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m r bF v j
  exact (EndHigherJetReadout.smoothCore_jetReadout_memLp E H atlas g μ A D m r bF v j).toLp
    (EndHigherJetReadout.jetReadout E H g A D bF
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
      v.property.2.1 (j.val + 1))

/-- Whole function value of the native readout Data on the original core. -/
theorem coreNativeLp_full_value
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel),
      coreNativeLp E H atlas g μ A D m r bF = fun v j =>
        (EndHigherJetReadout.smoothCore_jetReadout_memLp E H atlas g μ A D m r bF v j).toLp
          (EndHigherJetReadout.jetReadout E H g A D bF
            (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
            v.property.2.1 (j.val + 1)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m r bF
  rfl

/-- The actual original smooth-core distance is preserved by native readout. -/
theorem coreNativeLp_dist
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (v w : ASDWeightedGauge.SmoothCore E H atlas g μ A D m) (j : Fin m),
      dist (coreNativeLp E H atlas g μ A D m r bF v j)
        (coreNativeLp E H atlas g μ A D m r bF w j) =
      dist (ASDWeightedGauge.positiveJetMap E H atlas g μ A D m v j)
        (ASDWeightedGauge.positiveJetMap E H atlas g μ A D m w j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m r bF v w j
  apply lp_distance_of_point_norm
    (EndHigherJetReadout.smoothCore_jetReadout_memLp E H atlas g μ A D m r bF v j)
    (EndHigherJetReadout.smoothCore_jetReadout_memLp E H atlas g μ A D m r bF w j)
    (v.property.2.2 j) (w.property.2.2 j)
  intro q
  simpa only [dist_eq_norm] using
    (EndHigherJetReadout.jetReadout_dist_oldWeightedJet E H g A D bF
      ASDWeightedGauge.endCoefficientBasis
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
      v.property.2.1
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E w.val))
      w.property.2.1 (j.val + 1) q)

/-- Actual representatives from the two literal smooth-core coordinates agree
    under the fixed-point old-after-inverse map. -/
theorem coreNativeLp_relation
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (v : ASDWeightedGauge.SmoothCore E H atlas g μ A D m) (j : Fin m),
      ∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout
        (V := ASDWeightedGauge.EndFiber E) ASDWeightedGauge.EndModel g q
        ASDWeightedGauge.endCoefficientBasis
        (EndTensorBorelInverse.pointInverse E H g bF q
          (coreNativeLp E H atlas g μ A D m r bF v j q)) =
      ASDWeightedGauge.positiveJetMap E H atlas g μ A D m v j q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m r bF v j
  filter_upwards [
    (EndHigherJetReadout.smoothCore_jetReadout_memLp E H atlas g μ A D m r bF v j).coeFn_toLp,
    (v.property.2.2 j).coeFn_toLp] with q hn ho
  change CFCMetricReadout.originalTensorReadout (V := ASDWeightedGauge.EndFiber E)
    ASDWeightedGauge.EndModel g q ASDWeightedGauge.endCoefficientBasis
    (EndTensorBorelInverse.pointInverse E H g bF q
      ((EndHigherJetReadout.smoothCore_jetReadout_memLp E H atlas g μ A D m r bF v j).toLp _ q)) =
    (v.property.2.2 j).toLp _ q
  rw [hn, ho]
  exact smooth_core_old_after_inverse E H g A D bF
    (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E v.val))
    v.property.2.1 (j.val + 1) q

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:CORE_SUPPLY:NOT_PASS"; e.flush

/-- Every actual original gauge-closure point supplies one core sequence and
    all positive native L² limits. Their B101 inverse recovers precisely the
    original stored weighted tensor coordinates, with their MemLp property. -/
theorem gauge_positive_limit_recovery
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (x : ASDWeightedGauge.Gauge E H atlas g μ A D m),
      ∃ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
        (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := r)
          0 (j.val + 1)) 2 μ),
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n))
          atTop (𝓝 x.val) ∧
        ∀ j : Fin m,
          Tendsto (fun n => coreNativeLp E H atlas g μ A D m r bF (v n) j)
            atTop (𝓝 (F j)) ∧
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g bF q (F j q))
            =ᵐ[μ] x.val.2 j ∧
          MemLp (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g bF q (F j q))) 2 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A D m r bF x
  obtain ⟨v, hv⟩ := EndGaugeClosureSequences.gaugeJetSet_sequence E H atlas g μ A D m x
  have hold (j : Fin m) :
      Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m (v n) j)
        atTop (𝓝 (x.val.2 j)) := by
    have hs := (continuous_snd.tendsto x.val).comp hv
    exact ((PiLp.continuous_apply 2 _ j).tendsto x.val.2).comp hs
  have hex (j : Fin m) :
      ∃ z : Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 (j.val + 1)) 2 μ,
        Tendsto (fun n => coreNativeLp E H atlas g μ A D m r bF (v n) j)
          atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hold j).cauchySeq ε hε
    refine ⟨N, ?_⟩
    intro n hn k hk
    rw [coreNativeLp_dist E H atlas g μ A D m r bF (v n) (v k) j]
    exact hN n hn k hk
  choose F hF using hex
  refine ⟨v, F, hv, ?_⟩
  intro j
  have heq := actual_inverse_recovers_stored_ae E H g μ bF
    (fun n => coreNativeLp E H atlas g μ A D m r bF (v n) j)
    (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m (v n) j)
    (F j) (x.val.2 j) (hF j) (hold j)
    (fun n => coreNativeLp_relation E H atlas g μ A D m r bF (v n) j)
  exact ⟨hF j, heq, (memLp_congr_ae heq).mpr (Lp.memLp (x.val.2 j))⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:GAUGE_RECOVERY:NOT_PASS"; e.flush

/-- One common subsequence for a finite dependent family of L² limits.
    No finite-total-measure hypothesis is used. -/
theorem finite_lp_common_ae_subsequence
    {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    ∀ (m : ℕ) (A : Fin m → Type*) [∀ j, NormedAddCommGroup (A j)]
      (f : ∀ j, ℕ → Lp (A j) 2 μ) (F : ∀ j, Lp (A j) 2 μ),
      (∀ j, Tendsto (f j) atTop (𝓝 (F j))) →
      ∃ s : ℕ → ℕ, StrictMono s ∧
        ∀ᵐ q ∂μ, ∀ j, Tendsto (fun n => f j (s n) q) atTop (𝓝 (F j q)) := by
  intro m
  induction m with
  | zero =>
      intro A inst f F hf
      exact ⟨id, strictMono_id, Filter.Eventually.of_forall (fun q j => Fin.elim0 j)⟩
  | succ m ih =>
      intro A inst f F hf
      obtain ⟨s, hs, hsae⟩ :=
        (tendstoInMeasure_of_tendsto_Lp (hf 0)).exists_seq_tendsto_ae
      obtain ⟨t, ht, htae⟩ := ih (fun j : Fin m => A j.succ)
        (fun j n => f j.succ (s n)) (fun j => F j.succ)
        (fun j => (hf j.succ).comp hs.tendsto_atTop)
      refine ⟨s ∘ t, hs.comp ht, ?_⟩
      filter_upwards [hsae, htae] with q hq htail
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact hq.comp ht.tendsto_atTop
      · exact htail k

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:FINITE_AE:NOT_PASS"; e.flush

/-- The actual positive-order tensor field reconstructed from a native L²
    representative. Its value is the literal B101 point inverse at every point. -/
def recoveredPositiveTensor
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) {m r : ℕ}
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := r)
        0 (j.val + 1)) 2 μ) (j : Fin m),
      CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E)
        (CovariantSobolev.tensorRank 0 (j.val + 1)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ m r bF F j q
  exact EndTensorBorelInverse.pointInverse E H g bF q (F j q)

theorem recoveredPositiveTensor_full_value
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) {m r : ℕ}
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := r)
        0 (j.val + 1)) 2 μ),
      recoveredPositiveTensor E H g μ bF F =
        fun j q => EndTensorBorelInverse.pointInverse E H g bF q (F j q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ m r bF F
  rfl

/-- Candidate full family: the original gauge tensor at zero and the actual
    inverse-constructed tensor in every positive order. No weak derivative is
    asserted here; that is the separate chart-IBP consumer. -/
def recoveredJetFamily
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) {m r : ℕ}
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (u : ASDWeightedGauge.ContinuousGauge E)
      (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := r)
        0 (j.val + 1)) 2 μ), ASDWeightedGauge.WeakJets E m := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ m r bF u F
  exact Fin.cases (ASDWeightedGauge.gaugeTensor E u)
    (fun j => recoveredPositiveTensor E H g μ bF F j)

theorem recoveredJetFamily_full_value
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) {m r : ℕ}
      (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (u : ASDWeightedGauge.ContinuousGauge E)
      (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := r)
        0 (j.val + 1)) 2 μ),
      recoveredJetFamily E H g μ bF u F = Fin.cases
        (ASDWeightedGauge.gaugeTensor E u)
        (fun j => recoveredPositiveTensor E H g μ bF F j) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ m r bF u F
  rfl

/-- A single subsequence works simultaneously for every original and native
    positive coordinate, and the inverse tensor realizes the stored values. -/
theorem gauge_positive_common_ae_recovery
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m r : ℕ) (bF : OrthonormalBasis (Fin r) ℝ ASDWeightedGauge.EndModel)
      (x : ASDWeightedGauge.Gauge E H atlas g μ A D m),
      ∃ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
        (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := r)
          0 (j.val + 1)) 2 μ) (s : ℕ → ℕ),
        StrictMono s ∧
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n))
          atTop (𝓝 x.val) ∧
        (∀ j : Fin m,
          Tendsto (fun n => coreNativeLp E H atlas g μ A D m r bF (v n) j)
            atTop (𝓝 (F j)) ∧
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g bF q (F j q))
            =ᵐ[μ] x.val.2 j ∧
          MemLp (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g bF q (F j q))) 2 μ) ∧
        ∀ᵐ q ∂μ, ∀ j : Fin m,
          Tendsto (fun n => coreNativeLp E H atlas g μ A D m r bF (v (s n)) j q)
            atTop (𝓝 (F j q)) ∧
          Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m
            (v (s n)) j q) atTop (𝓝 (x.val.2 j q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A D m r bF x
  obtain ⟨v, F, hv, hF⟩ := gauge_positive_limit_recovery E H atlas g μ A D m r bF x
  have hold (j : Fin m) :
      Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m (v n) j)
        atTop (𝓝 (x.val.2 j)) := by
    have hs := (continuous_snd.tendsto x.val).comp hv
    exact ((PiLp.continuous_apply 2 _ j).tendsto x.val.2).comp hs
  obtain ⟨s, hs, hsae⟩ := finite_lp_common_ae_subsequence μ m
    (fun j => CovariantSobolev.JetValue (n := 4) (r := r) 0 (j.val + 1))
    (fun j n => coreNativeLp E H atlas g μ A D m r bF (v n) j) F
    (fun j => (hF j).1)
  obtain ⟨t, ht, htae⟩ := finite_lp_common_ae_subsequence μ m
    (fun j => CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension)
      0 (j.val + 1))
    (fun j n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m (v (s n)) j)
    (fun j => x.val.2 j) (fun j => (hold j).comp hs.tendsto_atTop)
  refine ⟨v, F, s ∘ t, hs.comp ht, hv, hF, ?_⟩
  filter_upwards [hsae, htae] with q hq hq'
  intro j
  exact ⟨(hq j).comp ht.tendsto_atTop, hq' j⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:COMMON_AE_RECOVERY:NOT_PASS"; e.flush
theorem gauge_positive_common_ae_recovery_standard
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := H.fiberBundle; letI := H.vectorBundle; letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (m : ℕ)
      (x : ASDWeightedGauge.Gauge E H atlas g μ A D m),
      ∃ (v : ℕ → ASDWeightedGauge.SmoothCore E H atlas g μ A D m)
        (F : ∀ j : Fin m, Lp (CovariantSobolev.JetValue (n := 4) (r := ASDWeightedGauge.endCoefficientDimension)
          0 (j.val + 1)) 2 μ) (s : ℕ → ℕ),
        StrictMono s ∧
        Tendsto (fun n => ASDWeightedGauge.coreGraphMap E H atlas g μ A D m (v n))
          atTop (𝓝 x.val) ∧
        (∀ j : Fin m,
          Tendsto (fun n => coreNativeLp E H atlas g μ A D m ASDWeightedGauge.endCoefficientDimension standardEndBasis (v n) j)
            atTop (𝓝 (F j)) ∧
          CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g standardEndBasis q (F j q))
            =ᵐ[μ] x.val.2 j ∧
          MemLp (CovariantWeakSobolev.weightedTensor ASDWeightedGauge.EndModel g
            ASDWeightedGauge.endCoefficientBasis (fun _ => 1)
            (fun q => EndTensorBorelInverse.pointInverse E H g standardEndBasis q (F j q))) 2 μ) ∧
        ∀ᵐ q ∂μ, ∀ j : Fin m,
          Tendsto (fun n => coreNativeLp E H atlas g μ A D m ASDWeightedGauge.endCoefficientDimension standardEndBasis (v (s n)) j q)
            atTop (𝓝 (F j q)) ∧
          Tendsto (fun n => ASDWeightedGauge.positiveJetMap E H atlas g μ A D m
            (v (s n)) j q) atTop (𝓝 (x.val.2 j q)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D m x
  exact gauge_positive_common_ae_recovery E H atlas g μ A D m
    ASDWeightedGauge.endCoefficientDimension standardEndBasis x

run_cmd do let e ← IO.getStderr; e.putStrLn "END_POSITIVE_LIMIT:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.EndPositiveJetLimitRecovery
