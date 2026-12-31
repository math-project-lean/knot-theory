import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002HigherSigmaFinite
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

noncomputable section
open Set Function MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher

/-- The original pointwise field is measurable on every fixed vector if its
values on every original L2 input are measurable. The field is unchanged:
finite-measure constant test inputs recover its actual columns almost everywhere. -/
theorem same_field_columns_aestronglyMeasurable_of_all_L2_reads
    {P F G : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (μ : Measure P) [SigmaFinite μ] (T : P → F → G)
    (hRead : ∀ f : Lp F 2 μ,
      AEStronglyMeasurable (fun q => T q (f q)) μ) (v : F) :
    AEStronglyMeasurable (fun q => T q v) μ := by
  classical
  have hlocal (n : ℕ) :
      AEStronglyMeasurable (fun q => T q v) (μ.restrict (spanningSets μ n)) := by
    let s := spanningSets μ n
    have hs : MeasurableSet s := measurableSet_spanningSets μ n
    have hi : MemLp (s.indicator (fun _ : P => v)) 2 μ :=
      memLp_indicator_const 2 hs v (Or.inr (measure_spanningSets_lt_top μ n).ne)
    let f : Lp F 2 μ := hi.toLp (s.indicator (fun _ : P => v))
    have hf : (fun q => f q) =ᵐ[μ] s.indicator (fun _ : P => v) := hi.coeFn_toLp
    apply (hRead f).restrict.congr
    filter_upwards [ae_restrict_of_ae hf, ae_restrict_mem hs] with q hq hqs
    rw [hq, indicator_of_mem hqs]
  have hu := AEStronglyMeasurable.iUnion hlocal
  simpa only [iUnion_spanningSets, Measure.restrict_univ] using hu

/-- A literal L2 representative equality supplies the read premise above.
There is no new measurable-frame hypothesis and no replacement field. -/
theorem same_field_columns_aestronglyMeasurable_of_L2_readout
    {P F G : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    (μ : Measure P) [SigmaFinite μ] (T : P → F → G)
    (read : Lp F 2 μ → Lp G 2 μ)
    (hRead : ∀ f : Lp F 2 μ,
      (fun q => read f q) =ᵐ[μ] fun q => T q (f q)) (v : F) :
    AEStronglyMeasurable (fun q => T q v) μ := by
  exact same_field_columns_aestronglyMeasurable_of_all_L2_reads μ T
    (fun f => (Lp.aestronglyMeasurable (read f)).congr (hRead f)) v

/-- Recover the columns of the exact target frame occurring in V003 from its
prescribed `IY` equality. Sigma-finiteness is supplied by the original geometry. -/
theorem original_target_frame_columns_are_aestronglyMeasurable
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw disk ν omega) (hGeom : S.GeometryConditions) :
    let P := ASDGeometry.Complement S.completion
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let N := EuclideanSpace ℝ (Fin 12)
    let Y := Lp N 2 μ
    let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    ∀ (TY₁ : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
      (IY : Y ≃L[ℝ] TY₁) (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
      (∀ f : Y, (fun p : P =>
        (WithLp.toLp 2 ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).1 0 p,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).2 0 p) : WithLp 2 (J0 × J2)))
          =ᵐ[μ] fun p => targetFrame p (f p)) →
      ∀ v : N, AEStronglyMeasurable (fun p => targetFrame p v) μ := by
  intro P
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace P := borel P
  intro μ N Y J0 J2 TY₁ IY targetFrame hRead v
  letI : SigmaFinite μ := pro002_same_original_measure_is_sigmaFinite S hGeom
  apply same_field_columns_aestronglyMeasurable_of_all_L2_reads μ
    (fun p w => targetFrame p w) ?_ v
  intro f
  have h0 := Lp.aestronglyMeasurable
    ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).1 0)
  have h2 := Lp.aestronglyMeasurable
    ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).2 0)
  have hp := h0.prodMk h2
  have hr : AEStronglyMeasurable (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).1 0 p,
        (WithLp.ofLp (IY f : ASDLinearization.TargetSpace μ 1)).2 0 p) : WithLp 2 (J0 × J2))) μ :=
    (WithLp.prod_continuous_toLp 2 J0 J2).comp_aestronglyMeasurable hp
  exact hr.congr (hRead f)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
