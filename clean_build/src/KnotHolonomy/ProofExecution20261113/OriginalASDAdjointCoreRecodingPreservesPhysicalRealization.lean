import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointReselectionPreservesWeightedTensorDistances
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDAdjointReselectionPreservesWeightedTensorDistances
open KnotHolonomy.FullContracts20261013.CovariantSobolev

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization

universe u

/-- Compare distances after extracting one subsequence that converges pointwise in both reads. -/
private theorem ae_equal_distances_at_limits
    {P W : Type*} [MeasurableSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure P} {f₀ f₁ : ℕ → Lp W 2 μ} {x₀ x₁ : Lp W 2 μ}
    (φ : P → ℝ) (a₀ a₁ : P → W)
    (hf₀ : Tendsto f₀ atTop (𝓝 x₀)) (hf₁ : Tendsto f₁ atTop (𝓝 x₁))
    (hDist : ∀ n, ∀ᵐ q ∂μ, dist (a₀ q) (φ q • f₀ n q) = dist (a₁ q) (φ q • f₁ n q)) :
    ∀ᵐ q ∂μ, dist (a₀ q) (φ q • x₀ q) = dist (a₁ q) (φ q • x₁ q) := by
  obtain ⟨s, hs, hs₀⟩ := (tendstoInMeasure_of_tendsto_Lp hf₀).exists_seq_tendsto_ae
  have hSub₁ : Tendsto (fun n => f₁ (s n)) atTop (𝓝 x₁) := hf₁.comp hs.tendsto_atTop
  obtain ⟨t, ht, ht₁⟩ := (tendstoInMeasure_of_tendsto_Lp hSub₁).exists_seq_tendsto_ae
  filter_upwards [hs₀, ht₁, ae_all_iff.mpr hDist] with q h₀ h₁ hq
  have hCont (z : W) : Continuous (fun v : W => dist z (φ q • v)) :=
    continuous_const.dist (continuous_const.smul continuous_id)
  have hLimit₀ : Tendsto (fun n => dist (a₀ q) (φ q • f₀ (s (t n)) q)) atTop
      (𝓝 (dist (a₀ q) (φ q • x₀ q))) :=
    ((hCont (a₀ q)).tendsto (x₀ q)).comp (h₀.comp ht.tendsto_atTop)
  have hLimit₁ : Tendsto (fun n => dist (a₀ q) (φ q • f₀ (s (t n)) q)) atTop
      (𝓝 (dist (a₁ q) (φ q • x₁ q))) :=
    (((hCont (a₁ q)).tendsto (x₁ q)).comp h₁).congr (fun n => (hq (s (t n))).symm)
  exact tendsto_nhds_unique hLimit₀ hLimit₁

private abbrev Readout (p : ℕ) :=
  EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDDomains.coefficientDimension)

section Native

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

private def unitRead (S : ASDSetup.Raw.{u} d ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ {p : ℕ}, ASDAdjoint.CovariantTensor S.bundle p →
      ASDGeometry.Complement S.completion → Readout p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p a
  exact CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) a

private theorem unitRead_smul (S : ASDSetup.Raw.{u} d ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ {p : ℕ} (φ : ASDGeometry.Complement S.completion → ℝ)
      (a : ASDAdjoint.CovariantTensor S.bundle p) (q : ASDGeometry.Complement S.completion),
      unitRead S (fun x => φ x • a x) q = φ q • unitRead S a q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro p φ a q
  let read := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    (p := p) ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
  have hRead (T : ASDAdjoint.CovariantTensor S.bundle p) : unitRead S T q = read (T q) := by
    dsimp only [read]
    rw [congrFun (CFCMetricReadout.originalTensorReadout_full_value (p := p)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis) (T q)]
    simp only [unitRead, CovariantWeakSobolev.weightedTensor, one_mul]
  rw [hRead, hRead]
  exact map_smul read (φ q) (a q)

private theorem zeroJet_ofCore_ae (S : ASDSetup.Raw.{u} d ν omega) (p k : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) :=
      borel (ASDGeometry.Complement S.completion)
    let args := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k
    ∀ c : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k,
      ∀ᵐ q ∂S.measure, (ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k (args c)) q = unitRead S c.val.val q := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) :=
    borel (ASDGeometry.Complement S.completion)
  intro args c
  filter_upwards [(c.val.property.2 (0 : Fin (k + 1))).coeFn_toLp] with q hq
  refine hq.trans ?_
  change CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
    S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) c.val.val 0 q = unitRead S c.val.val q
  simp only [unitRead, CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor,
    CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self]
  rfl

end Native

/-- Continuous recoding of the same physical smooth cores preserves the original realization
of every completed class at every scalar weight. -/
theorem the_same_core_recoding_preserves_the_literal_physical_realization :
    ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (J' : ASDAdjoint.Geometry S.bundle)
      (D' : ASDAdjoint.NativeAdjointConnection S.bundle J' S.reference.val.val) (p k : ℕ),
    let R : ASDSetup.Raw.{u} d ν omega := { S with adjoint := J', nativeAdjoint := D' }
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let O₀ := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k
    let O₁ := ASDDomains.OrbifoldCore R.bundle R.adjoint R.atlas R.metricData.metric R.measure
      R.reference.val.val R.nativeAdjoint p k
    let Z₀ := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k
    let Z₁ := ASDDomains.Sobolev R.bundle R.adjoint R.atlas R.metricData.metric R.measure
      R.reference.val.val R.nativeAdjoint p k
    ∀ (F : O₀ → O₁) (L : Z₀ → Z₁),
      Continuous L →
      (∀ c, (F c).val.val = c.val.val) →
      (∀ c, L (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k c) =
        ASDDomains.ofCore R.bundle R.adjoint R.atlas R.metricData.metric R.measure
          R.reference.val.val R.nativeAdjoint p k (F c)) →
      ∀ (φ : ASDGeometry.Complement S.completion → ℝ) (x : Z₀)
        (a : ASDAdjoint.CovariantTensor S.bundle p),
        ASDDomains.PhysicalRealization R.bundle R.adjoint R.atlas R.metricData.metric R.measure
          R.reference.val.val R.nativeAdjoint p k φ (L x) a ↔
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint p k φ x a := by
  intro K d ν omega S J' D' p k R
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro O₀ O₁ Z₀ Z₁ F L hL hTensor hMap φ x a
  let P := ASDGeometry.Complement S.completion
  let _ : MeasurableSpace P := borel P
  let μ := S.measure
  let coreMap := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  let i₀ : O₀ → Z₀ := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k
  let i₁ : O₁ → Z₁ := ASDDomains.ofCore R.bundle R.adjoint R.atlas R.metricData.metric R.measure
    R.reference.val.val R.nativeAdjoint p k
  have hx : x.val ∈ closure (range coreMap) := x.property
  obtain ⟨s, hs⟩ := mem_closure_iff_seq_limit.mp hx
  choose c hc using hs.1
  have hOld : Tendsto (fun n => i₀ (c n)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr (hs.2.congr (fun n => (hc n).symm))
  have hNew : Tendsto (fun n => i₁ (F (c n))) atTop (𝓝 (L x)) :=
    ((hL.tendsto x).comp hOld).congr (fun n => hMap (c n))

  let zero₀ : Z₀ → Lp (Readout p) 2 μ := ASDDomains.zeroJet S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  let zero₁ : Z₁ → Lp (Readout p) 2 μ := ASDDomains.zeroJet R.bundle R.adjoint R.atlas
    R.metricData.metric R.measure R.reference.val.val R.nativeAdjoint p k
  let proj : ASDDomains.JetSpace μ p k →L[ℝ] Lp (Readout p) 2 μ :=
    PiLp.proj 2 _ (0 : Fin (k + 1))
  have hCont₀ : Continuous zero₀ := proj.continuous.comp continuous_subtype_val
  have hCont₁ : Continuous zero₁ := proj.continuous.comp continuous_subtype_val
  have hZero₀ : Tendsto (fun n => zero₀ (i₀ (c n))) atTop (𝓝 (zero₀ x)) :=
    (hCont₀.tendsto x).comp hOld
  have hZero₁ : Tendsto (fun n => zero₁ (i₁ (F (c n)))) atTop (𝓝 (zero₁ (L x))) :=
    (hCont₁.tendsto (L x)).comp hNew

  have hDist : ∀ n, ∀ᵐ q ∂μ,
      dist (unitRead S a q) (φ q • zero₀ (i₀ (c n)) q) =
        dist (unitRead R a q) (φ q • zero₁ (i₁ (F (c n))) q) := by
    intro n
    filter_upwards [zeroJet_ofCore_ae S p k (c n), zeroJet_ofCore_ae R p k (F (c n))]
      with q hq₀ hq₁
    change zero₀ (i₀ (c n)) q = unitRead S (c n).val.val q at hq₀
    change zero₁ (i₁ (F (c n))) q = unitRead R (F (c n)).val.val q at hq₁
    rw [hTensor (c n)] at hq₁
    let b : ASDAdjoint.CovariantTensor S.bundle p := fun x => φ x • (c n).val.val x
    have hAt := (the_same_physical_weighted_tensor_keeps_its_pointwise_and_lp_distances
        S.bundle S.adjoint J' S.metricData.metric μ p (fun _ => 1) a b).2.1 q
    change dist (unitRead S a q) (unitRead S b q) = dist (unitRead R a q) (unitRead R b q) at hAt
    change dist (unitRead S a q) (unitRead S (fun x => φ x • (c n).val.val x) q) =
      dist (unitRead R a q) (unitRead R (fun x => φ x • (c n).val.val x) q) at hAt
    rw [unitRead_smul S, unitRead_smul R, ← hq₀, ← hq₁] at hAt
    exact hAt

  have hLimit := ae_equal_distances_at_limits φ (unitRead S a) (unitRead R a) hZero₀ hZero₁ hDist
  change (unitRead R a =ᵐ[μ] fun q => φ q • zero₁ (L x) q) ↔
    (unitRead S a =ᵐ[μ] fun q => φ q • zero₀ x q)
  constructor
  · intro h
    filter_upwards [hLimit, h] with q hq hReal
    exact dist_eq_zero.mp (hq.trans (dist_eq_zero.mpr hReal))
  · intro h
    filter_upwards [hLimit, h] with q hq hReal
    exact dist_eq_zero.mp (hq.symm.trans (dist_eq_zero.mpr hReal))

#print axioms the_same_core_recoding_preserves_the_literal_physical_realization

end KnotHolonomy.ProofExecution20261113.OriginalASDAdjointCoreRecodingPreservesPhysicalRealization

