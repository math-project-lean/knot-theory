import KnotHolonomy.ContractRevision20261020.NativeOriginalCompactL4
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Transfer a proved uniform original-core Sobolev estimate to the SAME
original completed configuration. Both L2 limits are the literal zero and
first original jet limits. This consumer supplies no geometric estimate
itself: that estimate must be proved for all actual original core tensors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261020.NativeOriginalGlobalL4Admission

theorem nativeL4_limit_of_twoJet_estimate
    {X A B : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [NormedAddCommGroup B] (μ : Measure X)
    (aN : ℕ → X → A) (daN : ℕ → X → B) (a : X → A) (da : X → B)
    (haN : ∀ N, AEStronglyMeasurable (aN N) μ)
    (ha : MemLp a 2 μ) (hda : MemLp da 2 μ)
    (h0 : Tendsto (fun N => eLpNorm (aN N - a) 2 μ) atTop (𝓝 0))
    (h1 : Tendsto (fun N => eLpNorm (daN N - da) 2 μ) atTop (𝓝 0))
    (L : ℝ≥0∞) (hL : L < ⊤)
    (hbound : ∀ N, eLpNorm (aN N) 4 μ ≤
      L * (eLpNorm (aN N) 2 μ + eLpNorm (daN N) 2 μ)) :
    MemLp a 4 μ := by
  let R := (1 + eLpNorm a 2 μ) + (1 + eLpNorm da 2 μ)
  have hR : R < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨by simp,ha.eLpNorm_lt_top⟩,
      ENNReal.add_lt_top.mpr ⟨by simp,hda.eLpNorm_lt_top⟩⟩
  have hevent : ∀ᶠ N : ℕ in atTop, eLpNorm (aN N) 4 μ ≤ L * R := by
    filter_upwards [(tendsto_order.mp h0).2 1 zero_lt_one,
      (tendsto_order.mp h1).2 1 zero_lt_one] with N hN0 hN1
    have hb0 : eLpNorm (aN N) 2 μ ≤ 1 + eLpNorm a 2 μ := by
      calc
        _ = eLpNorm ((aN N - a) + a) 2 μ := by rw [sub_add_cancel]
        _ ≤ eLpNorm (aN N - a) 2 μ + eLpNorm a 2 μ := eLpNorm_add_le (by norm_num)
        _ ≤ _ := add_le_add hN0.le le_rfl
    have hb1 : eLpNorm (daN N) 2 μ ≤ 1 + eLpNorm da 2 μ := by
      calc
        _ = eLpNorm ((daN N - da) + da) 2 μ := by rw [sub_add_cancel]
        _ ≤ eLpNorm (daN N - da) 2 μ + eLpNorm da 2 μ := eLpNorm_add_le (by norm_num)
        _ ≤ _ := add_le_add hN1.le le_rfl
    exact (hbound N).trans (mul_le_mul_right (add_le_add hb0 hb1) L)
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) h0
  exact (eLpNorm_le_of_tendstoInMeasure hevent hmeasure haN).trans_lt
    (ENNReal.mul_lt_top hL hR)

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeOriginalSolutionCurvature NativeOriginalCanonicalJetConvergence
open NativeOriginalLocalL4 NativeOriginalCoreGraphSequence NativeCanonicalSolutionCurvature
open NativeFirstJetCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (m : ℕ) (hμ : ASDGeometry.MetricVolumeCondition G g μ) (hm : 2 ≤ m)
local instance nativeOriginalGlobalL4Measurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

include hμ hm in
theorem originalPhysicalRepresentative_global_L4_of_core_estimate
    (L : ℝ≥0∞) (hL : L < ⊤) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    (∀ a : ASDClosedGraph.ConnectionCore E J atlas g μ Aref Dref m,
      eLpNorm (ASDDomains.nativeTensorCoefficient E J g a.val.val) 4 μ ≤
        L * (eLpNorm (ASDDomains.nativeTensorCoefficient E J g a.val.val) 2 μ +
          eLpNorm (ASDDomains.nativeTensorCoefficient E J g
            (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
              a.val.val)) 2 μ)) →
    ∀ u : ASDClosedGraph.OriginalConfiguration E J atlas g μ Aref Dref m,
      MemLp (ASDDomains.nativeTensorCoefficient E J g
        (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) 4 μ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hbound u
  obtain ⟨a,hconv⟩ := originalConfiguration_core_sequence E J atlas g μ Aref Dref m u
  have hma : MemLp (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) 2 μ := by
    rw [originalPhysicalRepresentative_coefficient_eq_zeroJet E J atlas g μ Aref Dref m u]
    exact Lp.memLp (u.val 0)
  have hzero := originalCoreJet_coefficient_tendsto E J atlas g μ Aref Dref
    1 (m-1) a u.val hconv 0
  have h0 : Tendsto (fun N => eLpNorm
      (ASDDomains.nativeTensorCoefficient E J g (a N).val.val -
        ASDDomains.nativeTensorCoefficient E J g
          (originalPhysicalRepresentative E J atlas g μ Aref Dref m u)) 2 μ)
      atTop (𝓝 0) := by
    simpa only [Fin.val_zero, nativeWeightedJet_order_zero E J g Aref Dref,
      originalPhysicalRepresentative_coefficient_eq_zeroJet E J atlas g μ Aref Dref m u]
      using hzero
  exact nativeL4_limit_of_twoJet_estimate μ
    (fun N => ASDDomains.nativeTensorCoefficient E J g (a N).val.val)
    (fun N => ASDDomains.nativeTensorCoefficient E J g
      (actualFirstJetTensor ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
        (a N).val.val))
    (ASDDomains.nativeTensorCoefficient E J g
      (originalPhysicalRepresentative E J atlas g μ Aref Dref m u))
    (ASDDomains.nativeTensorCoefficient E J g
      (canonicalOriginalFirstTensor E J atlas g μ Aref Dref hμ m hm u))
    (fun N => (originalCore_zero_coefficient_memLp E J atlas g μ Aref Dref m (a N)).aestronglyMeasurable)
    hma (canonicalOriginalFirst_coefficient_memLp E J atlas g μ Aref Dref m hμ hm u)
    h0 (originalCore_first_L2_canonical_tendsto E J atlas g μ Aref Dref m hμ hm a u hconv)
    L hL (fun N => hbound (a N))

end KnotHolonomy.ContractRevision20261020.NativeOriginalGlobalL4Admission
