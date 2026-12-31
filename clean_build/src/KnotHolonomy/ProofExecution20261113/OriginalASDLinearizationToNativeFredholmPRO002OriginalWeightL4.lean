import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalH1L4

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002OriginalWeightL4
universe u

def SameOriginalWeightL4Expected : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;

  S.GeometryConditions → ∀ (isR : Bool → Prop), S.EndWeightConditions isR →
    ∀ (degree : ℕ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (k : ℕ), 1 ≤ k →
        ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D degree k)
          (a : ASDAdjoint.CovariantTensor E degree),
          ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
            degree k φ aHigher a →
          let read := fun q : P => CFCMetricReadout.originalTensorReadout
            ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis (a q);
          eLpNorm read 4 μ ≤ C * ENNReal.ofReal ‖aHigher.val‖ ∧ MemLp read 4 μ

/-- The original weight and original physical tensor have the same global L4
bound for the contract's arbitrary end predicate. Only smoothness and the
original bound 0 < weight ≤ 1 enter; no frame measurability is assumed. -/
theorem same_original_weighted_physical_tensor_has_global_L4_for_its_actual_end_predicate :
    SameOriginalWeightL4Expected.{u} := by
  unfold SameOriginalWeightL4Expected
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro E J g μ D φ hGeom isR hWeights degree
  obtain ⟨C, hC, hBound⟩ :=
    OriginalASDDataToCoulombQuotient.same_original_raw_global_Sobolev_zeroJet_L4_bound
      S hGeom degree
  refine ⟨C, hC, ?_⟩
  intro k hk aHigher a ha read
  let z := ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D degree k aHigher
  have hRead (q : P) :
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) a q = read q := by
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout, read]
  have hEq : read =ᵐ[μ] fun q => φ q • z q := by
    filter_upwards [ha] with q hq
    exact (hRead q).symm.trans hq
  have hProduct : AEStronglyMeasurable (fun q => φ q • z q) μ :=
    (hWeights.1.1.continuous.aestronglyMeasurable).smul (Lp.aestronglyMeasurable z)
  have hDom : ∀ᵐ q ∂μ, ‖φ q • z q‖ ≤ ‖z q‖ := by
    apply Eventually.of_forall
    intro q
    have hφ : |φ q| ≤ 1 := by
      rw [abs_of_pos (hWeights.1.2.1 q).1]
      exact (hWeights.1.2.1 q).2
    calc
      ‖φ q • z q‖ = |φ q| * ‖z q‖ := norm_smul _ _
      _ ≤ 1 * ‖z q‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ = ‖z q‖ := one_mul _
  have hResult : eLpNorm read 4 μ ≤ C * ENNReal.ofReal ‖aHigher.val‖ := by
    calc
      eLpNorm read 4 μ = eLpNorm (fun q => φ q • z q) 4 μ := eLpNorm_congr_ae hEq
      _ ≤ eLpNorm z 4 μ := eLpNorm_mono_ae hProduct hDom
      _ ≤ C * ENNReal.ofReal ‖aHigher.val‖ := hBound k hk aHigher
  exact ⟨hResult, hResult.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002OriginalWeightL4
