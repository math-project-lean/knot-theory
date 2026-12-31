import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndStripProfilesHaveEveryUniformOrdinaryDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

universe u


open private KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp_read from KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm

local notation "restrictLp" => KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp
local notation "restrictLp_read" => KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp_read

-- The estimates below use the literal restriction of each L² jet slot.
section LocalEnergy

variable {P : Type*} [MeasurableSpace P] {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)]

private theorem lp_norm_sq_eq_integral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure P} (x : Lp V 2 μ) :
    ‖x‖ ^ 2 = ∫ q, ‖x q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

private theorem lp_integrable_sq {V : Type*} [NormedAddCommGroup V]
    {μ : Measure P} (x : Lp V 2 μ) :
    Integrable (fun q => ‖x q‖ ^ 2) μ := by
  have h := (Lp.memLp x).integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [Real.rpow_natCast] using h

private theorem restrictLp_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure P} (s : Set P) (x : Lp V 2 μ) :
    ‖restrictLp μ s x‖ ^ 2 = ∫ q in s, ‖x q‖ ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [restrictLp_read s x] with q hq
  simp only [hq]

private theorem lp_norm_sq_eq_local_of_supported {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure P} {s : Set P} (hs : MeasurableSet s)
    (x : Lp V 2 μ) (hx : ∀ᵐ q ∂μ.restrict sᶜ, x q = 0) :
    ‖x‖ ^ 2 = ∫ q in s, ‖x q‖ ^ 2 ∂μ := by
  have h := lp_integrable_sq x
  have ho : (∫ q in sᶜ, ‖x q‖ ^ 2 ∂μ) = 0 := by
    calc
      _ = ∫ q in sᶜ, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hx] with q hq
        simp [hq]
      _ = 0 := by simp
  calc
    ‖x‖ ^ 2 = ∫ q, ‖x q‖ ^ 2 ∂μ := lp_norm_sq_eq_integral x
    _ = (∫ q in s, ‖x q‖ ^ 2 ∂μ) + ∫ q in sᶜ, ‖x q‖ ^ 2 ∂μ := by
      calc
        _ = ∫ q, ‖x q‖ ^ 2 ∂(μ.restrict s + μ.restrict sᶜ) := by
          rw [Measure.restrict_add_restrict_compl hs]
        _ = _ := integral_add_measure h.restrict h.restrict
    _ = _ := by rw [ho, add_zero]

private theorem jet_local_energy_of_pointwise {μ : Measure P} {s : Set P}
    (hs : MeasurableSet s) (f g : PiLp 2 (fun i => Lp (F i) 2 μ)) (C : ℝ)
    (h : ∀ᵐ q ∂μ.restrict s, ∑ i, ‖g.ofLp i q‖ ^ 2 ≤
      C ^ 2 * ∑ i, ‖f.ofLp i q‖ ^ 2)
    (hg : ∀ i, ∀ᵐ q ∂μ.restrict sᶜ, g.ofLp i q = 0) :
    ‖g‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖f.ofLp i q‖ ^ 2 ∂μ := by
  have hfInt (i : ι) : Integrable (fun q => ‖f.ofLp i q‖ ^ 2) (μ.restrict s) :=
    (lp_integrable_sq (f.ofLp i)).restrict
  have hgInt (i : ι) : Integrable (fun q => ‖g.ofLp i q‖ ^ 2) (μ.restrict s) :=
    (lp_integrable_sq (g.ofLp i)).restrict
  have hfSum := integrable_finsetSum Finset.univ (fun i _ => hfInt i)
  have hgSum := integrable_finsetSum Finset.univ (fun i _ => hgInt i)
  have hle := integral_mono_ae hgSum (hfSum.const_mul (C ^ 2)) h
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hfInt i),
    integral_finsetSum _ (fun i _ => hgInt i)] at hle
  simpa only [PiLp.norm_sq_eq_of_L2, lp_norm_sq_eq_local_of_supported hs _ (hg _)] using hle

private theorem supported_strip_bound_of_dense_core {μ : Measure P} {s : Set P}
    (hs : MeasurableSet s) (X : Submodule ℝ (PiLp 2 (fun i => Lp (F i) 2 μ)))
    {Core : Type*} (core : Core → X) (hDense : DenseRange core)
    (T : X →L[ℝ] X) (C : ℝ) (hC : 0 ≤ C)
    (hEnergy : ∀ a, ‖T (core a)‖ ^ 2 ≤ C ^ 2 *
      ∑ i, ∫ q in s, ‖(core a).val.ofLp i q‖ ^ 2 ∂μ)
    (hSupport : ∀ a i, ∀ᵐ q ∂μ, q ∉ s → (T (core a)).val.ofLp i q = 0) :
    ‖T‖ ≤ C ∧ ∀ x : X,
      (∀ i, ∀ᵐ q ∂μ, q ∉ s → (T x).val.ofLp i q = 0) ∧
      ‖T x‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ := by
  let proj (i : ι) : X →L[ℝ] Lp (F i) 2 μ :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun i => Lp (F i) 2 μ) i).comp X.subtypeL
  have hLocal : ∀ x : X, ‖T x‖ ^ 2 ≤ C ^ 2 *
      ∑ i, ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ := by
    simp only [← restrictLp_norm_sq]
    refine isClosed_property (p := fun x : X => ‖T x‖ ^ 2 ≤ C ^ 2 *
      ∑ i, ‖restrictLp μ s (proj i x)‖ ^ 2) hDense ?_ ?_
    · apply isClosed_le (T.continuous.norm.pow 2)
      apply continuous_const.mul
      apply continuous_finsetSum _ (fun i _ => ?_)
      exact ((restrictLp μ s).continuous.comp (proj i).continuous).norm.pow 2
    · intro a
      change ‖T (core a)‖ ^ 2 ≤ C ^ 2 *
        ∑ i, ‖restrictLp μ s ((core a).val.ofLp i)‖ ^ 2
      simpa only [restrictLp_norm_sq] using hEnergy a
  have hZero (i : ι) (x : X) :
      restrictLp μ sᶜ ((T x).val.ofLp i) = 0 := by
    refine isClosed_property (p := fun z : X => restrictLp μ sᶜ (proj i (T z)) = 0)
      hDense ?_ ?_ x
    · exact isClosed_eq (((restrictLp μ sᶜ).comp ((proj i).comp T)).continuous)
        continuous_const
    · intro a
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have hCore := (ae_restrict_iff' hs.compl).mpr (hSupport a i)
      exact (restrictLp_read sᶜ ((T (core a)).val.ofLp i)).trans hCore
  have hOp : ‖T‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound T hC
    intro x
    have hSum : (∑ i, ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ) ≤ ‖x‖ ^ 2 := by
      change _ ≤ ‖x.val‖ ^ 2
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_le_sum
      intro i _
      rw [lp_norm_sq_eq_integral]
      exact integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun q => sq_nonneg ‖x.val.ofLp i q‖)) (lp_integrable_sq _)
    have h := (hLocal x).trans (mul_le_mul_of_nonneg_left hSum (sq_nonneg C))
    rw [← mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp h
  refine ⟨hOp, fun x => ⟨fun i => ?_, hLocal x⟩⟩
  apply (ae_restrict_iff' hs.compl).mp
  exact (restrictLp_read sᶜ ((T x).val.ofLp i)).symm.trans
    (Lp.eq_zero_iff_ae_eq_zero.mp (hZero i x))

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.extend_from_dense_zero_readout
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.bounded_scalar_zero_readout from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

private theorem local_energy_le_global {μ : Measure P} (s : Set P)
    (x : PiLp 2 (fun i => Lp (F i) 2 μ)) :
    (∑ i, ∫ q in s, ‖x.ofLp i q‖ ^ 2 ∂μ) ≤ ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [lp_norm_sq_eq_integral]
  exact integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (fun q => sq_nonneg ‖x.ofLp i q‖)) (lp_integrable_sq _)

private theorem extend_supported_strip_of_core {μ : Measure P} {s : Set P}
    (hs : MeasurableSet s) (X : Submodule ℝ (PiLp 2 (fun i => Lp (F i) 2 μ)))
    [CompleteSpace X] (core : Submodule ℝ X) (hDense : DenseRange core.subtypeL)
    (z : ι) (hReadInjective : Injective (fun x : X => x.val.ofLp z))
    (φ : P → ℝ) (hφ : AEStronglyMeasurable φ μ) (hφBound : ∀ q, ‖φ q‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hLift : ∀ a : core, ∃ b : X,
      (fun q => b.val.ofLp z q) =ᵐ[μ] (fun q => φ q • a.val.val.ofLp z q) ∧
      (∀ i, ∀ᵐ q ∂μ, q ∉ s → b.val.ofLp i q = 0) ∧
      ‖b‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖a.val.val.ofLp i q‖ ^ 2 ∂μ) :
    ∃ T : X →L[ℝ] X, ‖T‖ ≤ C ∧
      ∀ x : X,
        (fun q => (T x).val.ofLp z q) =ᵐ[μ] (fun q => φ q • x.val.ofLp z q) ∧
        (∀ i, ∀ᵐ q ∂μ, q ∉ s → (T x).val.ofLp i q = 0) ∧
        ‖T x‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ := by
  let R : X →L[ℝ] Lp (F z) 2 μ :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun i => Lp (F i) 2 μ) z).comp X.subtypeL
  obtain ⟨M₀, hM₀⟩ := KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.bounded_scalar_zero_readout
    (F := F z) μ φ hφ hφBound
  have hMbound (x : Lp (F z) 2 μ) : ‖M₀ x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hM₀ x] with q hq
    rw [hq, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφBound q)
  let M := M₀.mkContinuous 1 hMbound
  have hM (x : Lp (F z) 2 μ) :
      (fun q => M x q) =ᵐ[μ] (fun q => φ q • x q) := hM₀ x
  choose b hb using hLift
  have hZero (a : core) : R (b a) = M (R a.val) :=
    Lp.ext ((hb a).1.trans (hM (R a.val)).symm)
  have hBound (a : core) : ‖b a‖ ≤ C * ‖a.val‖ := by
    have h := (hb a).2.2.trans
      (mul_le_mul_of_nonneg_left (local_energy_le_global s a.val.val) (sq_nonneg C))
    rw [← mul_pow] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp h
  obtain ⟨T, _, hT⟩ := KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.extend_from_dense_zero_readout core hDense
    R.toLinearMap hReadInjective M.toLinearMap C hC
    (fun a => ⟨b a, hZero a, hBound a⟩)
  have hOnCore (a : core) : T a.val = b a :=
    hReadInjective ((hT a).trans (hZero a).symm)
  have hRead (x : X) : R (T x) = M (R x) :=
    isClosed_property (p := fun y : X => R (T y) = M (R y)) hDense
      (isClosed_eq (R.comp T).continuous (M.comp R).continuous) hT x
  have hLocal := supported_strip_bound_of_dense_core hs X core.subtypeL hDense T C hC
    (fun a => by simpa only [Submodule.subtypeL_apply, hOnCore] using (hb a).2.2)
    (fun a i => by simpa only [Submodule.subtypeL_apply, hOnCore] using (hb a).2.1 i)
  refine ⟨T, hLocal.1, fun x => ⟨?_, hLocal.2 x⟩⟩
  rw [← show R (T x) = (T x).val.ofLp z from rfl, hRead x]
  exact hM (R x)

end LocalEnergy

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.native_zero_projection_injective
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

section CoreRange

variable {P : Type*} [MeasurableSpace P] {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]

private theorem extend_supported_strip_of_jet_range {μ : Measure P} {s : Set P}
    (hs : MeasurableSet s) {Core : Type*} (j : Core → PiLp 2 (fun i => Lp (F i) 2 μ))
    (D₀ : Submodule ℝ (PiLp 2 (fun i => Lp (F i) 2 μ)))
    (hD₀ : (D₀ : Set _) = Set.range j)
    (X : Submodule ℝ (PiLp 2 (fun i => Lp (F i) 2 μ)))
    (hX : (X : Set _) = closure (Set.range j))
    (z : ι) (hReadInjective : Injective (fun x : X => x.val.ofLp z))
    (φ : P → ℝ) (hφ : AEStronglyMeasurable φ μ) (hφBound : ∀ q, ‖φ q‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hLift : ∀ a : Core, ∃ b : Core,
      (fun q => (j b).ofLp z q) =ᵐ[μ] (fun q => φ q • (j a).ofLp z q) ∧
      (∀ i, ∀ᵐ q ∂μ, q ∉ s → (j b).ofLp i q = 0) ∧
      ‖j b‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖(j a).ofLp i q‖ ^ 2 ∂μ) :
    ∃ T : X →L[ℝ] X, ‖T‖ ≤ C ∧
      ∀ x : X,
        (fun q => (T x).val.ofLp z q) =ᵐ[μ] (fun q => φ q • x.val.ofLp z q) ∧
        (∀ i, ∀ᵐ q ∂μ, q ∉ s → (T x).val.ofLp i q = 0) ∧
        ‖T x‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ := by
  let Jet := PiLp 2 (fun i => Lp (F i) 2 μ)
  let D := D₀.comap X.subtype
  have hInX (a) : j a ∈ X := by
    rw [show j a ∈ X ↔ j a ∈ (X : Set Jet) from Iff.rfl, hX]
    exact subset_closure ⟨a, rfl⟩
  have hImage : Subtype.val '' Set.range D.subtypeL = Set.range j := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [← hD₀]
      exact x.property
    · rintro ⟨a, rfl⟩
      let x : X := ⟨j a, hInX a⟩
      have hx : x ∈ D := by
        change j a ∈ (D₀ : Set Jet)
        rw [hD₀]
        exact ⟨a, rfl⟩
      exact ⟨x, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hDense : DenseRange D.subtypeL := by
    intro x
    apply closure_subtype.mpr
    rw [hImage, ← show (X : Set Jet) = closure (Set.range j) from hX]
    exact x.property
  have hClosed : IsClosed (X : Set Jet) := by
    rw [hX]
    exact isClosed_closure
  have _ : CompleteSpace X := @IsClosed.completeSpace_coe _ _ _ _ hClosed
  refine extend_supported_strip_of_core hs X D hDense z hReadInjective φ hφ hφBound C hC ?_
  rintro ⟨⟨x, hx⟩, ha⟩
  change x ∈ (D₀ : Set Jet) at ha
  rw [hD₀] at ha
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, hb⟩ := hLift a
  exact ⟨⟨j b, hInX b⟩, hb⟩

end CoreRange

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.native_zero_projection_injective
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency true in
set_option linter.style.haveILetI false in
private theorem native_strip_multiplier_of_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (k : ℕ) :
    let P := ASDGeometry.Complement S.completion
    let _ : MeasurableSpace P := borel P
    let μ := S.measure
    let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint 0 k
    let Native := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint 0 k
    let Jet := ASDDomains.JetSpace μ 0 k
    let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      μ S.reference.val.val S.nativeAdjoint 0 k
    ∀ (s : Set P), MeasurableSet s → ∀ (φ : P → ℝ),
      AEStronglyMeasurable φ μ → (∀ q, ‖φ q‖ ≤ 1) → ∀ (C : ℝ), 0 ≤ C →
      (∀ a : Core, ∃ b : Core,
        (fun q => (j b).ofLp 0 q) =ᵐ[μ] (fun q => φ q • (j a).ofLp 0 q) ∧
        (∀ i, ∀ᵐ q ∂μ, q ∉ s → (j b).ofLp i q = 0) ∧
        ‖j b‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖(j a).ofLp i q‖ ^ 2 ∂μ) →
      ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
      ∃ T : X →L[ℝ] X, ‖T‖ ≤ C ∧
        ∀ x : X,
          (fun q => (T x).val.ofLp 0 q) =ᵐ[μ] (fun q => φ q • x.val.ofLp 0 q) ∧
          (∀ i, ∀ᵐ q ∂μ, q ∉ s → (T x).val.ofLp i q = 0) ∧
          ‖T x‖ ^ 2 ≤ C ^ 2 * ∑ i, ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ := by
  classical
  dsimp only
  intro s hs φ hφ hφBound C hC hLift X hX
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let μ := S.measure
  let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint 0 k
  let D₀ := AdjointCoreSubspace.coreJetSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint 0 k
  let F (i : Fin (k + 1)) := CovariantSobolev.JetValue
    (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 0 i.val
  exact extend_supported_strip_of_jet_range (F := F) (μ := (S.measure : Measure _))
    hs j D₀
    (AdjointCoreSubspace.coreJetSubmodule_carrier S.bundle S.adjoint S.atlas
      S.metricData.metric μ S.reference.val.val S.nativeAdjoint 0 k)
    X hX 0
    (KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.native_zero_projection_injective
      S hS k X hX)
    φ hφ hφBound C hC hLift

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.global_cutoff_bound_of_compact_transition from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

set_option maxHeartbeats 900000 in
set_option linter.style.haveILetI false in
private theorem compact_strip_family_core_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    {ι : Type*} [Fintype ι] :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let JetNorm := fun (T : ASDAdjoint.CovariantTensor S.bundle 0) j (q : P) =>
      ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T j q‖
    ∀ (w : ι → M → ℝ) (Q : ι → Set M),
      (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w i)) →
      (∀ i (a : Completion.Surface disk),
        let C := (S.atlas.charts a).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w i ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
      (∀ i x, ‖w i x‖ ≤ 1) → (∀ i, IsCompact (Q i)) →
      (∀ i x, x ∉ Q i → w i x = 0) →
      ∀ k : ℕ, ∃ B > 0, ∀ i (T : ASDAdjoint.CovariantTensor S.bundle 0),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
        ∀ (j : Fin (k + 1)) (q : P),
          JetNorm (fun x => w i x.val • T x) j.val q ≤ B * ∑ l : Fin (k + 1), JetNorm T l.val q := by
  classical
  dsimp only
  intro w Q hw hCover hBound hCompact hOutside k
  let G := S.completion
  let P := ASDGeometry.Complement G
  let M := Completion.Ambient disk
  letI : T2Space M := G.ambientT2
  have hConst (i : ι) (q : P) (hq : q.val ∉ Q i) :
      ∃ O : Set P, IsOpen O ∧ q ∈ O ∧ EqOn (fun x => w i x.val) (fun _ => w i q.val) O := by
    refine ⟨{x : P | x.val ∉ Q i}, ?_, hq, ?_⟩
    · exact (hCompact i).isClosed.isOpen_compl.preimage continuous_subtype_val
    · intro x hx
      exact (hOutside i x.val hx).trans (hOutside i q.val hq).symm
  have hOne (i : ι) :=
    KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.global_cutoff_bound_of_compact_transition
      S hS (w i) (hw i) (hCover i) (hBound i) (Q i) (hCompact i) (hConst i) k
  choose D hD hPoint using hOne
  let B := 1 + ∑ i, D i
  have hB : 0 < B := by
    have hSum : 0 ≤ ∑ i, D i := Finset.sum_nonneg (fun i _ => hD i)
    dsimp [B]
    linarith
  have hDB (i : ι) : D i ≤ B :=
    (Finset.single_le_sum (f := D) (fun l _ => hD l) (Finset.mem_univ i)).trans (by
      dsimp [B]
      linarith)
  refine ⟨B, hB, fun i T hT hOrb j q => (hPoint i T hT hOrb j q).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (hDB i) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

private theorem deep_end_strip_profile_jet_eq_shift_of_reference :
    let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))
    let step := fun t : ℝ => Real.smoothTransition (2 * (t - 3 / 2))
    let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) =>
      cut t ^ (p.val + 1) * (step (t - m) - step (t - (m + 1 : ℕ)))
    ∀ (j : ℕ) (p : Fin 2) (m : ℕ), 2 ≤ m → ∀ t : ℝ,
      iteratedDeriv j (c p m) t = iteratedDeriv j (c p 2) (t - (m - 2 : ℕ)) := by
  dsimp only
  intro j p m hm t
  have h := KnotHolonomy.ProofExecution20261113.OriginalASDEndStripProfilesHaveEveryUniformOrdinaryDerivative.the_actual_end_strip_and_plateau_profiles_have_uniform_supported_derivatives_at_every_finite_order
  have hDeep := h.2.2.2.2.2.1
  rw [hDeep j p m hm, hDeep j p 2 le_rfl]
  congr 1
  push_cast [Nat.cast_sub hm]
  ring

set_option pp.deepTerms true in
private theorem deep_end_strip_cutoff_value_eq_its_reference
    {K : Representative} {disk : ImmersedDisk K} (e : Bool) (p : Fin 2) :
    let E := ASDGeometry.openEndMap (d := disk) e
    let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))
    let step := fun t : ℝ => Real.smoothTransition (2 * (t - 3 / 2))
    let c := fun (m : ℕ) (t : ℝ) =>
      cut t ^ (p.val + 1) * (step (t - m) - step (t - (m + 1 : ℕ)))
    ∀ (w : ℕ → Completion.Ambient disk → ℝ),
      (∀ m (z : UnitS3 × Completion.PositiveTime), w m (E z) = c m z.2.val) →
      ∀ (m : ℕ), 2 ≤ m → ∀ (z z' : UnitS3 × Completion.PositiveTime),
        z'.2.val = z.2.val + (m - 2 : ℕ) → w m (E z') = w 2 (E z) := by
  dsimp only
  intro w hRead m hm z z' hTime
  rw [hRead, hRead]
  have h := deep_end_strip_profile_jet_eq_shift_of_reference 0 p m hm z'.2.val
  rw [hTime] at h ⊢
  simpa using h



private theorem sum_sq_le_of_leibniz_slot_bound {I : Type*} [Fintype I]
    (a b : I → ℝ) (B : ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hB : 0 ≤ B) (h : ∀ i, b i ≤ B * ∑ j, a j) :
    ∑ i, (b i) ^ 2 ≤ ((Fintype.card I : ℝ) * B) ^ 2 * ∑ i, (a i) ^ 2 := by
  have hSum : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  have hCS : (∑ i, a i) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, (a i) ^ 2 := by
    simpa [nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) a)
  calc
    _ ≤ ∑ _ : I, (B * ∑ i, a i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact (sq_le_sq₀ (hb i) (mul_nonneg hB hSum)).mpr (h i)
    _ = ((Fintype.card I : ℝ) * B ^ 2) * (∑ i, a i) ^ 2 := by
      simp [nsmul_eq_mul, mul_pow, mul_assoc]
    _ ≤ ((Fintype.card I : ℝ) * B ^ 2) * ((Fintype.card I : ℝ) * ∑ i, (a i) ^ 2) :=
      mul_le_mul_of_nonneg_left hCS (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = _ := by ring

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.l2_slots_of_pointwise_bound from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

set_option maxHeartbeats 950000 in
set_option linter.style.haveILetI false in
private theorem native_strip_multiplier_of_supported_pointwise_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let g := S.metricData.metric
    let W (U : ASDAdjoint.CovariantTensor S.bundle 0) (i : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U i
    let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g
      μ S.reference.val.val S.nativeAdjoint 0 k
    let Native := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g
      μ S.reference.val.val S.nativeAdjoint 0 k
    let Jet := ASDDomains.JetSpace μ 0 k
    ∀ (s : Set P), MeasurableSet s →
    ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
      (∀ a : Completion.Surface disk,
        let C := (S.atlas.charts a).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
      (∀ q : P, ‖w q.val‖ ≤ 1) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ (a : Core) (i : Fin (k + 1)),
        AEStronglyMeasurable (W (fun q => w q.val • a.val.val q) i.val) μ) →
      (∀ (a : Core) (i : Fin (k + 1)) (q : P),
        q ∉ s → W (fun x => w x.val • a.val.val x) i.val q = 0) →
      (∀ (a : Core) (i : Fin (k + 1)) (q : P),
        ‖W (fun x => w x.val • a.val.val x) i.val q‖ ≤
          B * ∑ j : Fin (k + 1), ‖W a.val.val j.val q‖) →
      ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
      ∃ T : X →L[ℝ] X, ‖T‖ ≤ ((k + 1 : ℕ) : ℝ) * B ∧
        ∀ x : X,
          (fun q : P => (T x).val.ofLp 0 q) =ᵐ[μ] (fun q => w q.val • x.val.ofLp 0 q) ∧
          (∀ i : Fin (k + 1), ∀ᵐ q ∂μ, q ∉ s → (T x).val.ofLp i q = 0) ∧
          ‖T x‖ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * B) ^ 2 *
            ∑ i : Fin (k + 1), ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ := by
  classical
  dsimp only
  intro s hs w hw hCover hBound B hB hMeas hSupport hLe
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let μ := S.measure
  let φ : P → ℝ := fun q => w q.val
  have hCont : Continuous φ := hw.continuous.comp continuous_subtype_val
  have hφ : AEStronglyMeasurable φ μ := hCont.aestronglyMeasurable
  let D : ℝ := ((k + 1 : ℕ) : ℝ) * B
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) hB
  refine native_strip_multiplier_of_core S hS k s hs φ hφ hBound D hD ?_
  intro a
  let g := S.metricData.metric
  let W (U : ASDAdjoint.CovariantTensor S.bundle 0) (i : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) U i
  let V : ASDAdjoint.CovariantTensor S.bundle 0 := fun q => φ q • a.val.val q
  obtain ⟨hVS, hVO, hV0⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth S w hw hCover 0
      a.val.val a.val.property.1 a.property
  obtain ⟨hMem, _⟩ := KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.l2_slots_of_pointwise_bound
    (I := Fin (k + 1)) (μ : Measure P) (fun i => W a.val.val i.val) (fun i => W V i.val)
    a.val.property.2 (hMeas a) B hB (hLe a)
  let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g
    μ S.reference.val.val S.nativeAdjoint 0 k
  let b : Core := ⟨⟨V, hVS, hMem⟩, hVO⟩
  let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas g
    μ S.reference.val.val S.nativeAdjoint 0 k
  have hInAE : ∀ᵐ q ∂μ, ∀ i : Fin (k + 1), (j a).ofLp i q = W a.val.val i.val q :=
    ae_all_iff.mpr (fun i => (a.val.property.2 i).coeFn_toLp)
  have hOutAE : ∀ᵐ q ∂μ, ∀ i : Fin (k + 1), (j b).ofLp i q = W V i.val q :=
    ae_all_iff.mpr (fun i => (hMem i).coeFn_toLp)
  have hRead : (fun q => (j b).ofLp 0 q) =ᵐ[μ] (fun q => φ q • (j a).ofLp 0 q) := by
    filter_upwards [hInAE, hOutAE] with q hi ho
    rw [ho 0, hi 0]
    exact hV0 q
  have hSupp (i : Fin (k + 1)) : ∀ᵐ q ∂μ, q ∉ s → (j b).ofLp i q = 0 := by
    filter_upwards [hOutAE] with q ho hqs
    rw [ho i]
    exact hSupport a i q hqs
  have hPoint : ∀ᵐ q ∂μ.restrict s,
      (∑ i, ‖(j b).ofLp i q‖ ^ 2) ≤ D ^ 2 * ∑ i, ‖(j a).ofLp i q‖ ^ 2 := by
    filter_upwards [ae_mono Measure.restrict_le_self hInAE, ae_mono Measure.restrict_le_self hOutAE]
      with q hi ho
    simp only [hi, ho]
    simpa [D, Fintype.card_fin] using sum_sq_le_of_leibniz_slot_bound
      (fun i : Fin (k + 1) => ‖W a.val.val i.val q‖)
      (fun i : Fin (k + 1) => ‖W V i.val q‖) B
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hB (fun i => hLe a i q)
  exact ⟨b, hRead, hSupp, jet_local_energy_of_pointwise hs (j a) (j b) D hPoint
    (fun i => (ae_restrict_iff' hs.compl).mpr (hSupp i))⟩

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.regular_cutoff_jet_constant from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

set_option maxHeartbeats 750000 in
set_option linter.style.haveILetI false in
private theorem native_cutoff_product_jet_zero_off_closed_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let W (U : ASDAdjoint.CovariantTensor S.bundle 0) (i : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U i
    ∀ Q : Set M, IsClosed Q →
      ∀ w : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
      (∀ a : Completion.Surface disk,
        let C := (S.atlas.charts a).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
      (∀ x : M, x ∉ Q → w x = 0) →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 0,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
        ∀ (q : P), q.val ∉ Q → ∀ k,
          W (fun x => w x.val • T x) k q = 0 := by
  dsimp only
  intro Q hQ w hw hCover hOutside T hT hOrb q hq k
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let c := extChartAt (𝓡 4) q
  have hSrc : q ∈ c.source := mem_extChartAt_source q
  have hBack : c.symm (c q) = q := c.left_inv hSrc
  have hDom : c q ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint q := by
    change c q ∈ c.target ∧ c.symm (c q) ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).baseSet
    refine ⟨c.map_source hSrc, ?_⟩
    rw [hBack]
    exact FiberBundle.mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber S.bundle) q
  let O : Set P := {x : P | x.val ∉ Q}
  have hOpen : IsOpen O := hQ.isOpen_compl.preimage continuous_subtype_val
  have hZero : EqOn (fun x : P => w x.val) (fun _ => (0 : ℝ)) O :=
    fun x hx => hOutside x.val hx
  have hh := KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.regular_cutoff_jet_constant
    S hS w hw hCover q (c q) hDom O 0 hOpen
      (show c.symm (c q) ∈ O from hBack.symm ▸ hq) hZero T hT hOrb k
  apply norm_eq_zero.mp
  have hBack' : (extChartAt (𝓡 4) q).symm (c q) = q := hBack
  simpa only [hBack', norm_zero, zero_mul] using hh

set_option maxHeartbeats 850000 in
set_option linter.style.haveILetI false in
private theorem physical_tensor_readout_norm_eq_of_isometry
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    ∀ (q₀ q₁ : P) (L : TangentSpace (𝓡 4) q₀ →L[ℝ] TangentSpace (𝓡 4) q₁),
      (∀ u v, g.tensor q₀ u v = g.tensor q₁ (L u) (L v)) →
      ∀ (T₀ : TangentSpace (𝓡 4) q₀ [×p]→L[ℝ] ASDAdjoint.Fiber S.bundle q₀)
        (T₁ : TangentSpace (𝓡 4) q₁ [×p]→L[ℝ] ASDAdjoint.Fiber S.bundle q₁),
        (∀ z : Fin p → TangentSpace (𝓡 4) q₀, ‖T₀ z‖ = ‖T₁ (fun i => L (z i))‖) →
        ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q₀
            ASDDomains.coefficientBasis T₀‖ =
          ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q₁
            ASDDomains.coefficientBasis T₁‖ := by
  dsimp only
  intro q₀ q₁ L hMetric T₀ T₁ hPoint
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let g := S.metricData.metric
  obtain ⟨e, he⟩ := original_native_metric_isometry_has_same_physical_tangent_isometry G g q₀ q₁ L hMetric
  let b₀ := CFCMetricReadout.originalMetricONB g q₀
  let b₁ := b₀.map e
  have hSq :
      ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q₀
          ASDDomains.coefficientBasis T₀‖ ^ 2 =
        ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q₁
          ASDDomains.coefficientBasis T₁‖ ^ 2 := by
    rw [CFCMetricReadout.originalTensorReadout_norm_sq _ g q₀ _ b₀ T₀,
      CFCMetricReadout.originalTensorReadout_norm_sq _ g q₁ _ b₁ T₁]
    apply Finset.sum_congr rfl
    intro a _
    change ‖T₀ (fun i => (b₀ (a i)).val)‖ ^ 2 =
      ‖T₁ (fun i => (b₁ (a i)).val)‖ ^ 2
    simp only [b₁, OrthonormalBasis.map_apply, he]
    rw [hPoint]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq.ge)

set_option maxHeartbeats 850000 in
set_option linter.style.haveILetI false in
private theorem native_end_weighted_jet_norm_eq_of_isometric_tests
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let D := S.nativeAdjoint
    let C := fun (q : P) => originalActualAdjointEndCoefficient S.bundle e q
    let W (T : ASDAdjoint.CovariantTensor S.bundle 0) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T k
    ∀ (z₀ z₁ : UnitS3 × Completion.PositiveTime)
      (h₀ : ASDGeometry.openEndMap e z₀ ∉ Set.range (Completion.surfaceMap disk))
      (h₁ : ASDGeometry.openEndMap e z₁ ∉ Set.range (Completion.surfaceMap disk)),
      let q₀ := ASDGeometry.endPoint G e z₀ h₀
      let q₁ := ASDGeometry.endPoint G e z₁ h₁
      ∀ (L : TangentSpace (𝓡 4) q₀ →L[ℝ] TangentSpace (𝓡 4) q₁),
        (∀ u v, g.tensor q₀ u v = g.tensor q₁ (L u) (L v)) →
        ∀ (T₀ T₁ : ASDAdjoint.CovariantTensor S.bundle 0),
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T₀ →
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T₁ →
          (∀ v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q₀,
            C q₀ (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₀ k q₀ v) =
            C q₁ (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₁ k q₁
              (fun i => L (v i)))) →
          ‖W T₀ q₀‖ = ‖W T₁ q₁‖ := by
  dsimp only
  intro z₀ z₁ h₀ h₁ L hMetric T₀ T₁ hT₀ hT₁ hTest
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q₀ := ASDGeometry.endPoint G e z₀ h₀
  let q₁ := ASDGeometry.endPoint G e z₁ h₁
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let J₀ := AdjointHigherCovariantJets.smoothJetTensor
    S.bundle S.adjoint g S.reference.val.val D T₀ hT₀ k q₀
  let J₁ := AdjointHigherCovariantJets.smoothJetTensor
    S.bundle S.adjoint g S.reference.val.val D T₁ hT₁ k q₁
  have hJ₀ := AdjointHigherCovariantJets.smoothJetTensor_full_value
    S.bundle S.adjoint g S.reference.val.val D T₀ hT₀ k q₀
  have hJ₁ := AdjointHigherCovariantJets.smoothJetTensor_full_value
    S.bundle S.adjoint g S.reference.val.val D T₁ hT₁ k q₁
  have hEval (v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q₀) :
      ‖J₀ v‖ = ‖J₁ (fun i => L (v i))‖ := by
    have h₀v : J₀ v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₀ k q₀ v :=
      congrFun hJ₀ v
    have h₁v : J₁ (fun i => L (v i)) =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₁ k q₁ (fun i => L (v i)) :=
      congrFun hJ₁ _
    calc
      ‖J₀ v‖ = ‖originalActualAdjointEndCoefficient S.bundle e q₀ (J₀ v)‖ :=
        (original_actual_adjoint_end_coefficient_norm S.bundle e z₀ h₀ (J₀ v)).symm
      _ = ‖originalActualAdjointEndCoefficient S.bundle e q₁ (J₁ (fun i => L (v i)))‖ := by
        rw [h₀v, h₁v]
        exact congrArg norm (hTest v)
      _ = ‖J₁ (fun i => L (v i))‖ :=
        original_actual_adjoint_end_coefficient_norm S.bundle e z₁ h₁ _
  have hRead₀ := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T₀ k q₀ J₀ hJ₀.symm
  have hRead₁ := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T₁ k q₁ J₁ hJ₁.symm
  exact (congrArg norm hRead₀).trans (by
    simpa only [one_smul] using
      (physical_tensor_readout_norm_eq_of_isometry S (CovariantSobolev.tensorRank 0 k)
        q₀ q₁ L hMetric J₀ J₁ hEval).trans (by simpa only [one_smul] using (congrArg norm hRead₁).symm))

set_option maxHeartbeats 600000 in
set_option linter.style.haveILetI false in
private theorem regular_end_bump
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (q : P) (U : Set P), IsOpen U → q ∈ U →
      ∃ (χ : P → ℝ) (L : Set P), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ ∧
        IsCompact L ∧ tsupport χ ⊆ L ∧ L ⊆ U ∧ (∀ᶠ y in 𝓝 q, χ y = 1) := by
  dsimp only
  intro q U hU hq
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  haveI : T2Space (Completion.Ambient disk) := G.ambientT2
  haveI : SecondCountableTopology (Completion.Ambient disk) := G.ambientSecondCountable
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  have hSingle : ({q} : Set P) ⊆ U := Set.singleton_subset_iff.mpr hq
  obtain ⟨L, hL, hqL, hLU⟩ := exists_compact_between isCompact_singleton hU hSingle
  obtain ⟨A, hA, hqA, hAL⟩ := exists_compact_between isCompact_singleton isOpen_interior hqL
  obtain ⟨χ, hχ, _, hSupp, hχ1⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓡 4) (n := ⊤)
      isOpen_interior hA.isClosed hAL
  refine ⟨χ, L, hχ, hL, ?_, hLU, ?_⟩
  · rw [tsupport, hSupp]
    exact closure_minimal interior_subset hL.isClosed
  · have hmem : q ∈ interior A := hqA (Set.mem_singleton q)
    have hNear : ∀ᶠ y in 𝓝 q, y ∈ interior A := isOpen_interior.mem_nhds hmem
    exact hNear.mono
      (fun y hy => (hχ1 y).mp (interior_subset hy))

private theorem actual_end_point_off_surface_iff
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) (z : UnitS3 × Completion.PositiveTime) :
    ASDGeometry.openEndMap e z ∉ Set.range (Completion.surfaceMap disk) ↔
      z.1 ∉ Set.range (ASDGeometry.endKnot (K := K) e) := by
  have h :
      ASDGeometry.openEndMap e ⁻¹' Set.range (Completion.surfaceMap disk) =
        {p | p.1 ∈ Set.range (ASDGeometry.endKnot (K := K) e)} := by
    cases e
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.innerOpenEnd_surface_preimage
    · simpa [ASDGeometry.openEndMap, ASDGeometry.endKnot] using G.outerOpenEnd_surface_preimage
  change z ∉ ASDGeometry.openEndMap e ⁻¹' Set.range (Completion.surfaceMap disk) ↔ _
  rw [h]
  simp only [Set.mem_ofPred_eq]

private theorem end_strip_reference_point
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) (m : ℕ) (hm : 2 ≤ m) (z : UnitS3 × Completion.PositiveTime)
    (hz : ASDGeometry.openEndMap e z ∉ Set.range (Completion.surfaceMap disk))
    (hzg : (3 / 2 : ℝ) + m ≤ z.2.val) :
    let a : ℝ := ((m - 2 : ℕ) : ℝ)
    let ha : 0 ≤ a := Nat.cast_nonneg _
    ∃ z₀ : UnitS3 × Completion.PositiveTime,
      (ASDGeometry.openEndMap e z₀ ∉ Set.range (Completion.surfaceMap disk)) ∧
      1 < z₀.2.val ∧ originalCylinderTimeShift a ha z₀ = z := by
  dsimp only
  let a : ℝ := ((m - 2 : ℕ) : ℝ)
  let t := z.2.val - a
  have ht : 1 < t := by
    dsimp [t, a]
    rw [Nat.cast_sub hm]
    norm_num
    linarith
  let z₀ : UnitS3 × Completion.PositiveTime := ⟨z.1, ⟨t, lt_trans zero_lt_one ht⟩⟩
  have h₀ : ASDGeometry.openEndMap e z₀ ∉ Set.range (Completion.surfaceMap disk) :=
    (actual_end_point_off_surface_iff G e z₀).mpr ((actual_end_point_off_surface_iff G e z).mp hz)
  refine ⟨z₀, h₀, ht, ?_⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  change t + a = z.2.val
  dsimp [t]
  ring

open private KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.actual_smooth_pullback_norms from KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
private theorem translated_cutoff_and_input_have_same_native_jet_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let W (T : ASDAdjoint.CovariantTensor S.bundle 0) (j : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
    ∀ (e : Bool) (U : Set P), IsOpen U →
      (∀ q, q ∈ U ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : E e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = U →
        MapsTo f U U →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ U, ∀ (u v : TangentSpace (𝓡 4) q),
          g.tensor q u v =
            g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : E e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = E e (originalCylinderTimeShift a ha z)) →
        ∀ (z₀ z₁ : UnitS3 × Completion.PositiveTime)
          (hz₀ : E e z₀ ∉ Set.range (Completion.surfaceMap disk))
          (hz₁ : E e z₁ ∉ Set.range (Completion.surfaceMap disk)),
          let q₀ := ASDGeometry.endPoint G e z₀ hz₀
          let q₁ := ASDGeometry.endPoint G e z₁ hz₁
          q₀ ∈ U → f q₀ = q₁ →
          ∀ w : Bool → M → ℝ,
            (∀ b, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w b)) →
            (∀ b (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart
              let O := ASDGeometry.uniformizingSource G ν C
              let lift := w b ∘ ASDGeometry.uniformizingMap G ν C
              ContDiffOn ℝ ∞ lift O ∧ ∀ m : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift O) →
            (∀ y ∈ U, w false y.val = w true (f y).val) →
            ∀ T : ASDAdjoint.CovariantTensor S.bundle 0,
              CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
              ∃ R : ASDAdjoint.CovariantTensor S.bundle 0,
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R ∧
                ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 R ∧
                ∀ j, ‖W R j q₀‖ = ‖W T j q₁‖ ∧
                  ‖W (fun x => w false x.val • R x) j q₀‖ =
                    ‖W (fun x => w true x.val • T x) j q₁‖ := by
  dsimp only
  intro e U hU hRegion a ha f hSource hMap hf hInv hMetric hLaw z₀ z₁ hz₀ hz₁ hq₀ hImage
    w hw hCover hValue T hT hOrb
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q₀ := ASDGeometry.endPoint G e z₀ hz₀
  let q₁ := ASDGeometry.endPoint G e z₁ hz₁
  obtain ⟨χ, L, hχ, hL, hχL, hLU, hχOne⟩ := regular_end_bump G q₀ U hU hq₀
  let R : ASDAdjoint.CovariantTensor S.bundle 0 :=
    fun y => χ y • originalActualAdjointTensorPullback S.bundle S.adjoint e f T y
  have hR : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle S.adjoint
      e U hU hRegion f hSource hMap hf hInv χ hχ (hχL.trans hLU) T hT
  have hRzero (y : P) (hy : y ∉ L) : R y = 0 := by
    have he : χ y = 0 := by
      by_contra hn
      exact hy (hχL (subset_closure hn))
    let Z : TangentSpace (𝓡 4) y [×0]→L[ℝ] ASDAdjoint.Fiber S.bundle y :=
      originalActualAdjointTensorPullback S.bundle S.adjoint e f T y
    change χ y • Z = 0
    exact (congrArg (fun c : ℝ => c • Z) he).trans (zero_smul ℝ Z)
  have hROrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 R := by
    intro s
    apply actual_original_native_tensor_orbifold_smooth_from_compact_raw_read
      S.bundle (S.atlas.charts s) 0 R L hL hRzero
    let C := S.atlas.charts s
    have hOff := original_actual_off_axis_cover_tensor_is_smooth S.bundle S.adjoint
      (Nat.ne_of_gt C.positive_order) C 0 R hR
    change ContDiffOn ℝ ∞ (originalActualOffAxisCoverTensor S.bundle S.adjoint C 0 R) _
    exact hOff
  have hRNear : ∀ᶠ y in 𝓝 q₀, R y = originalActualAdjointTensorPullback S.bundle S.adjoint e f T y :=
    hχOne.mono (fun y hy => by
      let Z : TangentSpace (𝓡 4) y [×0]→L[ℝ] ASDAdjoint.Fiber S.bundle y :=
        originalActualAdjointTensorPullback S.bundle S.adjoint e f T y
      change χ y • Z = Z
      exact (congrArg (fun c : ℝ => c • Z) hy).trans (one_smul ℝ Z))
  let RT : ASDAdjoint.CovariantTensor S.bundle 0 := fun y => w false y.val • R y
  let TT : ASDAdjoint.CovariantTensor S.bundle 0 := fun y => w true y.val • T y
  have hRT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel RT :=
    (KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth
      S (w false) (hw false) (hCover false) 0 R hR hROrb).1
  have hTT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel TT :=
    (KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth
      S (w true) (hw true) (hCover true) 0 T hT hOrb).1
  have hRTNear : ∀ᶠ y in 𝓝 q₀, RT y = originalActualAdjointTensorPullback S.bundle S.adjoint e f TT y := by
    filter_upwards [hRNear, hU.mem_nhds hq₀] with y hy hyU
    change w false y.val • R y = originalActualAdjointTensorPullback S.bundle S.adjoint e f TT y
    rw [hy, hValue y hyU]
    ext v
    simp [TT, originalActualAdjointTensorPullback, map_smul]
  have hNorm (L₀ L₁ : ASDAdjoint.CovariantTensor S.bundle 0)
      (hL₀ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel L₀)
      (hL₁ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel L₁)
      (hNear : ∀ᶠ y in 𝓝 q₀, L₀ y = originalActualAdjointTensorPullback S.bundle S.adjoint e f L₁ y) (j : ℕ) :=
    fun (h : f q₀ = q₁) =>
      native_end_weighted_jet_norm_eq_of_isometric_tests S e j z₀ z₁ hz₀ hz₁
        (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀)
        (by
          intro v u
          let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀
          exact (hMetric q₀ hq₀ v u).trans
            (congrArg (fun y : P => S.metricData.metric.tensor y (L v) (L u)) h))
        L₀ L₁ hL₀ hL₁ (by
          have hJet := (KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.actual_smooth_pullback_norms
            S hS e U hU hRegion a ha f hSource hf hInv hMetric
            (fun z ht hz => Subtype.ext (hLaw z ht hz)) L₁ L₀ hL₁ hL₀ q₀ hq₀ hNear).2 j
          intro v
          let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀
          have hAt :=
            congrArg (fun y : P => originalActualAdjointEndCoefficient S.bundle e y
              (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
                L₁ j y (fun i => L (v i)))) h
          have hTransport := hJet v
          simp only [AdjointHigherCovariantJets.smoothJetTensor_full_value] at hTransport
          exact hTransport.trans hAt)
  exact ⟨R, hR, hROrb, fun j =>
    ⟨hNorm R T hR hT hRNear j hImage, hNorm RT TT hRT hTT hRTNear j hImage⟩⟩

set_option maxHeartbeats 2200000 in
set_option linter.style.haveILetI false in
private theorem uniform_native_end_strip_core_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let W (T : ASDAdjoint.CovariantTensor S.bundle 0) (j : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
    let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m)
    let Am := fun e m => E e '' {z : UnitS3 × Completion.PositiveTime | z.2.val ∈ A m}
    let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))
    let step := fun t : ℝ => Real.smoothTransition (2 * (t - 3 / 2))
    let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) =>
      cut t ^ (p.val + 1) * (step (t - m) - step (t - (m + 1 : ℕ)))
    ∀ (region : Bool → Set P),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : E e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ w : Bool → Fin 2 → ℕ → M → ℝ,
        (∀ e p m, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w e p m)) →
        (∀ e p m (s : Completion.Surface disk),
          let C := (S.atlas.charts s).chart
          let U := ASDGeometry.uniformizingSource G ν C
          let lift := w e p m ∘ ASDGeometry.uniformizingMap G ν C
          ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
        (∀ e p m x, ‖w e p m x‖ ≤ 1) → (∀ e m, IsCompact (Am e m)) →
        (∀ e p m x, x ∉ Am e m → w e p m x = 0) →
        (∀ e p m (z : UnitS3 × Completion.PositiveTime), w e p m (E e z) = c p m z.2.val) →
        ∃ B > 0, ∀ e p m (T : ASDAdjoint.CovariantTensor S.bundle 0),
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
          ∀ (i : Fin (k + 1)) (q : P),
            ‖W (fun y => w e p m y.val • T y) i.val q‖ ≤
              B * ∑ j : Fin (k + 1), ‖W T j.val q‖ := by
  classical
  dsimp only
  intro region hOpen hRegion w hw hCover hBound hCompact hOutside hProfile
  let G := S.completion
  let P := ASDGeometry.Complement G
  let M := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  haveI : T2Space M := G.ambientT2
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  let Am (e : Bool) (m : ℕ) :=
    E e '' {z : UnitS3 × Completion.PositiveTime | z.2.val ∈ Icc ((3 / 2 : ℝ) + m) (3 + m)}
  let W (T : ASDAdjoint.CovariantTensor S.bundle 0) (j : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T j
  let I := Bool × Fin 2 × Fin 3
  let u (i : I) := w i.1 i.2.1 i.2.2.val
  let Q (i : I) := Am i.1 i.2.2.val
  obtain ⟨B, hB, hRef⟩ := compact_strip_family_core_bound S hS u Q
    (fun i => hw i.1 i.2.1 i.2.2.val) (fun i => hCover i.1 i.2.1 i.2.2.val)
    (fun i => hBound i.1 i.2.1 i.2.2.val) (fun i => hCompact i.1 i.2.2.val)
    (fun i => hOutside i.1 i.2.1 i.2.2.val) k
  refine ⟨B, hB, ?_⟩
  intro e p m T hT hOrb i q
  by_cases hm : m < 3
  · exact hRef (e, p, ⟨m, hm⟩) T hT hOrb i q
  have hm₂ : 2 ≤ m := by omega
  by_cases hq : q.val ∈ Am e m
  swap
  · have hZero := native_cutoff_product_jet_zero_off_closed_support
      S hS (Am e m) (hCompact e m).isClosed (w e p m) (hw e p m) (hCover e p m)
      (hOutside e p m) T hT hOrb q hq i.val
    have hZeroW : W (fun y => w e p m y.val • T y) i.val q = 0 := hZero
    change ‖W (fun y => w e p m y.val • T y) i.val q‖ ≤ B * ∑ j : Fin (k + 1), ‖W T j.val q‖
    rw [hZeroW, norm_zero]
    exact mul_nonneg hB.le (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  obtain ⟨z₁, hz₁t, hz₁q⟩ := hq
  have hz₁ : E e z₁ ∉ Set.range (Completion.surfaceMap disk) := by
    rw [hz₁q]
    exact q.property
  have hz₁lower : (3 / 2 : ℝ) + m ≤ z₁.2.val := hz₁t.1
  let a : ℝ := ((m - 2 : ℕ) : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  obtain ⟨z₀, hz₀, hz₀t, hz₀shift⟩ := end_strip_reference_point G e m hm₂ z₁ hz₁ hz₁lower
  let q₀ := ASDGeometry.endPoint G e z₀ hz₀
  have hq₀ : q₀ ∈ region e := (hRegion e q₀).mpr ⟨z₀, hz₀, hz₀t, rfl⟩
  let hExists := same_original_raw_end_smooth_tensor_time_pullback_supplies_all_native_jets
    S hS e (region e) (hOpen e) (hRegion e) z₀ hz₀ a ha
  let f := Classical.choose hExists
  have hF := Classical.choose_spec hExists
  have hLaw (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
      (hz : E e z ∉ Set.range (Completion.surfaceMap disk)) :
      (f (ASDGeometry.endPoint G e z hz)).val = E e (originalCylinderTimeShift a ha z) :=
    congrArg Subtype.val (hF.2.2.2.2.2.1 z ht hz)
  have hqF : f q₀ = ASDGeometry.endPoint G e z₁ hz₁ := by
    apply Subtype.ext
    change (f q₀).val = E e z₁
    rw [hLaw z₀ hz₀t hz₀, hz₀shift]
  have hq₁ : ASDGeometry.endPoint G e z₁ hz₁ = q := Subtype.ext hz₁q
  let wpair (b : Bool) := if b then w e p m else w e p 2
  have hSame (y : P) (hy : y ∈ region e) : wpair false y.val = wpair true (f y).val := by
    obtain ⟨z, hz, hzTime, rfl⟩ := (hRegion e y).mp hy
    change w e p 2 (E e z) = w e p m (f (ASDGeometry.endPoint G e z hz)).val
    rw [hLaw z hzTime hz]
    exact (deep_end_strip_cutoff_value_eq_its_reference e p (w e p) (hProfile e p) m hm₂
      z (originalCylinderTimeShift a ha z) rfl).symm
  obtain ⟨R, hR, hROrb, hJets⟩ :=
    translated_cutoff_and_input_have_same_native_jet_norms S hS e (region e)
      (hOpen e) (hRegion e) a ha f hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hLaw
      z₀ z₁ hz₀ hz₁ hq₀ hqF wpair
      (fun b => by cases b <;> first | exact hw e p 2 | exact hw e p m)
      (fun b => by cases b <;> first | exact hCover e p 2 | exact hCover e p m)
      hSame T hT hOrb
  have hHere := hRef (e, p, (2 : Fin 3)) R hR hROrb i q₀
  change ‖W (fun y => w e p 2 y.val • R y) i.val q₀‖ ≤
    B * ∑ j : Fin (k + 1), ‖W R j.val q₀‖ at hHere
  have hSum : (∑ j : Fin (k + 1), ‖W R j.val q₀‖) =
      ∑ j : Fin (k + 1), ‖W T j.val q‖ := by
    apply Finset.sum_congr rfl
    intro j _
    have hj : ‖W R j.val q₀‖ = ‖W T j.val (ASDGeometry.endPoint G e z₁ hz₁)‖ :=
      (hJets j.val).1
    exact hj.trans (congrArg (fun x : P => ‖W T j.val x‖) hq₁)
  have hp : ‖W (fun y => w e p 2 y.val • R y) i.val q₀‖ =
      ‖W (fun y => w e p m y.val • T y) i.val (ASDGeometry.endPoint G e z₁ hz₁)‖ :=
    (hJets i.val).2
  have hqNorm := congrArg (fun x : P => ‖W (fun y => w e p m y.val • T y) i.val x‖) hq₁
  exact (hp.trans hqNorm).symm.le.trans
    (hHere.trans_eq (congrArg (fun x : ℝ => B * x) hSum))

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.extend_native_cutoff_from_jet_bound from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in
private theorem native_product_jet_measurable_of_preferred_frames
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let g := S.metricData.metric
    let W (U : ASDAdjoint.CovariantTensor S.bundle 0) (i : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U i
    let ad := ASDAdjoint.AdjointModel
    let Adj := ASDAdjoint.Fiber S.bundle
    let Tan := TangentSpace (𝓡 4)
    let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ
      S.reference.val.val S.nativeAdjoint 0 k
    (∀ a : P, Measurable fun q : P =>
      Trivialization.continuousLinearMapAt ℝ (trivializationAt ad Adj q) q ∘SL
        Trivialization.symmL ℝ (trivializationAt ad Adj a) q) →
    (∀ a : P, Measurable fun q : P =>
      Trivialization.continuousLinearMapAt ℝ (trivializationAt (Model 4) Tan a) q ∘SL
        Trivialization.symmL ℝ (trivializationAt (Model 4) Tan q) q) →
    ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
      (∀ a : Completion.Surface disk,
        let C := (S.atlas.charts a).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
      (∀ x : M, ‖w x‖ ≤ 1) → ∀ B : ℝ, 0 ≤ B →
      (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0),
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 0 T →
        ∀ (i : Fin (k + 1)) (q : P), ‖W (fun y => w y.val • T y) i.val q‖ ≤
          B * ∑ j : Fin (k + 1), ‖W T j.val q‖) →
      ∀ (a : Core) (i : Fin (k + 1)),
        AEStronglyMeasurable (W (fun q => w q.val • a.val.val q) i.val) μ := by
  dsimp only
  intro hAdj hTan w hw hCover hBound B hB hLe a i
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let μ := S.measure
  let X := AdjointCoreSubspace.sobolevSubmodule S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint 0 k
  have hX := AdjointCoreSubspace.sobolevSubmodule_carrier S.bundle S.adjoint S.atlas
    S.metricData.metric μ S.reference.val.val S.nativeAdjoint 0 k
  obtain ⟨_, hM⟩ := KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.extend_native_cutoff_from_jet_bound
    S hS hAdj hTan w hw hCover hBound k B hB hLe X hX
  let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    μ S.reference.val.val S.nativeAdjoint 0 k
  have hx : j a ∈ (X : Set (ASDDomains.JetSpace μ 0 k)) := by
    rw [hX]
    exact subset_closure ⟨a, rfl⟩
  obtain ⟨⟨b, hValue, _⟩, _⟩ := hM a ⟨j a, hx⟩ rfl
  rw [← hValue]
  exact (b.val.property.2 i).aestronglyMeasurable

set_option maxHeartbeats 2500000 in
set_option linter.style.haveILetI false in
theorem the_actual_end_strip_cutoffs_give_uniform_supported_native_multipliers_at_every_order :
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
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Time := Completion.PositiveTime;
  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
  let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
  let Am := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ A m};
  let Bm := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ B m};
  let height := actualCompletedHeight disk;
  let tr := Real.smoothTransition;
  let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
  let residual := fun t : ℝ => Real.cos ((Real.pi / 2) * tr (t - 2));
  let step := fun t : ℝ => tr (2 * (t - 3 / 2));
  let b := fun (m : ℕ) (t : ℝ) => step (t-m) - step (t-(m+1 : ℕ));
  let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val+1) * b m t;
  S.GeometryConditions →
  ∀ region : Bool → Set P,
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Time)
        (hz : E e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e, ∃ z : UnitS3 × Time, E e z ∉ Set.range (Completion.surfaceMap disk)) →
    (∀ a : P, Measurable fun q : P =>
      Trivialization.continuousLinearMapAt ℝ
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q) q ∘SL
        Trivialization.symmL ℝ
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a) q) →
    (∀ a : P, Measurable fun q : P =>
      Trivialization.continuousLinearMapAt ℝ
          (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
        Trivialization.symmL ℝ
          (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  (∀ e m, IsCompact (Am e m) ∧ IsOpen (Bm e m) ∧ Am e m ⊆ Bm e m) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ) (localCut : Bool → Fin 2 → ℕ → M → ℝ),
    (∀ e, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e (z : UnitS3 × Time), endWeight e (E e z) = cut z.2.val ∧
      endWeight (!e) (E e z) = 0 ∧ bodyWeight (E e z) = residual z.2.val) ∧
    (∀ x ∉ Set.range (E false) ∪ Set.range (E true), bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ e p m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (localCut e p m) ∧
      HasCompactSupport (localCut e p m) ∧ tsupport (localCut e p m) ⊆ Am e m ∧
      (∀ x : M, 0 ≤ localCut e p m x ∧ localCut e p m x ≤ 1) ∧
      (∀ z : UnitS3 × Time, localCut e p m (E e z) = c p m z.2.val) ∧
      (∀ x ∉ Am e m, localCut e p m x = 0)) ∧
    (∀ e p x, HasSum (fun m : ℕ => localCut e p m x) (endWeight e x ^ (p.val+1))) ∧
    (∀ x : M, bodyWeight x ^ 2 +
      (∑' m, localCut false (1 : Fin 2) m x) + (∑' m, localCut true (1 : Fin 2) m x) = 1) ∧
    let μ := S.measure;
    ∀ k : ℕ,
      let Jet := ASDDomains.JetSpace μ 0 k;
      let Native := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference.val.val S.nativeAdjoint 0 k;
      ∀ X : Submodule ℝ Jet, (X : Set Jet) = Native →
        ∃ (D : ℝ) (Cut : Bool → Fin 2 → ℕ → X →L[ℝ] X),
          0 < D ∧
          ∀ e p m,
            ‖Cut e p m‖ ≤ D ∧
            ∀ x : X,
              (fun q : P => (Cut e p m x).val.ofLp 0 q) =ᵐ[μ]
                (fun q : P => localCut e p m q.val • x.val.ofLp 0 q) ∧
              (∀ j : Fin (k+1), ∀ᵐ q ∂μ,
                q.val ∉ Am e m → (Cut e p m x).val.ofLp j q = 0) ∧
              ‖Cut e p m x‖ ^ 2 ≤ D ^ 2 *
                ∑ j : Fin (k+1), ∫ q in {q : P | q.val ∈ Am e m},
                  ‖x.val.ofLp j q‖ ^ 2 ∂μ := by
  classical
  intro K disk ν omega S
  dsimp only
  intro hS region hOpen hRegion _hNonempty hAdj hTan
  let G := S.completion
  let P := ASDGeometry.Complement G
  let M := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : T2Space M := G.ambientT2
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  letI : MeasurableSpace P := borel P
  haveI : BorelSpace P := ⟨rfl⟩
  have hValCont : Continuous (fun q : P => q.val) := continuous_subtype_val
  have hVal : Measurable (fun q : P => q.val) := hValCont.measurable
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m)
  let Am := fun e m => E e '' {z : UnitS3 × Completion.PositiveTime | z.2.val ∈ A m}
  have hParent := KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets.the_same_original_end_strip_cutoffs_have_supported_uniform_full_axis_covariant_jets S hS
  refine ⟨hParent.1, ?_⟩
  let endWeight := Classical.choose hParent.2
  have hEnd := Classical.choose_spec hParent.2
  let bodyWeight := Classical.choose hEnd
  have hBody := Classical.choose_spec hEnd
  let localCut := Classical.choose hBody
  have h := Classical.choose_spec hBody
  refine ⟨endWeight, bodyWeight, localCut, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_⟩
  intro k X hX
  have hAxis := (Classical.choose_spec h.2.2.2.2.2.2.2.2).2
  have hCut (e : Bool) (p : Fin 2) (m : ℕ) := h.2.2.2.2.2.1 e p m
  have hSmooth (e : Bool) (p : Fin 2) (m : ℕ) := (hCut e p m).1
  have hCover (e : Bool) (p : Fin 2) (m : ℕ) (s : Completion.Surface disk) :=
    let hp := (Classical.choose_spec (hAxis s e)).2 p m
    And.intro hp.1 hp.2.1
  have hBound (e : Bool) (p : Fin 2) (m : ℕ) (x : M) : ‖localCut e p m x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg ((hCut e p m).2.2.2.1 x).1]
    exact ((hCut e p m).2.2.2.1 x).2
  have hOutside (e : Bool) (p : Fin 2) (m : ℕ) := (hCut e p m).2.2.2.2.2
  have hProfile (e : Bool) (p : Fin 2) (m : ℕ) := (hCut e p m).2.2.2.2.1
  obtain ⟨B, hB, hJet⟩ := uniform_native_end_strip_core_bound S hS k region hOpen hRegion
    localCut hSmooth hCover hBound (fun e m => (hParent.1 e m).1) hOutside hProfile
  have hUse (e : Bool) (p : Fin 2) (m : ℕ) :=
    native_strip_multiplier_of_supported_pointwise_bound S hS k
      {q : P | q.val ∈ Am e m} ((hParent.1 e m).1.isClosed.measurableSet.preimage hVal)
      (localCut e p m) (hSmooth e p m) (hCover e p m) (fun q => hBound e p m q.val)
      B hB.le
      (native_product_jet_measurable_of_preferred_frames S hS k hAdj hTan
        (localCut e p m) (hSmooth e p m) (hCover e p m) (hBound e p m)
        B hB.le (hJet e p m))
      (fun a i q hq => native_cutoff_product_jet_zero_off_closed_support S hS
        (Am e m) (hParent.1 e m).1.isClosed (localCut e p m) (hSmooth e p m)
        (hCover e p m) (hOutside e p m) a.val.val a.val.property.1 a.property q hq i.val)
      (fun a i q => hJet e p m a.val.val a.val.property.1 a.property i q) X hX
  choose Cut hCutSpec using hUse
  refine ⟨((k + 1 : ℕ) : ℝ) * B, Cut, ?_, hCutSpec⟩
  exact mul_pos (by exact_mod_cast Nat.succ_pos k) hB

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
