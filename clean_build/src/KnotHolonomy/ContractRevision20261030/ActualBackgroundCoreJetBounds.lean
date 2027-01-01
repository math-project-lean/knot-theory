import KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
import KnotHolonomy.ContractRevision20261021.CoreJetNormBounds
import KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails

/-!
SOURCE ONLY, not kernel checked in this session.

Only the two coefficient inputs needed for compactness of the original
background bracket are considered: bounded actual smooth-core jets on an
AMBIENT compact set, and vanishing finite L2/L4 norms on the original
attached-time tails. The compact set may meet the deleted surface.

No compact support of the original core is asserted. No new decay rate,
weight, weak-domain identification, first Fredholm result, or numerical
index statement is assumed or concluded.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualBackgroundCoreJetBounds
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
open KnotHolonomy.ContractRevision20261020.NativeAmbientScalarIntegration
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldTensorCompactEnergy
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
open KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4
open KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
/-- The already proved true local orbifold energy bounds are made uniform
on a fixed compact AMBIENT set. The punctured complement is not used as a
compact set. -/
theorem actualOrbifoldTensor_ambientCompact_norm_bound {p : ℕ}
    (T : ASDAdjoint.CovariantTensor S.bundle p)
    (hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion,
        q.val ∈ C →
        ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q‖ ≤ B := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hT
  have hlocal := actualOrbifoldTensorScalarEnergy_locallyBoundedAlongComplement S hS T hOrb hT
  choose V B hVo hpV hbound using fun p : C => hlocal p.val
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover V hVo (by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpV ⟨p,hp⟩⟩)
  let D : ℝ := ∑ p ∈ t, max 0 (B p)
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨D+1,by linarith,?_⟩
  intro q hq
  obtain ⟨p,hpt,hqp⟩ := mem_iUnion₂.mp (ht hq)
  have hpD : B p ≤ D := (le_max_right 0 (B p)).trans
    (Finset.single_le_sum (fun i _ => le_max_left 0 (B i)) hpt)
  have hsq := (hbound p q hqp).trans hpD
  change ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q‖^2 ≤ D at hsq
  nlinarith [sq_nonneg
    (‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q‖-1),
    norm_nonneg (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T q)]

include hS in
/-- Every coefficient jet of ONE original rank-one smooth core is bounded
on the same ambient compact set. The bound may depend on this fixed core;
uniformity over all cores is neither needed nor asserted. -/
theorem actualBackgroundCore_allJet_ambientCompact_bound (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : Fin (k+1),
      ∀ q : ASDGeometry.Complement S.completion, q.val ∈ C →
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) a.val.val j.val q‖ ≤ B := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hjet (j : Fin (k+1)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ q : ASDGeometry.Complement S.completion, q.val ∈ C →
        ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) a.val.val j.val q‖ ≤ B := by
    let T := nativeSmoothTensorJet ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      a.val.val a.val.property.1 j.val
    have hOrb := originalSmoothTensorJet_orbifold S hS 1
      a.val.val a.val.property.1 a.property j.val
    obtain ⟨B,hB,hbound⟩ := actualOrbifoldTensor_ambientCompact_norm_bound
      S hS T.val hOrb C hC T.property
    have heq := KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      a.val.val a.val.property.1 (fun _ => 1) j.val
    refine ⟨B,hB,?_⟩
    intro q hq
    rw [← congrFun heq q]
    exact hbound q hq
  choose B hB hbound using hjet
  refine ⟨∑ j, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro j q hq
  exact (hbound j q hq).trans
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ j))

/-- Only finite positive integer exponents are used below (2 and 4).
The sets are the literal original attached-time tails. -/
theorem actualAttachedTail_finiteLp_tendsto_zero
    {Y : Type*} [NormedAddCommGroup Y] (p : ℕ) (hp : 0 < p)
    (f : ASDGeometry.Complement S.completion → Y) (hf : MemLp f p S.measure) :
    Tendsto (fun n : ℕ => eLpNorm f p (S.measure.restrict (actualConfigurationTail S n)))
      atTop (𝓝 0) := by
  have ht : Continuous (fun q : ASDGeometry.Complement S.completion =>
      actualAttachedTime d q.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  have hm : ∀ n, MeasurableSet (actualConfigurationTail S n) :=
    fun n => ht.borel_measurable measurableSet_Ioi
  have hanti : Antitone (actualConfigurationTail S) := by
    intro n m hnm q hq
    exact lt_of_le_of_lt (show (n : ℝ) ≤ m by exact_mod_cast hnm) hq
  have hempty : (⋂ n : ℕ, actualConfigurationTail S n) = ∅ := by
    ext q
    simp only [mem_iInter,actualConfigurationTail,mem_setOf_eq,mem_empty_iff_false,iff_false]
    intro hq
    obtain ⟨n,hn⟩ := exists_nat_gt (actualAttachedTime d q.val)
    exact (not_lt_of_ge hn.le) (hq n)
  have hi : Integrable (fun q => ‖f q‖^p) S.measure := hf.integrable_norm_pow hp.ne'
  have hh := tendsto_setIntegral_of_antitone hm hanti
    (show ∃ n : ℕ, IntegrableOn (fun q => ‖f q‖^p) (actualConfigurationTail S n) S.measure
      from ⟨0,hi.integrableOn⟩)
  have hz : Tendsto (fun n => ∫ q in actualConfigurationTail S n, ‖f q‖^p ∂S.measure)
      atTop (𝓝 0) := by simpa only [hempty,setIntegral_empty] using hh
  have hr := hz.rpow_const_nhds_zero (inv_pos.mpr (show 0 < (p : ℝ) by exact_mod_cast hp))
  have he := (ENNReal.continuous_ofReal.tendsto 0).comp hr
  have heq (n : ℕ) : eLpNorm f p (S.measure.restrict (actualConfigurationTail S n)) =
      ENNReal.ofReal ((∫ q in actualConfigurationTail S n, ‖f q‖^p ∂S.measure) ^ (p : ℝ)⁻¹) := by
    simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,one_div] using
      (hf.restrict (actualConfigurationTail S n)).eLpNorm_eq_integral_rpow_norm
        (by exact_mod_cast hp.ne') (by simp)
  simpa only [Function.comp_def,ENNReal.ofReal_zero,← heq] using he

/-- The terminal coefficient derivative uses only its original L2 tail. -/
theorem actualBackgroundCore_jet_tail_L2 (k : ℕ)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) (j : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    Tendsto (fun n : ℕ => eLpNorm
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a.val.val j.val) 2 (S.measure.restrict (actualConfigurationTail S n)))
      atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact actualAttachedTail_finiteLp_tendsto_zero S 2 (by norm_num) _ (a.val.property.2 j)

include hS in
/-- Every lower coefficient derivative has the already admitted original
L4 norm, whose actual tail tends to zero. No derivative rate is required. -/
theorem actualBackgroundCore_jet_tail_L4 (k j : ℕ) (hj : j < k)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    Tendsto (fun n : ℕ => eLpNorm
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) a.val.val j) 4 (S.measure.restrict (actualConfigurationTail S n)))
      atTop (𝓝 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact actualAttachedTail_finiteLp_tendsto_zero S 4 (by norm_num) _
    (originalCoreJet_global_memLp_four S hS 1 k j hj a)

#print axioms actualOrbifoldTensor_ambientCompact_norm_bound
#print axioms actualBackgroundCore_allJet_ambientCompact_bound
#print axioms actualAttachedTail_finiteLp_tendsto_zero
#print axioms actualBackgroundCore_jet_tail_L2
#print axioms actualBackgroundCore_jet_tail_L4
end KnotHolonomy.ContractRevision20261030.ActualBackgroundCoreJetBounds
end
