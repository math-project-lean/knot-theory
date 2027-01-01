import KnotHolonomy.ContractRevision20261030.ActualBoundaryOrdinaryGraphCompact
import KnotHolonomy.ContractRevision20261030.ActualBoundaryNormalGraphCompact
import KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint

/-! Compactness of the ORIGINAL maximal graph value projection.
Actual ordinary and full-normal compact restrictions cover the SAME
compact ambient chi-band.  The SAME physical coefficient vanishes outside
that band; the exact suspension norm then transfers compactness to the
original graph first projection.  No graph compactness, gap, new Sobolev
membership, or abstract local compactness premise is added.
SOURCE ONLY until all actual imports and this module have matching
kernel-on verification receipts. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphCompact
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev CovariantWeakSobolev TensorReconstruction ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualSignedEndSupportZero ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261030
open ActualAmbientEndTail ActualBoundaryNativeSelfAdjoint
open ActualBoundarySuspensionL2Map ActualBoundaryLocalGraphRellich ActualBoundaryGraphRestriction
open ActualBoundaryOrdinaryGraphCompact ActualBoundaryNormalGraphCompact

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem exists_actualBoundaryGraph_compact_ambient_neighborhood
    (p : Completion.Ambient disk) (hp : p ∈ actualAmbientEndTail S.completion side) :
    ∃ V : Set (Completion.Ambient disk), IsOpen V ∧ p ∈ V ∧
      ∀ (chi chiTime : ℝ → ℝ) (hdchi : ∀ t, HasDerivAt chi (chiTime t) t)
        (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
        (hschi : tsupport chi ⊆ Ioi (1 : ℝ)),
        IsCompactOperator (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi
          (continuous_iff_continuousAt.mpr (fun t => (hdchi t).continuousAt)) hcchi hschi
          (Subtype.val ⁻¹' V)) := by
  by_cases haxis : p ∈ range (Completion.surfaceMap disk)
  · obtain ⟨s,rfl⟩ := haxis
    exact exists_actualBoundaryGraph_compact_normal_neighborhood S hS circle0 side anchor s
  · let q : ASDGeometry.Complement S.completion := ⟨p,haxis⟩
    exact exists_actualBoundaryGraph_compact_ordinary_neighborhood S hS circle0 side anchor q
      ((mem_actualAmbientEndTail_iff S side q).mp hp)

include hS in
theorem actualBoundarySuspensionL2Coefficient_zero_outside_band
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (C : Set (Completion.Ambient disk))
    (hC : ∀ p : NativeEndProduct K side, p.2.val ∈ tsupport chi →
      (nativeProductEndPoint S.completion side p).val ∈ C)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ C) :
    actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hA : actualSignedBoundarySuspension S (if side then 1 else -1)
      circle0 side anchor u chi q = 0 := by
    by_cases ht : q ∈ actualPhysicalTailSet S side
    · obtain ⟨p,hp,rfl⟩ := ht
      exact actualSignedBoundarySuspension_zero_atPoint S hS (if side then 1 else -1)
        circle0 side anchor u chi p hp (fun hh => hq (hC p hh))
    · simp only [actualSignedBoundarySuspension,actualEndTailZeroExtension,if_neg ht]
  have he : actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi q =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (0 : CovariantTensor S.bundle 1) q := by
    simp only [actualBoundarySuspensionL2Coefficient,
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,
      KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates.normalizedTensorCoefficient,hA,Pi.zero_apply]
  rw [he,weightedTensor_zero]
  rfl

/-- The same actual suspension map of the original graph is compact.
Every local compact map is supplied from actual ordinary/full-normal H1. -/
theorem actualBoundaryGraphSuspensionMap_isCompact
    (chi chiTime : ℝ → ℝ) (hdchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (hschi : tsupport chi ⊆ Ioi (1 : ℝ)) :
    IsCompactOperator (actualBoundaryGraphSuspensionMap S hS circle0 side anchor chi
      (continuous_iff_continuousAt.mpr (fun t => (hdchi t).continuousAt)) hcchi hschi) := by
  classical
  letI := S.completion.ambientT2
  let hchi : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hdchi t).continuousAt)
  obtain ⟨C,hC,hcontain,hCtail,_⟩ :=
    exists_actualCompactCutoffAmbientEndBand S side chi hcchi hschi
  choose V hVo hVp hVc using (fun p : C =>
    exists_actualBoundaryGraph_compact_ambient_neighborhood S hS circle0 side anchor p.val
      (hCtail p.property))
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover V hVo (by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hVp ⟨p,hp⟩⟩)
  let W (i : t) : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' V i.val
  have hW (i : t) : MeasurableSet (W i) := by
    have ho : IsOpen (W i) := (hVo i.val).preimage
      (continuous_subtype_val : Continuous (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk))
    exact ho.measurableSet
  let U : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' C
  have hUc : IsClosed U := hC.isClosed.preimage continuous_subtype_val
  have hUm : MeasurableSet U := hUc.measurableSet
  have hcover : U ⊆ ⋃ i : t, W i := by
    intro q hq
    obtain ⟨p,hpt,hp⟩ := Set.mem_iUnion₂.mp (ht hq)
    exact Set.mem_iUnion.mpr ⟨⟨p,hpt⟩,hp⟩
  have hcompact := actualBoundaryGraphSuspensionRestrict_finite_cover_isCompact
    S hS circle0 side anchor chi hchi hcchi hschi U hUm W hW hcover
    (fun i => hVc i.val chi chiTime hdchi hchiTime hcchi hschi)
  apply isCompactOperator_of_norm_le_compact
    (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi hchi hcchi hschi U)
    _ hcompact 1 zero_le_one
  intro x
  let f := actualBoundarySuspensionL2Coefficient S circle0 side anchor x.val.1 chi
  have hfi : U.indicator f = f := by
    funext q
    by_cases hq : q ∈ U
    · exact Set.indicator_of_mem hq f
    · rw [Set.indicator_of_notMem hq]
      exact (actualBoundarySuspensionL2Coefficient_zero_outside_band S hS circle0 side anchor
        x.val.1 chi C hcontain q hq).symm
  rw [one_mul,Lp.norm_def,eLpNorm_congr_ae
    (actualBoundaryGraphSuspensionMap_ae S hS circle0 side anchor chi hchi hcchi hschi x),
    actualBoundaryGraphSuspensionRestrict_norm]
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict hUm,hfi]

/-- Compactness of the exact original maximal graph first projection.
The auxiliary time bump has positive square integral and is constructed
internally, so it imposes no additional assumption on the original data. -/
theorem actualBoundaryMaximalValueMap_isCompact :
    IsCompactOperator (actualBoundaryMaximalValueMap S hS circle0 side) := by
  let b : ContDiffBump (3 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let chi : ℝ → ℝ := b
  have hs : ContDiff ℝ ∞ chi := b.contDiff
  have hc : HasCompactSupport chi := b.hasCompactSupport
  have hd : ∀ t, HasDerivAt chi (deriv chi t) t :=
    fun t => (hs.differentiable (by simp) t).hasDerivAt
  have ht : Continuous (deriv chi) := hs.continuous_deriv (by simp)
  have hschi : tsupport chi ⊆ Ioi (1 : ℝ) := by
    intro t h
    change t ∈ tsupport b at h
    rw [ContDiffBump.tsupport_eq,Metric.mem_closedBall,Real.dist_eq] at h
    change |t-3| ≤ 1 at h
    have hh := (abs_le.mp h).1
    change 1 < t
    linarith
  have hcenter : chi 3 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hpositive : 0 < ∫ t, chi t ^ 2 := by
    have hcsq : HasCompactSupport (fun t => chi t ^ 2) :=
      hc.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
    apply (hs.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hcsq (fun t => sq_nonneg (chi t)) (x := 3)
    change chi 3 ^ 2 ≠ 0
    rw [hcenter]
    norm_num
  let anchor := actualBoundaryGreenAnchor S side
  let hchi : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  let L := actualBoundaryGraphSuspensionMap S hS circle0 side anchor chi hchi hc hschi
  have hLc : IsCompactOperator L :=
    actualBoundaryGraphSuspensionMap_isCompact S hS circle0 side anchor chi (deriv chi) hd ht hc hschi
  let a := Real.sqrt (∫ t, chi t ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr hpositive
  apply isCompactOperator_of_norm_le_compact L _ hLc a⁻¹ (inv_nonneg.mpr ha.le)
  intro x
  have hn : ‖L x‖ = a * ‖x.val.1‖ :=
    actualBoundarySuspensionL2Map_norm S hS circle0 side anchor chi hchi hc hschi x.val.1
  change ‖x.val.1‖ ≤ a⁻¹ * ‖L x‖
  rw [hn,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]

#print axioms actualBoundaryGraphSuspensionMap_isCompact
#print axioms actualBoundaryMaximalValueMap_isCompact
end KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphCompact
end
