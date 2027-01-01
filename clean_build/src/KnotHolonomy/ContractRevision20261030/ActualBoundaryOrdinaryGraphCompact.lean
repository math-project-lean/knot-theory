import KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphRestriction

/-! Actual ordinary physical compactness on the ORIGINAL maximal graph.
The local scalar compact maps are the SAME original suspension readouts;
the original reverse chart/metric-volume bounds control the physical L2
restriction.  The actual neighborhood is chosen before temporal cutoffs.
SOURCE ONLY until a matching kernel-on verification receipt is available. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryOrdinaryGraphCompact
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeCovariantCalculus NativeMetricVolume NativeRellich
open KnotHolonomy.ContractRevision20261021
open CovariantSobolev CovariantWeakSobolev ReverseChartLp
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalCoverTensorRellich ActualSupportedEndSuspension ActualRoughEndNormalL2
open ActualEndSignedL2Readback ActualPhysicalJetRestriction ActualOrdinaryPatchRellich
open KnotHolonomy.ContractRevision20261030
open ActualBoundarySuspensionL2Map ActualBoundaryLocalGraphRellich ActualBoundaryGraphRestriction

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

include hS in
theorem actualBoundaryOrdinaryCoefficient_memLp
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (q : ASDGeometry.Complement S.completion)
    (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    MemLp (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
      q index out) 2 (volume.restrict C) := by
  have hsign : (if side then (1 : ℝ) else -1) * (if side then 1 else -1) = 1 := by
    cases side <;> norm_num
  obtain ⟨hu,hL2⟩ := actualSignedBoundaryInput_measurable_memLp S hS
    (if side then 1 else -1) hsign side u chi hchi hcchi
  exact actualRoughEnd_chartCoefficient_locallyL2 S hS circle0 side anchor _ hu hL2
    q index out C hC hCU

include hS in
theorem actualBoundaryOrdinary_physical_L2_bound
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (q : ASDGeometry.Complement S.completion)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      eLpNorm (actualBoundarySuspensionL2Coefficient S circle0 side anchor u chi) 2
        (S.measure.restrict ((extChartAt (𝓡 4) q).symm '' C)) ≤
        B * ∑ index : Fin 1 → Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
          eLpNorm (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
            (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
            q index out) 2 (volume.restrict C) := by
  have hCt : C ⊆ (extChartAt (𝓡 4) q).target := fun _ hz => (hCU hz).1
  obtain ⟨LR,hLR,hreverse⟩ := actualAdjointWeightedTensor_eLpNorm_chart_reverse_bound
    S.bundle S.adjoint S.metricData.metric ASDDomains.coefficientBasis q 1 C hC hCU
  obtain ⟨LM,hLM,hmeasure⟩ := actualCompactChart_eLpNorm_native_restrict_bound
    S.completion S.metricData.metric S.measure hS.volume q C hC hCt 2
    (B := ActualBoundaryCoefficient)
  refine ⟨LM*LR,ENNReal.mul_ne_top hLM hLR,?_⟩
  intro u
  have hvm := (actualBoundarySuspensionL2Coefficient_memLp S hS circle0 side anchor u chi hchi hcchi).aestronglyMeasurable
  have hm := actualCompactChart_pullback_aestronglyMeasurable S.completion S.metricData.metric
    S.measure hS.volume q C hC hCt _ hvm
  have hr := hreverse
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
    2 (by norm_num) hm
    (fun index out => (actualBoundaryOrdinaryCoefficient_memLp S hS circle0 side anchor
      chi hchi hcchi q index out C hC hCU u).aestronglyMeasurable)
  have hu := hmeasure _ hvm
  rw [actualInverseChart_image_restrict_eq S.completion S.measure q C hCt] at hu
  exact (hu.trans (_root_.mul_le_mul_right hr LM)).trans_eq (mul_assoc _ _ _).symm

theorem actualBoundaryGraph_ordinaryChart_isCompact
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (hschi : tsupport chi ⊆ Ioi (1 : ℝ))
    (q : ASDGeometry.Complement S.completion)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hlocal : ∀ i : CoverTensorIndex 1,
      ∃ L : ActualBoundaryMaximalGraph S hS circle0 side →L[ℝ]
          Lp ℂ 2 (nativeCompactSubsetVolume C), IsCompactOperator L ∧
        ∀ x, (L x : C → ℂ) =ᵐ[nativeCompactSubsetVolume C] (fun z =>
          (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
            (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
            q i.1 i.2 z.val : ℂ))) :
    IsCompactOperator (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor
      chi hchi hcchi hschi ((extChartAt (𝓡 4) q).symm '' C)) := by
  classical
  choose L hLc hLa using hlocal
  let D := ContinuousLinearMap.pi L
  have hDc : IsCompactOperator D := isCompactOperator_finite_pi L hLc
  obtain ⟨B,hB,hbound⟩ := actualBoundaryOrdinary_physical_L2_bound S hS circle0 side anchor
    chi hchi hcchi q C hC hCU
  apply isCompactOperator_of_norm_le_compact D _ hDc
    (B.toReal * Fintype.card (CoverTensorIndex 1)) (by positivity)
  intro x
  let F (i : CoverTensorIndex 1) := tensorCoefficient AdjointModel ASDDomains.coefficientBasis
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor x.val.1 chi)
    q i.1 i.2
  have hFm (i : CoverTensorIndex 1) : MemLp (F i) 2 (volume.restrict C) :=
    actualBoundaryOrdinaryCoefficient_memLp S hS circle0 side anchor
      chi hchi hcchi q i.1 i.2 C hC hCU x.val.1
  have hLn (i : CoverTensorIndex 1) : ‖L i x‖ =
      (eLpNorm (F i) 2 (volume.restrict C)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hLa i x)]
    have hmc : MemLp (fun z => (F i z : ℂ)) 2 (volume.restrict C) := (hFm i).ofReal
    have hp := eLpNorm_comp_measurePreserving (p := 2) hmc.aestronglyMeasurable
      (nativeSubsetVolumePreserving C hC.measurableSet)
    have he : eLpNorm (fun z => (F i z : ℂ)) 2 (volume.restrict C) =
        eLpNorm (F i) 2 (volume.restrict C) :=
      eLpNorm_congr_norm_ae hmc.aestronglyMeasurable (hFm i).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => Complex.norm_real _))
    exact congrArg ENNReal.toReal (hp.trans he)
  have hcoef (i : CoverTensorIndex 1) : eLpNorm (F i) 2 (volume.restrict C) ≤ ‖D x‖ₑ := by
    rw [←ENNReal.ofReal_toReal (hFm i).ne,←hLn i,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (D x) i)
  have hsum : (∑ index : Fin 1 → Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      eLpNorm (F (index,out)) 2 (volume.restrict C)) ≤
      (Fintype.card (CoverTensorIndex 1) : ℝ≥0∞) * ‖D x‖ₑ := by
    calc
      _ ≤ ∑ _index : Fin 1 → Fin 4,
          ∑ _out : Fin ASDDomains.coefficientDimension, ‖D x‖ₑ :=
        Finset.sum_le_sum (fun index _ => Finset.sum_le_sum (fun out _ => hcoef (index,out)))
      _ = _ := by simp [CoverTensorIndex,Fintype.card_prod,mul_assoc]
  have hg := (hbound x.val.1).trans (_root_.mul_le_mul_right hsum B)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hB
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top)) hg
  rw [actualBoundaryGraphSuspensionRestrict_norm]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,toReal_enorm,mul_assoc] using hr

/-- Geometry first: the physical ordinary neighborhood is fixed before
any allowed time cutoff and before every element of the original graph. -/
theorem exists_actualBoundaryGraph_compact_ordinary_neighborhood
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ V : Set (Completion.Ambient disk), IsOpen V ∧ q.val ∈ V ∧
      ∀ (chi chiTime : ℝ → ℝ) (hdchi : ∀ t, HasDerivAt chi (chiTime t) t)
        (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
        (hschi : tsupport chi ⊆ Ioi (1 : ℝ)),
        IsCompactOperator (actualBoundaryGraphSuspensionRestrict S hS circle0 side anchor chi
          (continuous_iff_continuousAt.mpr (fun t => (hdchi t).continuousAt)) hcchi hschi
          (Subtype.val ⁻¹' V)) := by
  obtain ⟨Q,hQ,hqQ,hQU,hgain⟩ :=
    exists_actualBoundaryOrdinaryGraph_localRellich S hS circle0 side anchor q hqtail
  obtain ⟨C,hC,hqC,hCQ⟩ := exists_compact_subset hQ hqQ
  let e := extChartAt (𝓡 4) q
  let W := e.source ∩ e ⁻¹' interior C
  have hW : IsOpen W := (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_interior
  have hqW : q ∈ W := ⟨mem_extChartAt_source q,hqC⟩
  have hWC : W ⊆ e.symm '' C := by
    intro x hx
    exact ⟨e x,interior_subset hx.2,e.left_inv hx.1⟩
  let V := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) '' W
  have hV : IsOpen V := S.completion.complementOpen.isOpen.isOpenMap_subtype_val W hW
  have hpre : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) ⁻¹' V = W :=
    Subtype.val_injective.preimage_image W
  refine ⟨V,hV,⟨q,hqW,rfl⟩,?_⟩
  intro chi chiTime hdchi hchiTime hcchi hschi
  rw [hpre]
  apply actualBoundaryGraphSuspensionRestrict_isCompact_mono S hS circle0 side anchor
    chi _ hcchi hschi W _ hWC
  apply actualBoundaryGraph_ordinaryChart_isCompact S hS circle0 side anchor
    chi _ hcchi hschi q C hC (hCQ.trans hQU)
  intro i
  exact hgain chi chiTime hdchi hchiTime hcchi hschi i.1 i.2 C hC hCQ

#print axioms actualBoundaryOrdinary_physical_L2_bound
#print axioms exists_actualBoundaryGraph_compact_ordinary_neighborhood
end KnotHolonomy.ContractRevision20261030.ActualBoundaryOrdinaryGraphCompact
end
