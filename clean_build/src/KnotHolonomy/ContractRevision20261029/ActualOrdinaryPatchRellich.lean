import KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
import KnotHolonomy.ContractRevision20261029.ActualCanonicalChartRellich
import KnotHolonomy.ContractRevision20261021.ReverseChartLp
import KnotHolonomy.ContractRevision20261020.NativeCompactChartPullbackMeasurable

/-! Original physical-jet Rellich on actual ordinary neighborhoods.
The original metric coefficients and measure are retained. The finite
family of proved scalar compact maps controls the physical restriction
by the original reverse chart/volume inequalities. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.ContractRevision20261020.NativeRellich
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ReverseChartLp
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverTensorRellich
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartRellich
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction

theorem isCompactOperator_finite_pi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (L : ∀ i, E →L[ℝ] F i) (hL : ∀ i, IsCompactOperator (L i)) :
    IsCompactOperator (ContinuousLinearMap.pi L) := by
  choose C hC hcontain using (fun i => (hL i).image_closedBall_subset_compact
    (f := (L i).toLinearMap) 1)
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (ContinuousLinearMap.pi L).toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨Set.pi univ C,isCompact_univ_pi hC,?_⟩
  rintro _ ⟨v,hv,rfl⟩ i hi
  exact hcontain i ⟨v,hv,rfl⟩

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

include hS

theorem actualCanonicalChart_physical_L2_bound
    (q : ASDGeometry.Complement S.completion) (degree k : ℕ) (j : Fin (k+1))
    (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber S.bundle) q) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ v : ActualSobolev S degree k,
      eLpNorm (v.val j) 2 (S.measure.restrict ((extChartAt (𝓡 4) q).symm '' C)) ≤
        B * ∑ index : Fin (tensorRank degree j.val) → Fin 4,
          ∑ out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension,
            eLpNorm (actualCanonicalChartScalar S hS q degree k j index out v) 2 (volume.restrict C) := by
  have hCt : C ⊆ (extChartAt (𝓡 4) q).target := fun _ hz => (hCU hz).1
  obtain ⟨LR,hLR,hreverse⟩ := actualAdjointWeightedTensor_eLpNorm_chart_reverse_bound
    S.bundle S.adjoint S.metricData.metric
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q
    (tensorRank degree j.val) C hC hCU
  obtain ⟨LM,hLM,hmeasure⟩ := actualCompactChart_eLpNorm_native_restrict_bound
    S.completion S.metricData.metric S.measure hS.volume q C hC hCt 2
    (B := ActualJetValue degree k j)
  refine ⟨LM*LR,ENNReal.mul_ne_top hLM hLR,?_⟩
  intro v
  have hvm := (Lp.memLp (v.val j)).aestronglyMeasurable
  have hm := actualCompactChart_pullback_aestronglyMeasurable S.completion S.metricData.metric
    S.measure hS.volume q C hC hCt (v.val j) hvm
  have hr := hreverse (actualCanonicalTensor S hS degree k j v) 2 (by norm_num)
    (by simpa only [actualCanonicalTensor_weighted] using hm)
    (fun index out => (actualCanonicalChartScalar_memLp S hS q degree k j index out C hC hCU v).aestronglyMeasurable)
  rw [actualCanonicalTensor_weighted] at hr
  have hu := hmeasure (v.val j) hvm
  rw [actualInverseChart_image_restrict_eq S.completion S.measure q C hCt] at hu
  exact (hu.trans (_root_.mul_le_mul_right hr LM)).trans_eq (mul_assoc _ _ _).symm

theorem actualPhysicalJet_ordinaryChart_isCompact
    (q : ASDGeometry.Complement S.completion) (degree k : ℕ) (j : Fin (k+1))
    (hj : j.val+1 ≤ k) (C : Set (Model 4)) (hC : IsCompact C)
    (hCU : C ⊆ CovariantWeakSobolev.chartDomain AdjointModel (V := Fiber S.bundle) q) :
    IsCompactOperator (actualPhysicalJetRestrict S degree k j
      ((extChartAt (𝓡 4) q).symm '' C)) := by
  classical
  let p := tensorRank degree j.val
  choose L hLc hLa using (fun i : CoverTensorIndex p =>
    actualCanonicalChartScalar_compact_map S hS q degree k j hj i.1 i.2 C hC hCU)
  let D := ContinuousLinearMap.pi L
  have hDc : IsCompactOperator D := isCompactOperator_finite_pi L hLc
  obtain ⟨B,hB,hbound⟩ := actualCanonicalChart_physical_L2_bound S hS q degree k j C hC hCU
  apply isCompactOperator_of_norm_le_compact D _ hDc
    (B.toReal * Fintype.card (CoverTensorIndex p)) (by positivity)
  intro v
  have hLn (i : CoverTensorIndex p) : ‖L i v‖ =
      (eLpNorm (actualCanonicalChartScalar S hS q degree k j i.1 i.2 v) 2 (volume.restrict C)).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae (hLa i v)]
    have hm := actualCanonicalChartScalar_memLp S hS q degree k j i.1 i.2 C hC hCU v
    have hmc : MemLp (fun z => (actualCanonicalChartScalar S hS q degree k j i.1 i.2 v z : ℂ))
        2 (volume.restrict C) := hm.ofReal
    have hp := eLpNorm_comp_measurePreserving (p := 2) hmc.aestronglyMeasurable
      (nativeSubsetVolumePreserving C hC.measurableSet)
    have he : eLpNorm (fun z => (actualCanonicalChartScalar S hS q degree k j i.1 i.2 v z : ℂ))
        2 (volume.restrict C) = eLpNorm (actualCanonicalChartScalar S hS q degree k j i.1 i.2 v)
          2 (volume.restrict C) :=
      eLpNorm_congr_norm_ae hmc.aestronglyMeasurable hm.aestronglyMeasurable
        (Filter.Eventually.of_forall (fun z => Complex.norm_real _))
    exact congrArg ENNReal.toReal (hp.trans he)
  have hcoef (i : CoverTensorIndex p) :
      eLpNorm (actualCanonicalChartScalar S hS q degree k j i.1 i.2 v) 2 (volume.restrict C) ≤ ‖D v‖ₑ := by
    rw [←ENNReal.ofReal_toReal
      (actualCanonicalChartScalar_memLp S hS q degree k j i.1 i.2 C hC hCU v).ne,←hLn i,←ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact norm_le_pi_norm (D v) i
  have hsum : (∑ index : Fin p → Fin 4,
      ∑ out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension,
        eLpNorm (actualCanonicalChartScalar S hS q degree k j index out v) 2 (volume.restrict C)) ≤
      (Fintype.card (CoverTensorIndex p) : ℝ≥0∞) * ‖D v‖ₑ := by
    calc
      _ ≤ ∑ _index : Fin p → Fin 4,
          ∑ _out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension, ‖D v‖ₑ :=
        Finset.sum_le_sum (fun index _ => Finset.sum_le_sum (fun out _ => hcoef (index,out)))
      _ = _ := by simp [CoverTensorIndex,Fintype.card_prod,mul_assoc]
  have hg := (hbound v).trans (_root_.mul_le_mul_right hsum B)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hB
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top)) hg
  rw [actualPhysicalJetRestrict_norm]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,toReal_enorm,mul_assoc] using hr

/- Restricting the SAME physical jet to a smaller patch preserves the
already proved compactness. No smooth multiplier is needed for L2 restriction. -/
omit hS in
theorem actualPhysicalJet_isCompact_mono
    (degree k : ℕ) (j : Fin (k+1))
    (U V : Set (ASDGeometry.Complement S.completion)) (hUV : U ⊆ V)
    (hV : IsCompactOperator (actualPhysicalJetRestrict S degree k j V)) :
    IsCompactOperator (actualPhysicalJetRestrict S degree k j U) := by
  apply isCompactOperator_of_norm_le_compact (actualPhysicalJetRestrict S degree k j V)
    _ hV 1 zero_le_one
  intro v
  rw [actualPhysicalJetRestrict_norm,actualPhysicalJetRestrict_norm,one_mul]
  exact ENNReal.toReal_mono ((Lp.memLp (v.val j)).restrict V).ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set S.measure hUV))

theorem actualPhysicalJet_exists_compact_ordinary_neighborhood
    (q : ASDGeometry.Complement S.completion) (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k) :
    ∃ V : Set (Completion.Ambient d), IsOpen V ∧ q.val ∈ V ∧
      IsCompactOperator (actualPhysicalJetRestrict S degree k j (Subtype.val ⁻¹' V)) := by
  let e := extChartAt (𝓡 4) q
  let U := CovariantWeakSobolev.chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hU : IsOpen U := nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q
  have hcenter : e q ∈ U := by
    refine ⟨mem_extChartAt_target q,?_⟩
    change e.symm (e q) ∈ (trivializationAt AdjointModel (Fiber S.bundle) q).baseSet
    rw [e.left_inv (mem_extChartAt_source q)]
    exact mem_baseSet_trivializationAt AdjointModel (Fiber S.bundle) q
  obtain ⟨C,hC,hqC,hCU⟩ := exists_compact_subset hU hcenter
  let W := e.source ∩ e ⁻¹' interior C
  have hW : IsOpen W := (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_interior
  have hqW : q ∈ W := ⟨mem_extChartAt_source q,hqC⟩
  have hWC : W ⊆ e.symm '' C := by
    intro x hx
    exact ⟨e x,interior_subset hx.2,e.left_inv hx.1⟩
  let V := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) '' W
  have hV : IsOpen V := S.completion.complementOpen.isOpen.isOpenMap_subtype_val W hW
  have hpre : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' V = W := by
    exact Subtype.val_injective.preimage_image W
  refine ⟨V,hV,⟨q,hqW,rfl⟩,?_⟩
  rw [hpre]
  exact actualPhysicalJet_isCompact_mono S degree k j W _ hWC
    (actualPhysicalJet_ordinaryChart_isCompact S hS q degree k j hj C hC hCU)

#print axioms actualCanonicalChart_physical_L2_bound
#print axioms actualPhysicalJet_ordinaryChart_isCompact
#print axioms actualPhysicalJet_exists_compact_ordinary_neighborhood

end KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich
end
