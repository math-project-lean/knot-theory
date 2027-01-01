import KnotHolonomy.ContractRevision20261020.NativeEndParameterMetricTranslation
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm

/-!
UNVERIFIED DRAFT. The literal original outward end translation is a local
metric isometry on the original t>1 tail. This derives the full tangent
identity and inverse differential from MetricConditions; no local-isometry
condition is added to Raw. The proof retains the actual inverse end map,
the actual physical end derivative, and their common base point.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ActualEndLocalIsometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeEndTranslationGeometry NativeEndParameterMetricTranslation
open NativeMetricPullbackTensorNorm

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

def actualPhysicalEndTail (side : Bool) : Set (ASDGeometry.Complement G) :=
  {q | q.val ∈ actualEndOpen G side ∧ 1 < actualAttachedTime d q.val}

theorem actualPhysicalEndTail_isOpen (side : Bool) :
    IsOpen (actualPhysicalEndTail G side) :=
  (physicalEndOpen G side).isOpen.inter
    (isOpen_lt continuous_const ((actualAttachedTime_continuous d).comp continuous_subtype_val))

/-- The original product-tail metric identity for the two genuine end
maps yields the full physical tangent identity after the actual inverse
parameter is composed. No preferred-coordinate selection is differentiated. -/
theorem actualPhysicalEndTranslation_metric
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) (hq : q ∈ actualPhysicalEndTail G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ v w : TangentSpace (𝓡 4) q,
      D.metric.tensor q v w =
        D.metric.tensor (nativePhysicalEndTranslation G side anchor c hc q)
          (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc) q v)
          (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc) q w) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro v w
  let par := (nativeEndBaseChart G side anchor).symm
  have hp := (nativeEndBaseChart_symm_contMDiffAt G side anchor q hq.1).mdifferentiableAt
    (by simp)
  have hpoint : endSourcePoint (G := G) side (par q) = q :=
    (nativeEndBaseChart G side anchor).right_inv
      ((nativeEndBaseChart_target_iff G side anchor q).mpr hq.1)
  have hpt : 1 < (par q).val.2.val := by
    change 1 < ((nativeEndBaseChart G side anchor).symm q).val.2.val
    rw [nativeEndBaseChart_symm_eq_parameter G side anchor q hq.1]
    change 1 < (endParameter G side (nativeEndPhysicalAnchor G side anchor) q).2.val
    rw [endParameter_time G side (nativeEndPhysicalAnchor G side anchor) q hq.1]
    exact hq.2
  have hbase := ((endSourcePoint_contMDiff (G := G) side) (par q)).mdifferentiableAt
    (by simp)
  have htrans := ((nativeEndPhysicalMap_contMDiff G side c hc) (par q)).mdifferentiableAt
    (by simp)
  have he : endSourcePoint (G := G) side ∘ par =ᶠ[𝓝 q] id := by
    filter_upwards [(nativeEndBaseChart G side anchor).open_target.mem_nhds
      ((nativeEndBaseChart_target_iff G side anchor q).mpr hq.1)] with y hy
    exact (nativeEndBaseChart G side anchor).right_inv hy
  have hbasecomp : mfderiv (𝓡 4) (𝓡 4)
      (endSourcePoint (G := G) side ∘ par) q = ContinuousLinearMap.id ℝ _ := by
    rw [he.mfderiv_eq]
    exact mfderiv_id
  have hbasev (a : TangentSpace (𝓡 4) q) :
      mfderiv Completion.ambientEndModel (𝓡 4) (endSourcePoint (G := G) side) (par q)
        (mfderiv (𝓡 4) Completion.ambientEndModel par q a) = a := by
    have hh := congrArg (fun L => L a) (mfderiv_comp q hbase hp)
    rw [hbasecomp] at hh
    exact hh.symm
  have htransv (a : TangentSpace (𝓡 4) q) :
      mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc) q a =
        mfderiv Completion.ambientEndModel (𝓡 4) (nativeEndPhysicalMap G side c hc) (par q)
          (mfderiv (𝓡 4) Completion.ambientEndModel par q a) :=
    congrArg (fun L => L a) (mfderiv_comp q htrans hp)
  have hm := nativeEndPhysicalMap_metric G nu D hD side c hc (par q) hpt
    (mfderiv (𝓡 4) Completion.ambientEndModel par q v)
    (mfderiv (𝓡 4) Completion.ambientEndModel par q w)
  rw [← htransv v,← htransv w,hbasev v,hbasev w,hpoint] at hm
  exact hm.symm

/-- Invertibility is a consequence of the positive original metric and
equal finite dimensions, not an additional input restriction. -/
theorem actualPhysicalEndTranslation_isInvertible
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) (hq : q ∈ actualPhysicalEndTail G side) :
    letI := G.ambientCharts; letI := G.ambientManifold
    (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc) q).IsInvertible := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let L : TangentSpace (𝓡 4) q →L[ℝ]
      TangentSpace (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc q) :=
    mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc) q
  have hL : Bijective L := by
    have hi : Injective L := by
      intro v w hvw
      by_contra hne
      have hz : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have hp := D.metric.positive q (v - w) (sub_ne_zero.mpr hne)
      have hm := actualPhysicalEndTranslation_metric G nu D hD side anchor c hc q hq
        (v - w) (v - w)
      change D.metric.tensor q (v - w) (v - w) =
        D.metric.tensor (nativePhysicalEndTranslation G side anchor c hc q)
          (L (v - w)) (L (v - w)) at hm
      rw [hm, hz, map_zero] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
      Module.Finite.of_basis (NativeMetricCoordinates.actualMetricBasis D.metric q)
    letI : FiniteDimensional ℝ
        (TangentSpace (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc q)) :=
      Module.Finite.of_basis (NativeMetricCoordinates.actualMetricBasis D.metric
        (nativePhysicalEndTranslation G side anchor c hc q))
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 4) q) =
        Module.finrank ℝ
          (TangentSpace (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc q)) := by
      rw [Module.finrank_eq_card_basis (NativeMetricCoordinates.actualMetricBasis D.metric q),
        Module.finrank_eq_card_basis (NativeMetricCoordinates.actualMetricBasis D.metric
          (nativePhysicalEndTranslation G side anchor c hc q))]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv,?_⟩
  ext v
  rfl

theorem actualPhysicalEndTranslation_tail_contMDiffOn
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (nativePhysicalEndTranslation G side anchor c hc)
      (actualPhysicalEndTail G side) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  intro q hq
  exact (nativePhysicalEndTranslation_contMDiffAt G side anchor c hc q hq.1).contMDiffWithinAt

#print axioms actualPhysicalEndTail_isOpen
#print axioms actualPhysicalEndTranslation_metric
#print axioms actualPhysicalEndTranslation_isInvertible
#print axioms actualPhysicalEndTranslation_tail_contMDiffOn

end KnotHolonomy.ContractRevision20261021.ActualEndLocalIsometry
