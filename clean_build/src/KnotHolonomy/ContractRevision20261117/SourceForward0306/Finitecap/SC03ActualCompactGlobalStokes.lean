import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ExactDifferentialSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualCutLocalStokes
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn

open scoped BigOperators

/-- Full Stokes for the retained 030 differential on all genuine compactly
supported degree-three forms of the original filled cap interior. Each
compact cutoff differential has zero trace; their sum is the exact D of
the original form, so no cutoff boundary term is discarded. -/
theorem actualGlobalNativeStokes (a : Forms 3)
    (ha : IsCompact (retainedSupport x d n hn 3 a)) :
    ∃ hD : IsCompact (actualTopFormSupport x d n hn (capComplexDLinear x d n hn 3 a)),
      (actualSC02 x d n hn).Tplus ⟨capComplexDLinear x d n hn 3 a,hD⟩ = 0 := by
  classical
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  letI := capInterior_t2Space x d n hn
  letI := capInterior_secondCountable x d n hn
  letI := ChartedSpace.locallyCompactSpace E4 M
  let K := retainedSupport x d n hn 3 a
  let D := capComplexDLinear x d n hn 3
  let T := (actualSC02 x d n hn).Tplus
  have hD : IsCompact (actualTopFormSupport x d n hn (D a)) :=
    ha.of_isClosed_subset isClosed_closure (retainedD_support x d n hn 3 a)
  refine ⟨hD,?_⟩
  have hcov : K ⊆ ⋃ p : M, (C p).source := fun q _ =>
    mem_iUnion.mpr ⟨q,mem_chart_source E4 q⟩
  obtain ⟨t,ht⟩ := ha.elim_finite_subcover (fun p => (C p).source)
    (fun p => (C p).open_source) hcov
  have hc' : K ⊆ ⋃ i : t, (C i.val).source := by
    intro q hq
    obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hp,hq'⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hq'⟩
  have hK : IsClosed K := isClosed_closure
  obtain ⟨w,hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate I4 hK
    (fun i : t => (C i.val).source) (fun i => (C i.val).open_source) hc'
  let A : t → Forms 3 := fun i => cutoffForm x d n hn 3 a (w i) (w i).contMDiff
  have hA (i : t) : retainedSupport x d n hn 3 (A i) ⊆ K ∩ tsupport (w i) :=
    cutoffForm_support x d n hn 3 a _ (w i).contMDiff
  have hAc (i : t) : IsCompact (retainedSupport x d n hn 3 (A i)) :=
    (ha.inter_right (isClosed_tsupport (w i))).of_isClosed_subset isClosed_closure (hA i)
  have hAs (i : t) : retainedSupport x d n hn 3 (A i) ⊆ (C i.val).source :=
    (hA i).trans (inter_subset_right.trans (hw i))
  have hdAc (i : t) : IsCompact (actualTopFormSupport x d n hn (D (A i))) :=
    (hAc i).of_isClosed_subset isClosed_closure (retainedD_support x d n hn 3 (A i))
  let B : t → actualCompactNativeTopForms x d n hn := fun i => ⟨D (A i),hdAc i⟩
  have hsum : (∑ i, A i) = a := by
    apply Subtype.ext
    funext p
    simp only [Submodule.coe_sum,Finset.sum_apply]
    change (∑ i : t, w i p • a.val p) = a.val p
    by_cases hp : p ∈ K
    · rw [←Finset.sum_smul]
      have hs := w.sum_eq_one hp
      rw [finsum_eq_sum_of_fintype] at hs
      rw [hs]
      ext v
      change (1 : ℝ) • a.val p v = a.val p v
      exact one_smul _ _
    · have hz : a.val p = 0 := by
        by_contra hn
        exact hp (subset_closure hn)
      rw [←Finset.sum_smul,hz]
      ext v
      change (∑ i : t, w i p) • (0 : ℂ) = 0
      exact smul_zero _
  have heq : (⟨D a,hD⟩ : actualCompactNativeTopForms x d n hn) = ∑ i, B i := by
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    change D a = ∑ i, D (A i)
    rw [←map_sum,hsum]
  change T (⟨D a,hD⟩ : actualCompactNativeTopForms x d n hn) = 0
  rw [heq,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact actualLocalNativeStokes x d n hn (A i) i.val (hAc i) (hAs i) (hdAc i)
    ((retainedD_support x d n hn 3 (A i)).trans (hAs i))

#print axioms actualGlobalNativeStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
