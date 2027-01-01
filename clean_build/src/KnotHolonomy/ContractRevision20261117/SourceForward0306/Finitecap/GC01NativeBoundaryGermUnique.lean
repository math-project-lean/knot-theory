import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeChartUniqueness
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeOneSided
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Two actual original native inward curves starting at the same original
boundary point agree on a positive germ. The chart, Lipschitz extension and
common stay neighborhood are CONSTRUCTED here from the original field and
curve continuity, not supplied as overlap-matching assumptions. -/
theorem actualNativeBoundary_curves_germ_unique (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (γ η : ℝ → CapFilledCarrier x d n) (a : ℝ), 0 < a →
      ContinuousOn γ (Set.Ico 0 a) → ContinuousOn η (Set.Ico 0 a) →
      γ 0 = p → η 0 = p →
      (∀ t ∈ Set.Ico 0 a, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I γ (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ t)))) →
      (∀ t ∈ Set.Ico 0 a, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I η (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (η t)))) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ Set.EqOn γ η (Set.Ico 0 δ) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  let q := I (e p)
  dsimp only
  intro γ η a ha hγ hη hγ0 hη0 hdγ hdη
  obtain ⟨v,K,hv,hv1,hc,hnear,hflow⟩ := actualInwardChart_localEuclidean_flow x d n hn p hp 1 le_rfl
  obtain ⟨u,hu,hueq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨W,hWu,hW,hqW⟩ := mem_nhds_iff.mp hu
  have hps : p ∈ e.source := mem_chart_source (EuclideanHalfSpace 4) p
  have hpcont := (hasMFDerivAt_extChartAt (I := I) hps).continuousAt
  have hevent : ∀ᶠ z in nhds p, z ∈ e.source := e.open_source.mem_nhds hps
  have hG : ∀ᶠ z in nhds p, z ∈ e.source ∧ (extChartAt I p) z ∈ W :=
    hevent.and (hpcont.eventually (hW.mem_nhds hqW))
  have hγc : Tendsto γ (nhdsWithin 0 (Set.Ici 0)) (nhds p) := by
    have h := hγ 0 ⟨le_rfl,ha⟩
    change Tendsto γ (nhdsWithin 0 (Set.Ico 0 a)) (nhds (γ 0)) at h
    rw [nhdsWithin_Ico_eq_nhdsGE ha,hγ0] at h
    exact h
  have hηc : Tendsto η (nhdsWithin 0 (Set.Ici 0)) (nhds p) := by
    have h := hη 0 ⟨le_rfl,ha⟩
    change Tendsto η (nhdsWithin 0 (Set.Ico 0 a)) (nhds (η 0)) at h
    rw [nhdsWithin_Ico_eq_nhdsGE ha,hη0] at h
    exact h
  obtain ⟨b,hb,hbγ⟩ := Metric.mem_nhdsWithin_iff.mp (hγc.eventually hG)
  obtain ⟨c,hc,hcη⟩ := Metric.mem_nhdsWithin_iff.mp (hηc.eventually hG)
  let δ := min a (min b c)
  have hδ : 0 < δ := lt_min ha (lt_min hb hc)
  have hδa : δ ≤ a := min_le_left _ _
  have hγstay : ∀ t ∈ Set.Ico 0 δ, γ t ∈ e.source ∧ (extChartAt I p) (γ t) ∈ W := by
    intro t ht
    apply hbγ
    refine ⟨?_,ht.1⟩
    change dist t 0 < b
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have hηstay : ∀ t ∈ Set.Ico 0 δ, η t ∈ e.source ∧ (extChartAt I p) (η t) ∈ W := by
    intro t ht
    apply hcη
    refine ⟨?_,ht.1⟩
    change dist t 0 < c
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hcoeff : ∀ z : CapFilledCarrier x d n, (extChartAt I p) z ∈ W →
      actualInwardEuclideanChartVector x d n hn p ((extChartAt I p) z) =
        v ((extChartAt I p) z) := by
    intro z hz
    exact (hueq ⟨hWu hz,⟨e z,rfl⟩⟩).symm
  refine ⟨δ,hδ,hδa,?_⟩
  intro T hT
  have hsub : Set.Icc 0 T ⊆ Set.Ico 0 a := fun s hs =>
    ⟨hs.1,lt_of_le_of_lt hs.2 (lt_of_lt_of_le hT.2 hδa)⟩
  have hsubδ : Set.Icc 0 T ⊆ Set.Ico 0 δ := fun s hs => ⟨hs.1,lt_of_le_of_lt hs.2 hT.2⟩
  have heq := actualNativeCurves_unique_in_chart x d n hn p γ η T v K hv
    (hγ.mono hsub) (hη.mono hsub)
    (fun t ht => (hγstay t (hsubδ ht)).1)
    (fun t ht => (hηstay t (hsubδ ht)).1)
    (fun t ht => actualNative_derivative_right x d n hn γ a t
      (hsub ⟨ht.1,ht.2.le⟩) (hdγ t (hsub ⟨ht.1,ht.2.le⟩)))
    (fun t ht => actualNative_derivative_right x d n hn η a t
      (hsub ⟨ht.1,ht.2.le⟩) (hdη t (hsub ⟨ht.1,ht.2.le⟩)))
    (fun t ht => hcoeff (γ t) (hγstay t (hsubδ ⟨ht.1,ht.2.le⟩)).2)
    (fun t ht => hcoeff (η t) (hηstay t (hsubδ ⟨ht.1,ht.2.le⟩)).2)
    (hγ0.trans hη0.symm)
  exact heq ⟨hT.1,le_rfl⟩

#print axioms actualNativeBoundary_curves_germ_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
