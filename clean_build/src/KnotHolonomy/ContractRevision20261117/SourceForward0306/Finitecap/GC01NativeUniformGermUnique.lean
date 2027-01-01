import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NativeBoundaryGermUnique
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01UniformPositiveStay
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

/-- Parameter-uniform genuine native overlap uniqueness near an original
boundary initial point. Joint continuity constructs one parameter neighborhood
and one positive time; no overlap identity is supplied as an input. -/
theorem actualNativeBoundary_parametric_germ_unique
    {A : Type*} [TopologicalSpace A]
    (x : TargetSpectralPoint) (d : SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    ∀ (S : Set A) (b0 : A), b0 ∈ S →
      ∀ (γ η : A × ℝ → CapFilledCarrier x d n) (a : ℝ), 0 < a →
      ContinuousOn γ (S ×ˢ Set.Ico 0 a) → ContinuousOn η (S ×ˢ Set.Ico 0 a) →
      γ (b0,0) = p → (∀ b ∈ S, γ (b,0) = η (b,0)) →
      (∀ b ∈ S, ∀ t ∈ Set.Ico 0 a, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I
        (fun s => γ (b,s)) (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (γ (b,t))))) →
      (∀ b ∈ S, ∀ t ∈ Set.Ico 0 a, HasMFDerivWithinAt (modelWithCornersSelf ℝ ℝ) I
        (fun s => η (b,s)) (Set.Ico 0 a) t
        (ContinuousLinearMap.toSpanSingleton ℝ (actualNormalizedInwardVector x d n hn (η (b,t))))) →
      ∃ N : Set A, N ∈ nhdsWithin b0 S ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧
        ∀ b ∈ N ∩ S, Set.EqOn (fun t => γ (b,t)) (fun t => η (b,t)) (Set.Ico 0 δ) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  dsimp only
  intro S b0 hb0 γ η a ha hγ hη hγ0 hinit hdγ hdη
  obtain ⟨v,K,hv,hv1,hc,hnear,hflow⟩ := actualInwardChart_localEuclidean_flow x d n hn p hp 1 le_rfl
  obtain ⟨u,hu,hueq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨W,hWu,hW,hqW⟩ := mem_nhds_iff.mp hu
  have hps : p ∈ e.source := mem_chart_source (EuclideanHalfSpace 4) p
  have hpcont := (hasMFDerivAt_extChartAt (I := I) hps).continuousAt
  have hevent : ∀ᶠ z in nhds p, z ∈ e.source := e.open_source.mem_nhds hps
  have hG : ∀ᶠ z in nhds p, z ∈ e.source ∧ (extChartAt I p) z ∈ W :=
    hevent.and (hpcont.eventually (hW.mem_nhds hqW))
  obtain ⟨G,hGsub,hGopen,hpG⟩ := mem_nhds_iff.mp hG
  have hγc : ContinuousWithinAt γ (S ×ˢ Set.Ici 0) (b0,0) := by
    have h := hγ (b0,0) ⟨hb0,le_rfl,ha⟩
    change Tendsto γ (nhdsWithin (b0,0) (S ×ˢ Set.Ico 0 a)) (nhds (γ (b0,0))) at h
    rw [nhdsWithin_prod_eq,nhdsWithin_Ico_eq_nhdsGE ha,←nhdsWithin_prod_eq] at h
    exact h
  have hηc : ContinuousWithinAt η (S ×ˢ Set.Ici 0) (b0,0) := by
    have h := hη (b0,0) ⟨hb0,le_rfl,ha⟩
    change Tendsto η (nhdsWithin (b0,0) (S ×ˢ Set.Ico 0 a)) (nhds (η (b0,0))) at h
    rw [nhdsWithin_prod_eq,nhdsWithin_Ico_eq_nhdsGE ha,←nhdsWithin_prod_eq] at h
    exact h
  obtain ⟨Nγ,hNγ,b,hb,hbγ⟩ := joint_positive_uniform_stay γ S b0 hγc hGopen (by rw [hγ0]; exact hpG)
  obtain ⟨Nη,hNη,c,hc,hcη⟩ := joint_positive_uniform_stay η S b0 hηc hGopen (by
    rw [←hinit b0 hb0,hγ0]; exact hpG)
  let δ := min a (min b c)
  have hδ : 0 < δ := lt_min ha (lt_min hb hc)
  have hδa : δ ≤ a := min_le_left _ _
  refine ⟨Nγ ∩ Nη,Filter.inter_mem hNγ hNη,δ,hδ,hδa,?_⟩
  intro B hB T hT
  have hγstay : ∀ t ∈ Set.Ico 0 δ,
      γ (B,t) ∈ e.source ∧ (extChartAt I p) (γ (B,t)) ∈ W := by
    intro t ht
    apply hGsub
    exact hbγ B hB.1.1 t ⟨ht.1,lt_of_lt_of_le ht.2
      (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hηstay : ∀ t ∈ Set.Ico 0 δ,
      η (B,t) ∈ e.source ∧ (extChartAt I p) (η (B,t)) ∈ W := by
    intro t ht
    apply hGsub
    exact hcη B hB.1.2 t ⟨ht.1,lt_of_lt_of_le ht.2
      (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  have hcoeff : ∀ z : CapFilledCarrier x d n, (extChartAt I p) z ∈ W →
      actualInwardEuclideanChartVector x d n hn p ((extChartAt I p) z) =
        v ((extChartAt I p) z) := by
    intro z hz
    exact (hueq ⟨hWu hz,⟨e z,rfl⟩⟩).symm
  have hsub : Set.Icc 0 T ⊆ Set.Ico 0 a := fun s hs =>
    ⟨hs.1,lt_of_le_of_lt hs.2 (lt_of_lt_of_le hT.2 hδa)⟩
  have hsubδ : Set.Icc 0 T ⊆ Set.Ico 0 δ := fun s hs => ⟨hs.1,lt_of_le_of_lt hs.2 hT.2⟩
  have hpair : ContinuousOn (fun t : ℝ => (B,t)) (Set.Icc 0 T) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hγB : ContinuousOn (fun t => γ (B,t)) (Set.Icc 0 T) :=
    hγ.comp hpair (fun t ht => ⟨hB.2,hsub ht⟩)
  have hηB : ContinuousOn (fun t => η (B,t)) (Set.Icc 0 T) :=
    hη.comp hpair (fun t ht => ⟨hB.2,hsub ht⟩)
  have heq := actualNativeCurves_unique_in_chart x d n hn p (fun t => γ (B,t)) (fun t => η (B,t)) T v K hv
    hγB hηB
    (fun t ht => (hγstay t (hsubδ ht)).1)
    (fun t ht => (hηstay t (hsubδ ht)).1)
    (fun t ht => actualNative_derivative_right x d n hn (fun s => γ (B,s)) a t
      (hsub ⟨ht.1,ht.2.le⟩) (hdγ B hB.2 t (hsub ⟨ht.1,ht.2.le⟩)))
    (fun t ht => actualNative_derivative_right x d n hn (fun s => η (B,s)) a t
      (hsub ⟨ht.1,ht.2.le⟩) (hdη B hB.2 t (hsub ⟨ht.1,ht.2.le⟩)))
    (fun t ht => hcoeff (γ (B,t)) (hγstay t (hsubδ ⟨ht.1,ht.2.le⟩)).2)
    (fun t ht => hcoeff (η (B,t)) (hηstay t (hsubδ ⟨ht.1,ht.2.le⟩)).2)
    (hinit B hB.2)
  exact heq ⟨hT.1,le_rfl⟩

#print axioms actualNativeBoundary_parametric_germ_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
