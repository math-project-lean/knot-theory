import KnotHolonomy.ContractRevision20261109.SourceCapFullDiskTransition

/-!
The ACTUAL local deck transition extends to a smooth ambient normal map
and smooth inverse across v=0 on the same original cap surface, including
its boundary. The phase is locally constant on the overlap by the proved
actual-fibre argument. No global nth root, zero-longitude normalization,
or smoothness of the branched projection q_n at its axis is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCapFullDiskSmoothTransition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapLocalNativeTube SourceCapLocalChartOverlap SourceCapLocalTransitionIndex
open SourceFiniteFourier SourceActualCapNativeCoverTransition SourceCapFullDiskTransition

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capTransitionPhaseExtended (n : ℕ) (hn : 0<n) (p q : CapSurface x) (u : CapSurface x) : ℂ := by
  classical
  exact if h : u∈capLocalChartOverlap x d p q then capTransitionPhase x d n hn p q ⟨u,h⟩ else 1

theorem capTransitionPhaseExtended_value (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : CapSurface x) (hu : u∈capLocalChartOverlap x d p q) :
    capTransitionPhaseExtended x d n hn p q u=capTransitionPhase x d n hn p q ⟨u,hu⟩ := by
  unfold capTransitionPhaseExtended
  rw [dif_pos hu]

theorem capTransitionPhaseExtended_eventually_eq (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : CapSurface x) (hu : u∈capLocalChartOverlap x d p q) :
    ∀ᶠ v in 𝓝 u, capTransitionPhaseExtended x d n hn p q v=
      capTransitionPhaseExtended x d n hn p q u := by
  let a : capLocalChartOverlap x d p q := ⟨u,hu⟩
  let V : Set (capLocalChartOverlap x d p q) :=
    capLocalTransitionIndex x d n hn p q ⁻¹' {capLocalTransitionIndex x d n hn p q a}
  have hV : IsOpen V := (isOpen_discrete _).preimage (capLocalTransitionIndex_continuous x d n hn p q)
  have hW : IsOpen (Subtype.val '' V) :=
    (capLocalChartOverlap_isOpen x d p q).isOpenEmbedding_subtypeVal.isOpenMap V hV
  have huW : u∈Subtype.val '' V := ⟨a,rfl,rfl⟩
  filter_upwards [hW.mem_nhds huW] with v hv
  obtain ⟨b,hb,rfl⟩ := hv
  rw [capTransitionPhaseExtended_value x d n hn p q b.val b.property,
    capTransitionPhaseExtended_value x d n hn p q u hu]
  change (deckRoot n)^(capLocalTransitionIndex x d n hn p q b).val=
    (deckRoot n)^(capLocalTransitionIndex x d n hn p q a).val
  rw [show capLocalTransitionIndex x d n hn p q b=capLocalTransitionIndex x d n hn p q a from hb]

theorem capTransitionPhaseExtended_smoothOn (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    ContMDiffOn boundaryModel 𝓘(ℝ,ℂ) ∞ (capTransitionPhaseExtended x d n hn p q)
      (capLocalChartOverlap x d p q) := by
  intro u hu
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_const (c := capTransitionPhaseExtended x d n hn p q u)).congr_of_eventuallyEq
  exact capTransitionPhaseExtended_eventually_eq x d n hn p q u hu

theorem capTransitionPhaseExtended_norm (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : CapSurface x) (hu : u∈capLocalChartOverlap x d p q) :
    ‖capTransitionPhaseExtended x d n hn p q u‖=1 := by
  rw [capTransitionPhaseExtended_value x d n hn p q u hu]
  exact capTransitionPhase_norm x d n hn p q ⟨u,hu⟩

theorem capTransitionPhaseExtended_ne_zero (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : CapSurface x) (hu : u∈capLocalChartOverlap x d p q) :
    capTransitionPhaseExtended x d n hn p q u≠0 := by
  rw [capTransitionPhaseExtended_value x d n hn p q u hu]
  exact capTransitionPhase_ne_zero x d n hn p q ⟨u,hu⟩

theorem nativeSurfaceRotation_smoothOn (U : Set (CapSurface x)) (a : CapSurface x → ℂ)
    (ha : ContMDiffOn boundaryModel 𝓘(ℝ,ℂ) ∞ a U) :
    ContMDiffOn (boundaryModel.prod 𝓘(ℝ,E2)) 𝓘(ℝ,E2) ∞
      (fun z : CapSurface x × E2 => nativeNormalRotation (a z.1) z.2) (U ×ˢ univ) := by
  have hc : ContMDiffOn (boundaryModel.prod 𝓘(ℝ,E2)) 𝓘(ℝ,ℂ) ∞
      (fun z : CapSurface x × E2 => a z.1) (U ×ˢ univ) :=
    ha.comp contMDiff_fst.contMDiffOn (fun _ h => h.1)
  have hv : ContMDiffOn (boundaryModel.prod 𝓘(ℝ,E2)) 𝓘(ℝ,ℂ) ∞
      (fun z : CapSurface x × E2 => normalComplexCLM z.2) (U ×ˢ univ) :=
    (normalComplexCLM.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn
  have hm : ContMDiff 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℂ) ∞ (fun z : ℂ × ℂ => z.1*z.2) :=
    (contDiff_fst.mul contDiff_snd).contMDiff
  exact Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
    (hm.comp_contMDiffOn (hc.prodMk_space hv))

def capFullDiskSmoothTransition (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    PartialDiffeomorph (boundaryModel.prod 𝓘(ℝ,E2)) (boundaryModel.prod 𝓘(ℝ,E2))
      (CapSurface x × E2) (CapSurface x × E2) ∞ where
  toPartialEquiv := {
    toFun := fun z => (z.1,nativeNormalRotation (capTransitionPhaseExtended x d n hn p q z.1) z.2)
    invFun := fun z => (z.1,nativeNormalRotation (capTransitionPhaseExtended x d n hn p q z.1)⁻¹ z.2)
    source := capLocalChartOverlap x d p q ×ˢ univ
    target := capLocalChartOverlap x d p q ×ˢ univ
    map_source' := fun _ h => ⟨h.1,mem_univ _⟩
    map_target' := fun _ h => ⟨h.1,mem_univ _⟩
    left_inv' := fun z hz => Prod.ext rfl (nativeNormalRotation_inverse_left _
      (capTransitionPhaseExtended_ne_zero x d n hn p q z.1 hz.1) z.2)
    right_inv' := fun z hz => Prod.ext rfl (nativeNormalRotation_inverse_right _
      (capTransitionPhaseExtended_ne_zero x d n hn p q z.1 hz.1) z.2) }
  open_source := (capLocalChartOverlap_isOpen x d p q).prod isOpen_univ
  open_target := (capLocalChartOverlap_isOpen x d p q).prod isOpen_univ
  contMDiffOn_toFun := contMDiff_fst.contMDiffOn.prodMk
    (nativeSurfaceRotation_smoothOn x (capLocalChartOverlap x d p q)
      (capTransitionPhaseExtended x d n hn p q) (capTransitionPhaseExtended_smoothOn x d n hn p q))
  contMDiffOn_invFun := by
    have hi : ContMDiffOn boundaryModel 𝓘(ℝ,ℂ) ∞
        (fun u => (capTransitionPhaseExtended x d n hn p q u)⁻¹) (capLocalChartOverlap x d p q) := by
      intro u hu
      have h : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (capTransitionPhaseExtended x d n hn p q u) :=
        contDiffAt_id.inv (capTransitionPhaseExtended_ne_zero x d n hn p q u hu)
      exact h.contMDiffAt.comp_contMDiffWithinAt u
        (capTransitionPhaseExtended_smoothOn x d n hn p q u hu)
    exact contMDiff_fst.contMDiffOn.prodMk
      (nativeSurfaceRotation_smoothOn x (capLocalChartOverlap x d p q)
        (fun u => (capTransitionPhaseExtended x d n hn p q u)⁻¹) hi)

theorem capFullDiskSmoothTransition_source (n : ℕ) (hn : 0<n) (p q : CapSurface x) :
    (capFullDiskSmoothTransition x d n hn p q).source=capLocalChartOverlap x d p q ×ˢ univ := rfl

theorem capFullDiskSmoothTransition_actual (n : ℕ) (hn : 0<n) (p q : CapSurface x)
    (u : capLocalChartOverlap x d p q) (v : Metric.ball (0 : E2) (capLocalNativeRadius x d)) :
    capFullDiskSmoothTransition x d n hn p q (u.val,v.val)=
      (u.val,(capFullDiskTransition x d n hn p q (u,v)).2.val) := by
  refine Prod.ext ?_ ?_
  · rfl
  change nativeNormalRotation (capTransitionPhaseExtended x d n hn p q u.val) v.val=
    nativeNormalRotation (capTransitionPhase x d n hn p q u) v.val
  rw [capTransitionPhaseExtended_value x d n hn p q u.val u.property]

#print axioms capTransitionPhaseExtended_smoothOn
#print axioms capFullDiskSmoothTransition
#print axioms capFullDiskSmoothTransition_actual
end KnotHolonomy.ContractRevision20261109.SourceCapFullDiskSmoothTransition
