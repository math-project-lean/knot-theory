import KnotHolonomy.ContractRevision20261109.SourceActualCapBallTube

/-!
An actual intrinsic collar of the SAME chosen cap, obtained by lifting its
already constructed ambient pair collar through the actual cap embedding.
Both inverse identities and smoothness on the original half-plane manifold
are proved.  The forward time-zero parameter is the original knot parameter.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapIntrinsicCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter
open SourceActualCapSphereCoordinates SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates
open SourceActualCapBoundaryNormal SourceActualCapBallTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capCollarWidth : ℝ := capFlowWidth x d/2

theorem capCollarWidth_pos : 0<capCollarWidth x d :=
  half_pos (actualCapSphereFlowData x d).width_pos

theorem capCollarWidth_lt_flowWidth : capCollarWidth x d<capFlowWidth x d :=
  half_lt_self (actualCapSphereFlowData x d).width_pos

instance capCollarWidth_fact : Fact ((0 : ℝ)<capCollarWidth x d) := ⟨capCollarWidth_pos x d⟩

abbrev CapCollarTime := Icc (0 : ℝ) (capCollarWidth x d)
abbrev CapCollarSource := Circle × CapCollarTime x d
abbrev CapCollarModel := (𝓡 1).prod (𝓡∂ 1)

def capCollarAmbient (q : CapCollarSource x d) : E4 :=
  capBoundaryTube x d ((q.1,0),q.2.val)

theorem capCollarAmbient_smooth :
    ContMDiff CapCollarModel 𝓘(ℝ,E4) ∞ (capCollarAmbient x d) := by
  apply (capBoundaryTube_global_smooth x d).comp
  exact (contMDiff_fst.prodMk contMDiff_const).prodMk
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

theorem capCollarAmbient_tubeSource (q : CapCollarSource x d) :
    ((q.1,0),q.2.val)∈(capBoundaryTube x d).source := by
  rw [capBoundaryTube_source_iff]
  refine ⟨by simpa only [norm_zero] using KnotTubularNeighborhood.tubeRadius_pos d.representative,?_⟩
  have ht0 := q.2.property.1
  have ht1 := q.2.property.2
  have hw := (actualCapSphereFlowData x d).width_pos
  have hcw := capCollarWidth_lt_flowWidth x d
  exact ⟨by linarith,lt_of_le_of_lt ht1 hcw⟩

theorem capCollarAmbient_mem_cap (q : CapCollarSource x d) :
    capCollarAmbient x d q∈sourceCapDivisor x d :=
  (capBoundaryTube_pair_iff x d _ (capCollarAmbient_tubeSource x d q)).mpr ⟨rfl,q.2.property.1⟩

/-- Same actual embedded cap, used only to read its own parameter continuously. -/
def capParameterCoordinates : CapSurface x ≃ₜ sourceCapDivisor x d :=
  (sourceCap x d).isClosedEmbedding.isEmbedding.toHomeomorph

def capCollarParameter (q : CapCollarSource x d) : CapSurface x :=
  (capParameterCoordinates x d).symm ⟨capCollarAmbient x d q,capCollarAmbient_mem_cap x d q⟩

theorem capCollarParameter_value (q : CapCollarSource x d) :
    (sourceCap x d).map (capCollarParameter x d q)=capCollarAmbient x d q :=
  congrArg Subtype.val ((capParameterCoordinates x d).apply_symm_apply
    ⟨capCollarAmbient x d q,capCollarAmbient_mem_cap x d q⟩)

theorem capCollarParameter_continuous : Continuous (capCollarParameter x d) :=
  (capParameterCoordinates x d).symm.continuous.comp
    ((capCollarAmbient_smooth x d).continuous.subtype_mk _)

theorem capCollarParameter_smooth :
    ContMDiff CapCollarModel boundaryModel ∞ (capCollarParameter x d) := by
  apply (ContMDiff.iff_comp_isImmersion (I := CapCollarModel) (capImmersion x d)).mpr
  refine ⟨capCollarParameter_continuous x d,?_⟩
  have he : (sourceCap x d).map ∘ capCollarParameter x d=capCollarAmbient x d :=
    funext (capCollarParameter_value x d)
  rw [he]
  exact capCollarAmbient_smooth x d

theorem capCollarParameter_mem_region (q : CapCollarSource x d) :
    capCollarParameter x d q∈capBoundaryRegion x d := by
  change (sourceCap x d).map (capCollarParameter x d q)∈(capBoundaryTube x d).target
  rw [capCollarParameter_value]
  exact (capBoundaryTube x d).map_source (capCollarAmbient_tubeSource x d q)

theorem capCollarParameter_coordinates (q : CapCollarSource x d) :
    capBoundaryCoordinates x d (capCollarParameter x d q)=((q.1,0),q.2.val) := by
  unfold capBoundaryCoordinates
  rw [capCollarParameter_value]
  exact (capBoundaryTube x d).left_inv (capCollarAmbient_tubeSource x d q)

theorem capCollarParameter_injective : Injective (capCollarParameter x d) := by
  intro q r he
  have h := congrArg (capBoundaryCoordinates x d) he
  rw [capCollarParameter_coordinates,capCollarParameter_coordinates] at h
  exact Prod.ext (congrArg (fun s : BoundaryTubeSource => s.1.1) h)
    (Subtype.ext (congrArg Prod.snd h))

def capIntrinsicCollarRegion : Set (CapSurface x) :=
  {p | p∈capBoundaryRegion x d ∧ (capBoundaryCoordinates x d p).2<capCollarWidth x d}

theorem capIntrinsicCollarRegion_isOpen : IsOpen (capIntrinsicCollarRegion x d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hc := (capBoundaryCoordinates_smooth x d p hp.1).contMDiffAt
    ((capBoundaryRegion_isOpen x d).mem_nhds hp.1)
  exact inter_mem ((capBoundaryRegion_isOpen x d).mem_nhds hp.1)
    (hc.snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp.2))

theorem capIntrinsicCollarRegion_contains_boundary (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) : p∈capIntrinsicCollarRegion x d := by
  have hR := capBoundaryRegion_contains_boundary x d p hp
  refine ⟨hR,?_⟩
  rw [(capBoundaryCoordinates_time_zero_iff x d p hR).mpr hp]
  exact capCollarWidth_pos x d

def capIntrinsicCollarInverse (p : CapSurface x) : CapCollarSource x d :=
  ((capBoundaryCoordinates x d p).1.1,
    Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
      (capBoundaryCoordinates x d p).2)

theorem capIntrinsicCollarInverse_smooth :
    ContMDiffOn boundaryModel CapCollarModel ∞ (capIntrinsicCollarInverse x d)
      (capIntrinsicCollarRegion x d) := by
  have hk : ContMDiffOn boundaryModel (𝓡 1) ∞
      (fun p : CapSurface x => (capBoundaryCoordinates x d p).1.1)
      (capIntrinsicCollarRegion x d) := fun p hp =>
    ((capBoundaryCoordinates_smooth x d p hp.1).fst.fst).mono (fun _ h => h.1)
  have ht : ContMDiffOn boundaryModel 𝓘(ℝ,ℝ) ∞
      (fun p : CapSurface x => (capBoundaryCoordinates x d p).2)
      (capIntrinsicCollarRegion x d) := fun p hp =>
    ((capBoundaryCoordinates_smooth x d p hp.1).snd).mono (fun _ h => h.1)
  have hproj : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞
      (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le)
      (Icc 0 (capCollarWidth x d)) := contMDiffOn_projIcc
  exact hk.prodMk (hproj.comp ht (fun p hp =>
    ⟨capBoundaryCoordinates_time_nonneg x d p hp.1,hp.2.le⟩))

def capIntrinsicCollarSource : Set (CapCollarSource x d) := {q | q.2.val<capCollarWidth x d}

theorem capIntrinsicCollarSource_isOpen : IsOpen (capIntrinsicCollarSource x d) :=
  isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)

theorem capIntrinsicCollarInverse_left (q : CapCollarSource x d) :
    capIntrinsicCollarInverse x d (capCollarParameter x d q)=q := by
  unfold capIntrinsicCollarInverse
  rw [capCollarParameter_coordinates,Set.projIcc_of_mem (capCollarWidth_pos x d).le q.2.property]

theorem capIntrinsicCollarInverse_right (p : CapSurface x)
    (hp : p∈capIntrinsicCollarRegion x d) :
    capCollarParameter x d (capIntrinsicCollarInverse x d p)=p := by
  apply (sourceCap x d).map.isEmbedding.injective
  rw [capCollarParameter_value]
  change capBoundaryTube x d (((capBoundaryCoordinates x d p).1.1,0),
    (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
      (capBoundaryCoordinates x d p).2).val)=(sourceCap x d).map p
  rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le
    ⟨capBoundaryCoordinates_time_nonneg x d p hp.1,hp.2.le⟩]
  rw [←capBoundaryCoordinates_normal_zero x d p hp.1]
  exact capBoundaryCoordinates_value x d p hp.1

def capIntrinsicCollar :
    PartialDiffeomorph CapCollarModel boundaryModel (CapCollarSource x d) (CapSurface x) ∞ where
  toPartialEquiv := {
    toFun := capCollarParameter x d
    invFun := capIntrinsicCollarInverse x d
    source := capIntrinsicCollarSource x d
    target := capIntrinsicCollarRegion x d
    map_source' := by
      intro q hq
      refine ⟨capCollarParameter_mem_region x d q,?_⟩
      rw [capCollarParameter_coordinates]
      exact hq
    map_target' := by
      intro p hp
      change (Set.projIcc 0 (capCollarWidth x d) (capCollarWidth_pos x d).le
        (capBoundaryCoordinates x d p).2).val<capCollarWidth x d
      rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le
        ⟨capBoundaryCoordinates_time_nonneg x d p hp.1,hp.2.le⟩]
      exact hp.2
    left_inv' := fun q _ => capIntrinsicCollarInverse_left x d q
    right_inv' := capIntrinsicCollarInverse_right x d }
  open_source := capIntrinsicCollarSource_isOpen x d
  open_target := capIntrinsicCollarRegion_isOpen x d
  contMDiffOn_toFun := (capCollarParameter_smooth x d).contMDiffOn
  contMDiffOn_invFun := capIntrinsicCollarInverse_smooth x d

/-- The zero-time cap point is the original SOURCE boundary parameter,
not a replacement circle or an assumed orientation identification. -/
theorem capCollarParameter_zero (z : Circle) :
    capCollarParameter x d (z,⟨0,le_rfl,(capCollarWidth_pos x d).le⟩)=
      sourceCapBoundaryMap x d z := by
  apply (sourceCap x d).map.isEmbedding.injective
  rw [capCollarParameter_value,capCollarAmbient,capBoundaryTube_time_zero,
    KnotTubeMap.tubeMap_zero,sourceCapBoundaryMap_cap_value]
  rfl

theorem capCollarParameter_boundary_iff (q : CapCollarSource x d) :
    boundaryModel.IsBoundaryPoint (capCollarParameter x d q) ↔ q.2.val=0 := by
  have h := capBoundaryCoordinates_time_zero_iff x d (capCollarParameter x d q)
    (capCollarParameter_mem_region x d q)
  rw [capCollarParameter_coordinates] at h
  exact h.symm

#print axioms capCollarParameter_smooth
#print axioms capIntrinsicCollarInverse_right
#print axioms capIntrinsicCollar
end KnotHolonomy.ContractRevision20261109.SourceActualCapIntrinsicCollar
