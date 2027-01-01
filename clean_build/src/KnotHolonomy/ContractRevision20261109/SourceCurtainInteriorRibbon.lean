import KnotHolonomy.ContractRevision20261109.SourceActualCurtainRibbonInjectivity
import KnotHolonomy.ContractRevision20261109.SourceSmoothFullChartInverse

/-!
The original literal F/coorientation sphere ribbon is an actual local
diffeomorphism at each interior zero-section point. The original half-plane
chart is restricted to its genuine Euclidean interior, then the proved
full-chart inverse theorem is applied. No boundary point is incorrectly
treated as having a full source chart.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainInteriorRibbon
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity SourceSmoothFullChartInverse

local instance : Fact (Module.finrank ℝ E4=3+1) := ⟨finrank_euclideanSpace_fin⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem curtainNormalRibbon_interior_isLocalDiffeomorphAt (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) :
    IsLocalDiffeomorphAt CurtainRibbonModel (𝓡 3) ∞ (curtainNormalRibbon x d) (p,0) := by
  let I := CurtainRibbonModel
  let p0 : CapSurface x × ℝ := (p,0)
  let c := extChartAt I p0
  let a := c p0
  let f := curtainNormalRibbon x d
  let g : Plane × ℝ→S3 := f ∘ c.symm
  have hp0 : I.IsInteriorPoint p0 := by
    change p0∈I.interior (CapSurface x × ℝ)
    rw [ModelWithCorners.interior_prod]
    refine ⟨hp,?_⟩
    change (𝓘(ℝ,ℝ)).IsInteriorPoint (0:ℝ)
    simp [ModelWithCorners.isInteriorPoint_iff,extChartAt]
  have hcp : p0∈c.source := mem_extChartAt_source p0
  have hct : a∈c.target := c.map_source hcp
  have hai : a∈interior c.target := I.isInteriorPoint_iff.mp hp0
  have hcnh : c.target∈𝓝 a := mem_interior_iff_mem_nhds.mp hai
  have hciOn : ContMDiffOn 𝓘(ℝ,Plane × ℝ) I ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p0
  have hci := hciOn.contMDiffAt hcnh
  have hf : ContMDiff I (𝓡 3) ∞ f := curtainNormalRibbon_smooth x d
  have hg : ContMDiffOn 𝓘(ℝ,Plane × ℝ) (𝓡 3) ∞ g (interior c.target) :=
    (hf.comp_contMDiffOn hciOn).mono interior_subset
  have hciD : mfderiv 𝓘(ℝ,Plane × ℝ) I c.symm a=ContinuousLinearMap.id ℝ (Plane × ℝ) := by
    rw [←mfderivWithin_eq_mfderiv
      (I.uniqueMDiffOn a (extChartAt_target_subset_range p0 hct))
      (hci.mdifferentiableAt (by simp))]
    exact mfderivWithin_range_extChartAt_symm
  have hgb : Bijective (mfderiv 𝓘(ℝ,Plane × ℝ) (𝓡 3) g a) := by
    rw [show g=f ∘ c.symm from rfl,mfderiv_comp a
      (hf.mdifferentiableAt (by simp)) (hci.mdifferentiableAt (by simp)),hciD]
    have hfb : Bijective (mfderiv I (𝓡 3) f (c.symm a)) := by
      rw [show c.symm a=p0 from c.left_inv hcp]
      exact curtainNormalRibbon_mfderiv_zero_bijective x d p
    exact ⟨fun u v h=>hfb.1 h,fun w=>hfb.2 w⟩
  let e : OpenPartialHomeomorph S3 (EuclideanSpace ℝ (Fin 3)) :=
    chartAt (EuclideanSpace ℝ (Fin 3)) (g a)
  have heT : e.target=univ := by
    change (stereographic' 3 (-(g a))).target=univ
    simp
  obtain ⟨pe,hea,heq⟩ := localDiffeomorphAt_of_full_charts g (interior c.target) isOpen_interior
    hg a hai hgb (OpenPartialHomeomorph.refl (Plane × ℝ)) e rfl heT (mem_univ a)
    (mem_chart_source (EuclideanSpace ℝ (Fin 3)) (g a))
    contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn contMDiffOn_chart contMDiffOn_chart_symm
  let pc : PartialDiffeomorph I 𝓘(ℝ,Plane × ℝ) (CapSurface x × ℝ) (Plane × ℝ) ∞ := {
    toPartialEquiv := {
      toFun := c
      invFun := c.symm
      source := c.source ∩ c ⁻¹' interior c.target
      target := interior c.target
      map_source' := fun _ h=>h.2
      map_target' := by
        intro y hy
        refine ⟨c.map_target (interior_subset hy),?_⟩
        change c (c.symm y)∈interior c.target
        rwa [c.right_inv (interior_subset hy)]
      left_inv' := fun _ h=>c.left_inv h.1
      right_inv' := fun _ h=>c.right_inv (interior_subset h) }
    open_source := (continuousOn_extChartAt (I:=I) p0).isOpen_inter_preimage
      (isOpen_extChartAt_source p0) isOpen_interior
    open_target := isOpen_interior
    contMDiffOn_toFun := contMDiffOn_extChartAt.mono (fun _ h=>by
      simpa only [c,extChartAt,OpenPartialHomeomorph.extend_source] using h.1)
    contMDiffOn_invFun := hciOn.mono interior_subset }
  refine ⟨pc.trans pe,⟨⟨hcp,hai⟩,hea⟩,?_⟩
  intro q hq
  change (q∈c.source ∧ c q∈interior c.target) ∧ c q∈pe.source at hq
  change f q=pe (c q)
  rw [←heq hq.2]
  change f q=f (c.symm (c q))
  rw [c.left_inv hq.1.1]

def curtainRibbonLocalDomain : Set (CapSurface x × ℝ) :=
  {q | IsLocalDiffeomorphAt CurtainRibbonModel (𝓡 3) ∞ (curtainNormalRibbon x d) q}

theorem curtainRibbonLocalDomain_isOpen : IsOpen (curtainRibbonLocalDomain x d) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨e,he,heq⟩ := hq
  apply Filter.mem_of_superset (e.open_source.mem_nhds he)
  intro r hr
  exact ⟨e,hr,heq⟩

def curtainInteriorRibbonDomain : Set (CapSurface x × ℝ) :=
  curtainRibbonLocalDomain x d ∩ {q | boundaryModel.IsInteriorPoint q.1 ∧ ‖q.2‖<curtainRibbonWidth x d}

theorem curtainInteriorRibbonDomain_isOpen : IsOpen (curtainInteriorRibbonDomain x d) := by
  exact (curtainRibbonLocalDomain_isOpen x d).inter
    ((boundaryModel.isOpen_interior (by simp : (∞ : ℕ∞ω)≠0)).preimage continuous_fst |>.inter
      (isOpen_Iio.preimage continuous_snd.norm))

theorem curtainInteriorRibbonDomain_zero (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) : (p,0)∈curtainInteriorRibbonDomain x d :=
  ⟨curtainNormalRibbon_interior_isLocalDiffeomorphAt x d p hp,hp,
    by simpa only [norm_zero] using curtainRibbonWidth_pos x d⟩

theorem curtainInteriorRibbonDomain_injective :
    InjOn (curtainNormalRibbon x d) (curtainInteriorRibbonDomain x d) :=
  (curtainNormalRibbon_injOn_closed x d).mono (fun _ h=>h.2.2.le)

#print axioms curtainNormalRibbon_interior_isLocalDiffeomorphAt
#print axioms curtainInteriorRibbonDomain_isOpen
end KnotHolonomy.ContractRevision20261109.SourceCurtainInteriorRibbon
