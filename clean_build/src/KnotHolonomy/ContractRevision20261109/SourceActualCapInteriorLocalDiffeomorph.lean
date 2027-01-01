import KnotHolonomy.ContractRevision20261109.SourceActualCapPositiveNormalCoordinates

/-!
The SAME relative normal map is a genuine local diffeomorphism at every
interior zero-section point. Its actual full target charts are proved by
restricting the original corner charts to their Euclidean interiors. This
supplies an open interior tube domain inside the original ball.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorLocalDiffeomorph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.DiagramEquivalence (exists_smooth_inverse_chart)
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRelativeNormalMap SourceActualCapUniformInjectivity

private theorem normed_germ_inverse
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : A → B} {a : A} {U : Set A}
    (hg : ContDiffOn ℝ ∞ g U) (ha : U∈𝓝 a)
    (hbij : Bijective (fderiv ℝ g a)) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,B) A B ∞,
      a∈e.source ∧ ∀ z∈e.source, g z=e z := by
  let L : A ≃L[ℝ] B :=
    (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap hbij).toContinuousLinearEquiv
  obtain ⟨G,hG,-,hGg⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional ha
  have hGD : HasFDerivAt G (L : A →L[ℝ] B) a := by
    have h := (hG.differentiable (by simp) a).hasFDerivAt
    rw [hGg.fderiv_eq] at h
    exact h
  obtain ⟨e,he,hea,hes,het⟩ := exists_smooth_inverse_chart hG L hGD
  obtain ⟨W,hWsub,hWopen,haW⟩ := mem_nhds_iff.mp hGg
  let er := e.restrOpen W hWopen
  let pe : PartialDiffeomorph 𝓘(ℝ,A) 𝓘(ℝ,B) A B ∞ := {
    toPartialEquiv := er.toPartialEquiv
    open_source := er.open_source
    open_target := er.open_target
    contMDiffOn_toFun := hes.contMDiffOn.mono (fun _ h => h.1)
    contMDiffOn_invFun := het.contMDiffOn.mono (fun _ h => h.1) }
  refine ⟨pe,⟨hea,haW⟩,?_⟩
  intro z hz
  change g z=e z
  rw [he]
  exact (hWsub hz.2).symm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapNormalModel := boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)

def capRelativeNormalFunction (q : CapNormalSource x) : E4 :=
  capRelativeNormalMap x d q.1 q.2

theorem capRelativeNormalMap_interior_isLocalDiffeomorphAt (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) :
    IsLocalDiffeomorphAt CapNormalModel 𝓘(ℝ,E4) ∞ (capRelativeNormalFunction x d) (p,0) := by
  let I := CapNormalModel
  let p0 : CapNormalSource x := (p,0)
  let c := extChartAt I p0
  let a := c p0
  let f : CapNormalSource x → E4 := capRelativeNormalFunction x d
  let g : Plane × (ℝ × ℝ) → E4 := f ∘ c.symm
  have hp0 : I.IsInteriorPoint p0 := by
    change p0∈I.interior (CapNormalSource x)
    rw [ModelWithCorners.interior_prod]
    refine ⟨hp,?_⟩
    change (𝓘(ℝ,ℝ × ℝ)).IsInteriorPoint (0 : ℝ × ℝ)
    simp [ModelWithCorners.isInteriorPoint_iff,extChartAt]
  have hcp : p0∈c.source := mem_extChartAt_source p0
  have hct : a∈c.target := c.map_source hcp
  have hai : a∈interior c.target := I.isInteriorPoint_iff.mp hp0
  have hcnh : c.target∈𝓝 a := mem_interior_iff_mem_nhds.mp hai
  have hciOn : ContMDiffOn 𝓘(ℝ,Plane × (ℝ × ℝ)) I ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p0
  have hci := hciOn.contMDiffAt hcnh
  have hf : ContMDiff I 𝓘(ℝ,E4) ∞ f := capRelativeNormalMap_smooth x d
  have hg : ContDiffOn ℝ ∞ g c.target :=
    (hf.comp_contMDiffOn hciOn).contDiffOn
  have hciD : mfderiv 𝓘(ℝ,Plane × (ℝ × ℝ)) I c.symm a=
      ContinuousLinearMap.id ℝ (Plane × (ℝ × ℝ)) := by
    rw [←mfderivWithin_eq_mfderiv
      (I.uniqueMDiffOn a (extChartAt_target_subset_range p0 hct))
      (hci.mdifferentiableAt (by simp))]
    exact mfderivWithin_range_extChartAt_symm
  have hgb : Bijective (mfderiv 𝓘(ℝ,Plane × (ℝ × ℝ)) 𝓘(ℝ,E4) g a) := by
    rw [show g=f ∘ c.symm from rfl,mfderiv_comp a
      (hf.mdifferentiableAt (by simp)) (hci.mdifferentiableAt (by simp)),hciD]
    have hfb : Bijective (mfderiv I 𝓘(ℝ,E4) f (c.symm a)) := by
      rw [show c.symm a=p0 from c.left_inv hcp]
      exact capRelativeNormalMap_mfderiv_zero_bijective x d p
    exact ⟨fun u v h => hfb.1 h,fun w => hfb.2 w⟩
  have hgf : Bijective (fderiv ℝ g a) := by
    rw [mfderiv_eq_fderiv] at hgb
    convert hgb using 1 <;> rfl
  obtain ⟨pe,hea,heq⟩ := normed_germ_inverse hg hcnh hgf
  let pc : PartialDiffeomorph I 𝓘(ℝ,Plane × (ℝ × ℝ))
      (CapNormalSource x) (Plane × (ℝ × ℝ)) ∞ := {
    toPartialEquiv := {
      toFun := c
      invFun := c.symm
      source := c.source ∩ c ⁻¹' interior c.target
      target := interior c.target
      map_source' := fun _ h => h.2
      map_target' := by
        intro y hy
        refine ⟨c.map_target (interior_subset hy),?_⟩
        change c (c.symm y)∈interior c.target
        rwa [c.right_inv (interior_subset hy)]
      left_inv' := fun _ h => c.left_inv h.1
      right_inv' := fun _ h => c.right_inv (interior_subset h) }
    open_source := (continuousOn_extChartAt (I := I) p0).isOpen_inter_preimage
      (isOpen_extChartAt_source p0) isOpen_interior
    open_target := isOpen_interior
    contMDiffOn_toFun := contMDiffOn_extChartAt.mono (fun _ h => by
      simpa only [c,extChartAt,OpenPartialHomeomorph.extend_source] using h.1)
    contMDiffOn_invFun := hciOn.mono interior_subset }
  refine ⟨pc.trans pe,⟨⟨hcp,hai⟩,hea⟩,?_⟩
  intro q hq
  change f q=pe (c q)
  rw [←heq (c q) hq.2]
  change f q=f (c.symm (c q))
  rw [c.left_inv hq.1.1]

def capInteriorLocalDiffeoDomain : Set (CapNormalSource x) :=
  {q | IsLocalDiffeomorphAt CapNormalModel 𝓘(ℝ,E4) ∞ (capRelativeNormalFunction x d) q}

theorem capInteriorLocalDiffeoDomain_isOpen : IsOpen (capInteriorLocalDiffeoDomain x d) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  rcases hq with ⟨e,he,heq⟩
  apply Filter.mem_of_superset (e.open_source.mem_nhds he)
  intro r hr
  exact ⟨e,hr,heq⟩

def capInteriorTubeDomain : Set (CapNormalSource x) :=
  capInteriorLocalDiffeoDomain x d ∩ (capRelativeNormalFunction x d) ⁻¹' Metric.ball (0 : E4) 1

theorem capInteriorTubeDomain_isOpen : IsOpen (capInteriorTubeDomain x d) :=
  (capInteriorLocalDiffeoDomain_isOpen x d).inter
    (Metric.isOpen_ball.preimage (capRelativeNormalMap_smooth x d).continuous)

theorem capInteriorTubeDomain_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (p,0)∈capInteriorTubeDomain x d := by
  refine ⟨capRelativeNormalMap_interior_isLocalDiffeomorphAt x d p hp,?_⟩
  change capRelativeNormalMap x d p 0∈Metric.ball (0 : E4) 1
  rw [capRelativeNormalMap_axis,Metric.mem_ball,dist_zero_right]
  exact ((sourceCap x d).norm_lt_one_iff p).mpr hp

theorem capInteriorTubeDomain_isOpenMap :
    IsOpenMap ((capInteriorTubeDomain x d).domRestrict (capRelativeNormalFunction x d)) := by
  have hAll : IsLocalDiffeomorphOn CapNormalModel 𝓘(ℝ,E4) ∞
      (capRelativeNormalFunction x d) (capInteriorTubeDomain x d) := fun q => q.property.1
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (capInteriorTubeDomain_isOpen x d).isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := hAll.isLocalHomeomorphOn.map_nhds_eq p.property
  change 𝓝 (capRelativeNormalFunction x d p.val)≤
    Filter.map ((capRelativeNormalFunction x d) ∘ Subtype.val) (𝓝 p)
  rw [←Filter.map_map,hs,ht]

#print axioms capRelativeNormalMap_interior_isLocalDiffeomorphAt
#print axioms capInteriorTubeDomain_isOpenMap
end KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorLocalDiffeomorph
