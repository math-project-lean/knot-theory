import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryInjectivity

/-!
The actual relative normal map is locally injective at every interior point
of its original zero section.  The inverse theorem is applied only after
proving that the actual inverse half-plane chart is smooth on a genuine
Euclidean neighborhood of this interior point and computing its derivative.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorInjectivity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.DiagramEquivalence (exists_smooth_inverse_chart)
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRelativeNormalMap SourceActualCapBoundaryInjectivity

private theorem normed_local_injectivity
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {g : A → B} {a : A} {U : Set A}
    (hg : ContDiffOn ℝ ∞ g U) (ha : U∈𝓝 a)
    (hbij : Bijective (fderiv ℝ g a)) :
    ∃ V : Set A, IsOpen V ∧ a∈V ∧ InjOn g V := by
  let L : A ≃L[ℝ] B :=
    (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap hbij).toContinuousLinearEquiv
  obtain ⟨G,hG,-,hGg⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional ha
  have hGD : HasFDerivAt G (L : A →L[ℝ] B) a := by
    have hh := (hG.differentiable (by simp) a).hasFDerivAt
    rw [hGg.fderiv_eq] at hh
    exact hh
  obtain ⟨e,he,hea,hes,het⟩ := exists_smooth_inverse_chart hG L hGD
  obtain ⟨W,hWsub,hWopen,haW⟩ := mem_nhds_iff.mp hGg
  refine ⟨e.source∩W,e.open_source.inter hWopen,⟨hea,haW⟩,?_⟩
  intro u hu v hv huv
  apply e.injOn hu.1 hv.1
  rw [he,he,hWsub hu.2,hWsub hv.2]
  exact huv

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capRelativeNormalMap_interior_locally_injective (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) :
    ∃ U : Set (CapSurface x × (ℝ × ℝ)), IsOpen U ∧ (p,0)∈U ∧
      InjOn (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) U := by
  let I := boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)
  let p0 : CapSurface x × (ℝ × ℝ) := (p,0)
  let c := extChartAt I p0
  let a := c p0
  let f : CapSurface x × (ℝ × ℝ) → E4 := fun q => capRelativeNormalMap x d q.1 q.2
  let g : Plane × (ℝ × ℝ) → E4 := f ∘ c.symm
  have hp0 : I.IsInteriorPoint p0 := by
    change p0∈I.interior (CapSurface x × (ℝ × ℝ))
    rw [ModelWithCorners.interior_prod]
    refine ⟨hp,?_⟩
    change (𝓘(ℝ,ℝ × ℝ)).IsInteriorPoint (0 : ℝ × ℝ)
    simp [ModelWithCorners.isInteriorPoint_iff,extChartAt]
  have hcp : p0∈c.source := mem_extChartAt_source p0
  have hct : a∈c.target := c.map_source hcp
  have hcnh : c.target∈𝓝 a := mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hp0)
  have hciOn : ContMDiffOn 𝓘(ℝ,Plane × (ℝ × ℝ)) I ∞ c.symm c.target :=
    contMDiffOn_extChartAt_symm p0
  have hci : ContMDiffAt 𝓘(ℝ,Plane × (ℝ × ℝ)) I ∞ c.symm a :=
    hciOn.contMDiffAt hcnh
  have hf : ContMDiff I 𝓘(ℝ,E4) ∞ f := capRelativeNormalMap_smooth x d
  have hfOn : ContMDiffOn I 𝓘(ℝ,E4) ∞ f univ := hf.contMDiffOn
  have hg : ContDiffOn ℝ ∞ g c.target :=
    (hfOn.comp hciOn (fun _ _ => mem_univ _)).contDiffOn
  have hciD : mfderiv 𝓘(ℝ,Plane × (ℝ × ℝ)) I c.symm a =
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
  obtain ⟨V,hV,hVa,hVi⟩ := normed_local_injectivity hg hcnh hgf
  have hsource : c.source∈𝓝 p0 := by
    simpa only [c,extChartAt,OpenPartialHomeomorph.extend_source] using
      (chartAt (ModelProd HalfPlane (ℝ × ℝ)) p0).open_source.mem_nhds
        (mem_chart_source (ModelProd HalfPlane (ℝ × ℝ)) p0)
  have hgood : {q : CapSurface x × (ℝ × ℝ) | q∈c.source ∧ c q∈V}∈𝓝 p0 :=
    inter_mem hsource ((continuousAt_extChartAt (I := I) p0).preimage_mem_nhds (hV.mem_nhds hVa))
  obtain ⟨U,hUsub,hU,hpU⟩ := mem_nhds_iff.mp hgood
  refine ⟨U,hU,hpU,?_⟩
  intro q hq r hr heq
  have hq' := hUsub hq
  have hr' := hUsub hr
  apply c.injOn hq'.1 hr'.1
  apply hVi hq'.2 hr'.2
  change f (c.symm (c q))=f (c.symm (c r))
  rw [c.left_inv hq'.1,c.left_inv hr'.1]
  exact heq

theorem capRelativeNormalMap_zero_locally_injective (p : CapSurface x) :
    ∃ U : Set (CapSurface x × (ℝ × ℝ)), IsOpen U ∧ (p,0)∈U ∧
      InjOn (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalMap x d q.1 q.2) U := by
  rcases boundaryModel.isInteriorPoint_or_isBoundaryPoint p with hp|hp
  · exact capRelativeNormalMap_interior_locally_injective x d p hp
  · exact capRelativeNormalMap_boundary_locally_injective x d p hp

#print axioms capRelativeNormalMap_interior_locally_injective
#print axioms capRelativeNormalMap_zero_locally_injective
end KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorInjectivity
