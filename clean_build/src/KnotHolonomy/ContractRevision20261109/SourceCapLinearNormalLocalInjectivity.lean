import KnotHolonomy.ContractRevision20261109.SourceCapVectorChartExtension
import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorInjectivity

/-!
Local injectivity of the actual generated linear normal map at every
original cap point, including its boundary. The full normed extension is
supplied by the preceding actual scalar-to-vector construction. An
ordinary inverse theorem is applied to that extension only; the original
half-plane source remains the same restricted source.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceCapLinearNormalLocalInjectivity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.DiagramEquivalence (exists_smooth_inverse_chart)
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapNormalComplement SourceActualCapRelativeNormalMap SourceCapVectorChartExtension

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev LinearNormalModel := boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)

theorem capLinearNormalMap_mvfderiv_zero (p : CapSurface x)
    (w : TangentSpace LinearNormalModel (p,(0:ℝ × ℝ))) :
    mvfderiv LinearNormalModel (fun q:CapSurface x × (ℝ × ℝ)=>capLinearNormalMap x d q.1 q.2)
      (p,0) w=mvfderiv boundaryModel (sourceCap x d).map p w.1+capNormalFrame x d p w.2 := by
  change mfderiv LinearNormalModel 𝓘(ℝ,E4)
    (fun q:CapSurface x × (ℝ × ℝ)=>capLinearNormalMap x d q.1 q.2) (p,0) w=_
  rw [mfderiv_prod_eq_add_apply ((capLinearNormalMap_smooth x d (p,0)).mdifferentiableAt (by simp))]
  have hz : (fun q:CapSurface x=>capLinearNormalMap x d q 0)=(sourceCap x d).map := by
    funext q
    simp [capLinearNormalMap]
  rw [hz]
  have hf : mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E4) (capLinearNormalMap x d p) 0=capNormalFrame x d p := by
    rw [mfderiv_eq_fderiv,(capLinearNormalMap_hasFDerivAt x d p).fderiv]
    rfl
  rw [hf]
  rfl

theorem capLinearNormalMap_mfderiv_zero_bijective (p : CapSurface x) :
    Bijective (mfderiv LinearNormalModel 𝓘(ℝ,E4)
      (fun q:CapSurface x × (ℝ × ℝ)=>capLinearNormalMap x d q.1 q.2) (p,0)) := by
  have he : mfderiv LinearNormalModel 𝓘(ℝ,E4)
      (fun q:CapSurface x × (ℝ × ℝ)=>capLinearNormalMap x d q.1 q.2) (p,0)=
      capTotalDerivative x d p := by
    ext w
    exact capLinearNormalMap_mvfderiv_zero x d p w
  rw [he]
  exact capTotalDerivative_bijective x d p

theorem capLinearNormalMap_zero_locally_injective (p : CapSurface x) :
    ∃ U : Set (CapSurface x × (ℝ × ℝ)), IsOpen U ∧ (p,0)∈U ∧
      InjOn (fun q:CapSurface x × (ℝ × ℝ)=>capLinearNormalMap x d q.1 q.2) U := by
  let α := capSurfaceChart x d p
  let E := Plane × (ℝ × ℝ)
  let p0 : CapSurface x × (ℝ × ℝ) := (p,0)
  let c : (CapSurface x × (ℝ × ℝ))→E := fun q=>(α.extend boundaryModel q.1,q.2)
  let f : (CapSurface x × (ℝ × ℝ))→E4 := fun q=>capLinearNormalMap x d q.1 q.2
  obtain ⟨H,hH,hread⟩ := exists_capLinearNormalChartExtension x d p
  have hα := α.contMDiffAt_extend (capSurfaceChart_maximal x d p) (capSurfaceChart_source x d p)
  have hc0 : ContMDiffAt LinearNormalModel 𝓘(ℝ,Plane) ∞
      (fun q:CapSurface x × (ℝ × ℝ)=>α.extend boundaryModel q.1) p0 :=
    hα.comp p0 contMDiffAt_fst
  have hc : ContMDiffAt LinearNormalModel 𝓘(ℝ,E) ∞ c p0 := by
    simpa [c,Function.comp_def,Pi.add_def] using
      ((ContinuousLinearMap.inl ℝ Plane (ℝ × ℝ)).contDiff.contMDiff.contMDiffAt.comp p0 hc0).add
        ((ContinuousLinearMap.inr ℝ Plane (ℝ × ℝ)).contDiff.contMDiff.contMDiffAt.comp p0 contMDiffAt_snd)
  have hgerm : H ∘ c=ᶠ[𝓝 p0] f := by
    filter_upwards [(continuous_fst.tendsto p0).eventually hread] with q hq
    exact hq q.2
  have hD := hgerm.mfderiv_eq (I:=LinearNormalModel) (I':=𝓘(ℝ,E4))
  rw [mfderiv_comp p0 (hH.contMDiff.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))] at hD
  have hscomp : Surjective ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E4) H (c p0)).comp
      (mfderiv LinearNormalModel 𝓘(ℝ,E) c p0)) := by
    rw [hD]
    exact (capLinearNormalMap_mfderiv_zero_bijective x d p).2
  have hs : Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E4) H (c p0)) := Surjective.of_comp hscomp
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ,E) (c p0))=
      Module.finrank ℝ (TangentSpace 𝓘(ℝ,E4) (H (c p0))) := by
    rw [(tangentSpaceCastModel 𝓘(ℝ,E) (c p0)).toLinearEquiv.finrank_eq,
      (tangentSpaceCastModel 𝓘(ℝ,E4) (H (c p0))).toLinearEquiv.finrank_eq]
    simp [E,Plane,E4,KnotHolonomy.Unknotting.SphereChart.E4]
  have hbij : Bijective (fderiv ℝ H (c p0)) := by
    have hb : Bijective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E4) H (c p0)) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs,hs⟩
    rw [mfderiv_eq_fderiv] at hb
    convert hb using 1 <;> rfl
  let L : E ≃L[ℝ] E4 :=
    (LinearEquiv.ofBijective (fderiv ℝ H (c p0)).toLinearMap hbij).toContinuousLinearEquiv
  have hHD : HasFDerivAt H (L:E →L[ℝ] E4) (c p0) :=
    (hH.differentiable (by simp) (c p0)).hasFDerivAt
  obtain ⟨e,he,he0,hes,het⟩ := exists_smooth_inverse_chart hH L hHD
  have ha : ∀ᶠ q:CapSurface x × (ℝ × ℝ) in 𝓝 p0,q.1∈α.source :=
    (continuous_fst.tendsto p0).eventually
      (α.open_source.mem_nhds (capSurfaceChart_source x d p))
  have heN := hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he0)
  have hgood : {q:CapSurface x × (ℝ × ℝ) | q.1∈α.source ∧ c q∈e.source ∧ H (c q)=f q}∈𝓝 p0 := by
    filter_upwards [ha,heN,hgerm] with q hqa hqe hqv
    exact ⟨hqa,hqe,hqv⟩
  obtain ⟨U,hUsub,hU,hpU⟩ := mem_nhds_iff.mp hgood
  refine ⟨U,hU,hpU,?_⟩
  intro q hq r hr hqr
  have hq' := hUsub hq
  have hr' := hUsub hr
  have heq : c q=c r := e.injOn hq'.2.1 hr'.2.1 (by
    rw [he,he,hq'.2.2,hr'.2.2]
    exact hqr)
  have h1 : q.1=r.1 := (α.extend boundaryModel).injOn
    (by simpa only [OpenPartialHomeomorph.extend_source] using hq'.1)
    (by simpa only [OpenPartialHomeomorph.extend_source] using hr'.1)
    (congrArg Prod.fst heq)
  have h2 : q.2=r.2 := congrArg (fun z:E=>z.2) heq
  exact Prod.ext h1 h2

#print axioms capLinearNormalMap_zero_locally_injective
end KnotHolonomy.ContractRevision20261109.SourceCapLinearNormalLocalInjectivity
