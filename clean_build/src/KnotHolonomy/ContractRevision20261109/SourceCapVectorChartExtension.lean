import KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalMap

/-!
The already qualified actual scalar half-space extension is applied to
the four literal E4 coefficients. One common open neighborhood supplies
the same vector function, and then the same linear normal-map germ.
This is a proved local extension, not a supplied Whitney/Seeley premise.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceCapVectorChartExtension
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCapNormalComplement SourceActualCapRelativeNormalMap

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem exists_capVectorChartExtension (f : CapSurface x→E4)
    (hf : ContMDiff boundaryModel 𝓘(ℝ,E4) ∞ f)
    (α : OpenPartialHomeomorph (CapSurface x) HalfPlane)
    (hα : α∈IsManifold.maximalAtlas boundaryModel ∞ (CapSurface x))
    (p : CapSurface x) (hp : p∈α.source) :
    ∃ G : Plane→E4, ContDiff ℝ ∞ G ∧ ∃ U : Set Plane,
      IsOpen U ∧ boundaryModel (α p)∈U ∧
      U⊆boundaryModel.symm ⁻¹' α.target ∧
      ∀ u∈U∩range boundaryModel, G u=f (α.symm (boundaryModel.symm u)) := by
  classical
  let σ (i : Fin 4) : C^∞⟮boundaryModel,CapSurface x;𝓘(ℝ,ℝ),ℝ⟯ :=
    ⟨fun q=>f q i,(PiLp.proj 2 (fun _:Fin 4=>ℝ) i).contMDiff.comp hf⟩
  choose θ hθ U hU hpU hsub hEq using fun i:Fin 4=>
    SeifertRadialPushIn.exists_scalar_chart_extension (σ i) α hα p hp
  let G : Plane→E4 := fun u=>∑ i:Fin 4,θ i u•EuclideanSpace.single i 1
  have hG : ContDiff ℝ ∞ G := ContDiff.sum (fun i _=>(hθ i).smul contDiff_const)
  refine ⟨G,hG,⋂ i:Fin 4,U i,isOpen_iInter_of_finite hU,?_,?_,?_⟩
  · exact mem_iInter.mpr hpU
  · intro u hu
    exact hsub 0 (mem_iInter.mp hu 0)
  · intro u hu
    have h (i:Fin 4) : θ i u=f (α.symm (boundaryModel.symm u)) i :=
      hEq i u ⟨mem_iInter.mp hu.1 i,hu.2⟩
    ext i
    simp [G,h,Pi.single_apply]

theorem exists_capLinearNormalChartExtension (p : CapSurface x) :
    ∃ H : (Plane × (ℝ × ℝ))→E4, ContDiff ℝ ∞ H ∧
      ∀ᶠ q in 𝓝 p, ∀ z : ℝ × ℝ,
        H ((capSurfaceChart x d p).extend boundaryModel q,z)=capLinearNormalMap x d q z := by
  let α := capSurfaceChart x d p
  have hα := capSurfaceChart_maximal x d p
  have hp := capSurfaceChart_source x d p
  obtain ⟨A,hA,UA,hUA,hpUA,hsUA,heA⟩ := exists_capVectorChartExtension x
    (sourceCap x d).map (sourceCap x d).map.contMDiff α hα p hp
  obtain ⟨B,hB,UB,hUB,hpUB,hsUB,heB⟩ := exists_capVectorChartExtension x
    (SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d))
    (SeifertRadialPushIn.ambient_contMDiff (sourceCapSphereEmbedding x d)) α hα p hp
  obtain ⟨N,hN,UN,hUN,hpUN,hsUN,heN⟩ := exists_capVectorChartExtension x
    (capTransverse x d) (capTransverse_smooth x d) α hα p hp
  let H : (Plane × (ℝ × ℝ))→E4 := fun w=>A w.1+w.2.1•B w.1+w.2.2•N w.1
  have hH : ContDiff ℝ ∞ H := (hA.comp contDiff_fst).add
    (contDiff_snd.fst.smul (hB.comp contDiff_fst)) |>.add
      (contDiff_snd.snd.smul (hN.comp contDiff_fst))
  refine ⟨H,hH,?_⟩
  have hc : ContinuousAt (α.extend boundaryModel) p :=
    (α.contMDiffAt_extend hα hp).continuousAt
  have ha := hc.preimage_mem_nhds (hUA.mem_nhds hpUA)
  have hb := hc.preimage_mem_nhds (hUB.mem_nhds hpUB)
  have hn := hc.preimage_mem_nhds (hUN.mem_nhds hpUN)
  filter_upwards [α.open_source.mem_nhds hp,ha,hb,hn] with q hq hqa hqb hqn
  intro z
  have hh : (α.extend boundaryModel q)∈range boundaryModel := mem_range_self (α q)
  have hcq : α.symm (boundaryModel.symm (α.extend boundaryModel q))=q := by
    change α.symm (boundaryModel.symm (boundaryModel (α q)))=q
    rw [boundaryModel.left_inv,α.left_inv hq]
  dsimp only [H]
  rw [heA _ ⟨hqa,hh⟩,heB _ ⟨hqb,hh⟩,heN _ ⟨hqn,hh⟩,hcq]
  change (sourceCap x d).map q+z.1•SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) q+
    z.2•capTransverse x d q=(sourceCap x d).map q+
      (z.1•SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) q+z.2•capTransverse x d q)
  abel

#print axioms exists_capVectorChartExtension
#print axioms exists_capLinearNormalChartExtension
end KnotHolonomy.ContractRevision20261109.SourceCapVectorChartExtension
