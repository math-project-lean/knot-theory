import KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryRibbon
import KnotHolonomy.ContractRevision20261109.SourceSmoothFullChartInverse

/-!
Actual two-sided local open sphere coordinates at every point of the SAME
knot, generated from the cap flow and the existing original coorientation.
These local coordinates use the actual full source and target charts and
the proved derivative, not an added collar/open-map premise.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryLocalTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualSphereBoundaryExtension SourceSphereBoundaryRibbon SourceSmoothFullChartInverse

abbrev BoundaryRibbonVector := (EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ

local instance : ChartedSpace BoundaryRibbonVector SphereBoundaryRibbonSource :=
  inferInstanceAs (ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ) ℝ)
    SphereBoundaryRibbonSource)

theorem sphereBoundaryRibbonModel_eq : SphereBoundaryRibbonModel=𝓘(ℝ,BoundaryRibbonVector) := by
  simp only [SphereBoundaryRibbonModel,SphereBoundaryTimeModel,←modelWithCornersSelf_prod]

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem sphereBoundaryRibbon_zero_isLocalDiffeomorphAt (k : Circle) :
    IsLocalDiffeomorphAt SphereBoundaryRibbonModel (𝓡 3) ∞
      (sphereBoundaryRibbon x d) ((k,0),0) := by
  let : Fact (Module.finrank ℝ ℂ=1+1) := Complex.finrank_real_complex_fact
  let : Fact (Module.finrank ℝ E4=3+1) := ⟨finrank_euclideanSpace_fin⟩
  let : IsManifold SphereBoundaryTimeModel ∞ (Circle × ℝ) := IsManifold.prod Circle ℝ
  let : IsManifold 𝓘(ℝ,BoundaryRibbonVector) ∞ SphereBoundaryRibbonSource := by
    rw [←sphereBoundaryRibbonModel_eq]
    exact IsManifold.prod (Circle × ℝ) ℝ
  rw [sphereBoundaryRibbonModel_eq]
  let q : SphereBoundaryRibbonSource := ((k,0),0)
  let c : OpenPartialHomeomorph SphereBoundaryRibbonSource BoundaryRibbonVector :=
    chartAt BoundaryRibbonVector q
  let e : OpenPartialHomeomorph S3 (EuclideanSpace ℝ (Fin 3)) :=
    chartAt (EuclideanSpace ℝ (Fin 3)) (sphereBoundaryRibbon x d q)
  have hcT : c.target=univ := by
    change (((stereographic' (E:=ℂ) 1 (-k)).prod (OpenPartialHomeomorph.refl ℝ)).prod
      (OpenPartialHomeomorph.refl ℝ)).target=univ
    simp
  have heT : e.target=univ := by
    change (stereographic' 3 (-(sphereBoundaryRibbon x d q))).target=univ
    simp
  have hf : ContMDiffOn 𝓘(ℝ,BoundaryRibbonVector) (𝓡 3) ∞
      (sphereBoundaryRibbon x d) (sphereBoundaryRibbonSmoothDomain x d) := by
    simpa only [←sphereBoundaryRibbonModel_eq] using sphereBoundaryRibbon_smoothOn x d
  have hb : Bijective (mfderiv 𝓘(ℝ,BoundaryRibbonVector) (𝓡 3) (sphereBoundaryRibbon x d) q) := by
    rw [←sphereBoundaryRibbonModel_eq]
    exact sphereBoundaryRibbon_zero_derivative_bijective x d k
  exact localDiffeomorphAt_of_full_charts (sphereBoundaryRibbon x d)
    (sphereBoundaryRibbonSmoothDomain x d) (sphereBoundaryRibbonSmoothDomain_isOpen x d)
    hf q (sphereBoundaryRibbonSmoothDomain_zero x d k) hb c e hcT heT
    (mem_chart_source BoundaryRibbonVector q)
    (mem_chart_source (EuclideanSpace ℝ (Fin 3)) (sphereBoundaryRibbon x d q))
    contMDiffOn_chart contMDiffOn_chart_symm contMDiffOn_chart contMDiffOn_chart_symm

def boundaryRibbonLocalDomain : Set SphereBoundaryRibbonSource :=
  {q | IsLocalDiffeomorphAt SphereBoundaryRibbonModel (𝓡 3) ∞ (sphereBoundaryRibbon x d) q}

theorem boundaryRibbonLocalDomain_isOpen : IsOpen (boundaryRibbonLocalDomain x d) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨e,he,heq⟩ := hq
  apply Filter.mem_of_superset (e.open_source.mem_nhds he)
  intro r hr
  exact ⟨e,hr,heq⟩

theorem boundaryRibbonLocalDomain_zero (k : Circle) :
    ((k,0),0)∈boundaryRibbonLocalDomain x d :=
  sphereBoundaryRibbon_zero_isLocalDiffeomorphAt x d k

#print axioms sphereBoundaryRibbon_zero_isLocalDiffeomorphAt
#print axioms boundaryRibbonLocalDomain_isOpen
end KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryLocalTube
