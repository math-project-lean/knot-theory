import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01InwardField
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

def modelHalfspaceInwardSection (q : EuclideanHalfSpace 4) :
    TangentBundle (modelWithCornersEuclideanHalfSpace 4) (EuclideanHalfSpace 4) :=
  (tangentBundleModelSpaceHomeomorph (modelWithCornersEuclideanHalfSpace 4)).symm
    ⟨q,WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)⟩

theorem modelHalfspaceInwardSection_smooth :
    ContMDiff (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4).tangent ∞
      modelHalfspaceInwardSection := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := I.tangent
  let e : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single (0 : Fin 4) 1)
  have hg : ContMDiff I (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) ∞
      (fun q => (I q,e)) := I.contMDiff.prodMk_space contMDiff_const
  have hh := (J.contMDiffOn_symm (n := ∞)).comp hg.contMDiffOn
    (s := Set.univ) (fun q _ => ⟨⟨q,e⟩,rfl⟩)
  have hglob := contMDiffOn_univ.mp hh
  have hpair : ContMDiff (M' := ModelProd (EuclideanHalfSpace 4) (EuclideanSpace ℝ (Fin 4))) I J ∞ (fun q : EuclideanHalfSpace 4 => (⟨q,e⟩ : ModelProd (EuclideanHalfSpace 4) (EuclideanSpace ℝ (Fin 4)))) := by
    convert hglob using 1
    funext q
    change (q,e) = (I.symm (I q),e)
    congr 1
    exact (I.left_inv q).symm
  exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair

def actualLocalInwardBundleMap (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    CapFilledCarrier x d n → TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let e := chartAt (EuclideanHalfSpace 4) i.val.val
  exact fun p => tangentMapWithin (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
    e.symm e.target (modelHalfspaceInwardSection (e p))

theorem actualLocalInwardBundleMap_base (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) (p : CapFilledCarrier x d n)
    (hp : p ∈ actualBoundaryChartSource x d n hn i) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (actualLocalInwardBundleMap x d n hn i p).proj = p := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  change (chartAt (EuclideanHalfSpace 4) i.val.val).symm ((chartAt (EuclideanHalfSpace 4) i.val.val) p) = p
  exact (chartAt (EuclideanHalfSpace 4) i.val.val).left_inv hp

theorem actualLocalInwardBundleMap_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
    ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4).tangent ∞
      (actualLocalInwardBundleMap x d n hn i) (actualBoundaryChartSource x d n hn i) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  have he := contMDiffOn_chart (I := modelWithCornersEuclideanHalfSpace 4) (n := ∞) (x := i.val.val)
  have hs := modelHalfspaceInwardSection_smooth.comp_contMDiffOn he
  apply (actualInverseBoundaryChart_tangentMap_smooth x d n hn i).comp hs
  intro p hp
  change (chartAt (EuclideanHalfSpace 4) i.val.val) p ∈ (chartAt (EuclideanHalfSpace 4) i.val.val).target
  exact (chartAt (EuclideanHalfSpace 4) i.val.val).map_source hp
theorem totalSpace_transport_eq {B F : Type*} {V : B → Type*}
    (z : Bundle.TotalSpace F V) (p : B) (h : z.proj = p) :
    (⟨p,h ▸ z.snd⟩ : Bundle.TotalSpace F V) = z := by
  cases h
  rfl

def actualLocalInwardVector (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (p : CapFilledCarrier x d n) → TangentSpace (modelWithCornersEuclideanHalfSpace 4) p := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  exact fun p => if hp : p ∈ actualBoundaryChartSource x d n hn i then
    (actualLocalInwardBundleMap_base x d n hn i p hp) ▸ (actualLocalInwardBundleMap x d n hn i p).snd else 0

theorem actualLocalInwardVector_section_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
    ContMDiffOn (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4).tangent ∞
      (fun p => (⟨p,actualLocalInwardVector x d n hn i p⟩ : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n)))
      (actualBoundaryChartSource x d n hn i) := by
  classical
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  apply (actualLocalInwardBundleMap_smooth x d n hn i).congr
  intro p hp
  simp only [actualLocalInwardVector, dif_pos hp]
  exact totalSpace_transport_eq _ p (actualLocalInwardBundleMap_base x d n hn i p hp)

def actualWeightedInwardSection (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
    ContMDiffSection (modelWithCornersEuclideanHalfSpace 4) (EuclideanSpace ℝ (Fin 4)) ∞
      (TangentSpace (modelWithCornersEuclideanHalfSpace 4) : CapFilledCarrier x d n → Type) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  refine ⟨fun p => (actualBoundaryPartition x d n hn i) p • actualLocalInwardVector x d n hn i p, ?_⟩
  intro p
  by_cases hp : p ∈ actualBoundaryChartSource x d n hn i
  · exact (actualBoundaryPartition x d n hn i).contMDiff.contMDiffAt.smul_section
      (((actualLocalInwardVector_section_smooth x d n hn i) p hp).contMDiffAt
        ((SourceCapFilledChartedSpace.capFilledChartAt x d n hn i.val.val).open_source.mem_nhds hp))
  · have hnots : p ∉ tsupport (actualBoundaryPartition x d n hn i) :=
      fun h => hp (actualBoundaryPartition_subordinate x d n hn i h)
    let zeroSect : ContMDiffSection (modelWithCornersEuclideanHalfSpace 4) (EuclideanSpace ℝ (Fin 4)) ∞
      (TangentSpace (modelWithCornersEuclideanHalfSpace 4) : CapFilledCarrier x d n → Type) := 0
    apply zeroSect.contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (actualBoundaryPartition x d n hn i)).isOpen_compl.mem_nhds hnots] with q hq
    have hw : (actualBoundaryPartition x d n hn i) q = 0 := by
      by_contra h
      exact hq (subset_closure h)
    simp [hw, zeroSect]

/-- Actual globally smooth finite sum on unchanged native F. Positivity and
normalization are subsequent results, not fields postulated in this constructor. -/
def actualInwardPreSection (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
    ContMDiffSection (modelWithCornersEuclideanHalfSpace 4) (EuclideanSpace ℝ (Fin 4)) ∞
      (TangentSpace (modelWithCornersEuclideanHalfSpace 4) : CapFilledCarrier x d n → Type) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  exact ∑ i : ActualBoundaryChartIndex x d n hn, actualWeightedInwardSection x d n hn i

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.modelHalfspaceInwardSection_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualLocalInwardBundleMap_base
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualLocalInwardBundleMap_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualWeightedInwardSection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualInwardPreSection
