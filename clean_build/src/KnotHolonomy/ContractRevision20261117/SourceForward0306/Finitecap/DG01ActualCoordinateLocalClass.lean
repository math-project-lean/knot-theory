import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualLocalOrientationSquare
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08SmoothFirstCopyTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "IC" => modelWithCornersEuclideanHalfSpace 4
abbrev chartCoordDom (p : CapFilledCarrier x d n) : Set (EuclideanSpace ℝ (Fin 4)) :=
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    (extChartAt IC p).target ∩ {z | 0 < z.ofLp 0}
abbrev capChartDomain (p : CapFilledCarrier x d n) :=
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  (chartAt (EuclideanHalfSpace 4) p).source ∩ (actualBoundary x d n hn)ᶜ
abbrev cpPt (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) : capChartDomain x d n hn p :=
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    ⟨p,mem_chart_source _ _,hp⟩
abbrev localCoordOrigin (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :=
    actualInteriorChartHomeomorph x d n hn p (cpPt x d n hn p hp)
abbrev nativeLocalPointPair (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :=
    TopPair.ofSubset (X := TopCat.of (chartCoordDom x d n hn p)) ({localCoordOrigin x d n hn p hp}ᶜ)

def coordToCap (p : CapFilledCarrier x d n) :
    TopCat.of (chartCoordDom x d n hn p) ⟶ capTop x d n :=
  TopCat.ofHom ⟨fun u => ((actualInteriorChartHomeomorph x d n hn p).symm u).val,
    continuous_subtype_val.comp (actualInteriorChartHomeomorph x d n hn p).symm.continuous⟩

def coordCapLocalMap (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :
    nativeLocalPointPair x d n hn p hp ⟶ capPointPair x d n p :=
  TopPair.ofSubsetMap (coordToCap x d n hn p) (fun u hu h => by
    apply hu
    apply (actualInteriorChartHomeomorph x d n hn p).symm.injective
    rw [Homeomorph.symm_apply_apply]
    exact Subtype.ext h)

def coordDoubleLocalMap (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) :=
  coordCapLocalMap x d n hn p hp ≫ firstCopyLocalPair x d n hn p

/-- The independently defined original double interior coordinate, not merely the
composite pair map, sends this actual map of punctured neighborhoods to the same
coordinate element (followed by the original tangent/normal splitting). -/
theorem actual_double_coord_readback (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn)
    (z : chartCoordDom x d n hn p) :
    actualDoubleInteriorChart x d n hn true p
      ((coordDoubleLocalMap x d n hn p hp).right z) = tangentNormalSplit4 z.val := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let E := actualInteriorChartHomeomorph x d n hn p
  have h := actualDoubleInteriorChart_forward x d n hn true p (E.symm z).val (E.symm z).property
  have v : extChartAt IC p (E.symm z).val = z.val := congrArg Subtype.val (E.apply_symm_apply z)
  exact h.trans (congrArg tangentNormalSplit4 v)

theorem local_coordinate_class_match (p : CapFilledCarrier x d n) (hp : p ∉ actualBoundary x d n hn) (k : ℕ)
    (a : (TopPair.singularHomologyFunctor coeff k).obj (nativeLocalPointPair x d n hn p hp)) :
    (TopPair.singularHomologyMap (firstCopyLocalPair x d n hn p) coeff k).hom
      ((TopPair.singularHomologyMap (coordCapLocalMap x d n hn p hp) coeff k).hom a) =
    (TopPair.singularHomologyMap (coordDoubleLocalMap x d n hn p hp) coeff k).hom a :=
  (ConcreteCategory.congr_hom ((TopPair.singularHomologyFunctor coeff k).map_comp
    (coordCapLocalMap x d n hn p hp) (firstCopyLocalPair x d n hn p)) a).symm

#print axioms actual_double_coord_readback
#print axioms local_coordinate_class_match
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
