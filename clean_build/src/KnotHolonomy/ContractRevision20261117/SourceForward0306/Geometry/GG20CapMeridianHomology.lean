import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CapPositiveProjection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family KnotBoundaryTorus
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapPositiveMeridian
open DifferentialGeometry.Topology

theorem actual_overlap_exterior_normalize (K : Representative) (anchor : Circle)
    (D : GG18Data K anchor) (z : H1 (Overlap K)) :
    integralSingularHomologyMap 1 (overlapToExterior K) z =
      torusExteriorMap K (integralSingularHomologyMap 1 (overlapProjection K) z) := by
  have hh := integralSingularHomologyMap_homotopic 1 ⟨D.overlap_homotopy⟩
  rw [integralSingularHomologyMap_id,integralSingularHomologyMap_comp] at hh
  have hz := congrArg (fun L => L z) hh
  change z = integralSingularHomologyMap 1 (torusInOverlap K)
    (integralSingularHomologyMap 1 (overlapProjection K) z) at hz
  have he := congrArg (integralSingularHomologyMap 1 (overlapToExterior K)) hz
  unfold torusExteriorMap
  rw [integralSingularHomologyMap_comp]
  exact he

theorem actualCapMeridian_homology_positive (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (k : Circle) :
    integralSingularHomologyMap 1 (capNativeMeridian x d k) positiveCircleClass =
      originalExteriorPositiveMeridianClass d.representative k := by
  have hm : (overlapProjection d.representative).comp (actualCapMeridianOverlap x d k)=
      (meridianCircle k).comp (positiveCirclePhase (actualCapPositivePhase x d k)) := by
    apply ContinuousMap.ext
    intro c
    exact actualCapMeridianOverlap_projection x d k c
  have h := actual_overlap_exterior_normalize d.representative k (GG18Data.ofKnot d.representative k)
    (integralSingularHomologyMap 1 (actualCapMeridianOverlap x d k) positiveCircleClass)
  have ho : (overlapToExterior d.representative).comp (actualCapMeridianOverlap x d k)=
      capNativeMeridian x d k := actualCapMeridianOverlap_original x d k
  have lhs := congrArg (fun L => L positiveCircleClass)
    (integralSingularHomologyMap_comp 1 (actualCapMeridianOverlap x d k) (overlapToExterior d.representative))
  rw [ho] at lhs
  change integralSingularHomologyMap 1 (capNativeMeridian x d k) positiveCircleClass =
    integralSingularHomologyMap 1 (overlapToExterior d.representative)
      (integralSingularHomologyMap 1 (actualCapMeridianOverlap x d k) positiveCircleClass) at lhs
  have ht := integralSingularHomologyMap_comp 1 (actualCapMeridianOverlap x d k)
    (overlapProjection d.representative)
  rw [hm,integralSingularHomologyMap_comp,positiveCirclePhase_homology] at ht
  have hv := congrArg (fun L => L positiveCircleClass) ht
  change integralSingularHomologyMap 1 (meridianCircle k) positiveCircleClass =
    integralSingularHomologyMap 1 (overlapProjection d.representative)
      (integralSingularHomologyMap 1 (actualCapMeridianOverlap x d k) positiveCircleClass) at hv
  exact lhs.trans (h.trans (congrArg (torusExteriorMap d.representative) hv.symm))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualCapMeridian_homology_positive
