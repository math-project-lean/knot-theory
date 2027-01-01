import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PhysicalEndHomotopy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20PrimitiveKernel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open DifferentialGeometry.Topology
variable {K : Representative} {d : ImmersedDisk K}

def actualPhysicalEndHomologyEquiv (G : Completion.Geometry d) (side : Bool) (n : ℕ) :
    integralSingularHomology n (physicalEndOpen G side) ≃ₗ[ℤ]
      integralSingularHomology n (ExteriorOpen (ASDGeometry.endKnot (K := K) side)) := by
  let p := integralSingularHomologyMap n (actualPhysicalEndProjection G side)
  let i := integralSingularHomologyMap n (actualPhysicalEndSection G side)
  have hpi : p.comp i = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp]
    have he : (actualPhysicalEndProjection G side).comp (actualPhysicalEndSection G side) =
        ContinuousMap.id (ExteriorOpen (ASDGeometry.endKnot (K := K) side)) := by
      apply ContinuousMap.ext
      intro x
      exact actualPhysicalEndProjection_section G side x
    rw [he,integralSingularHomologyMap_id]
  have hip : i.comp p = LinearMap.id := by
    have hh := integralSingularHomologyMap_homotopic n ⟨actualPhysicalEndContraction G side⟩
    rw [integralSingularHomologyMap_id,integralSingularHomologyMap_comp] at hh
    exact hh.symm
  exact { toLinearMap := p
          invFun := i
          left_inv := fun x => congrArg (fun L => L x) hip
          right_inv := fun x => congrArg (fun L => L x) hpi }

def actualPhysicalEndIntegerEquiv (G : Completion.Geometry d) (side : Bool) (anchor : Circle)
    (D : GG19Data (ASDGeometry.endKnot (K := K) side) anchor) :
    H1 (physicalEndOpen G side) ≃+ ℤ :=
  (actualPhysicalEndHomologyEquiv G side 1).toAddEquiv.trans
    (originalExteriorIntegerEquiv _ anchor D)

def actualPhysicalEndPositiveMeridianClass (G : Completion.Geometry d) (side : Bool) (anchor : Circle) :
    H1 (physicalEndOpen G side) :=
  integralSingularHomologyMap 1 (actualPhysicalEndSection G side)
    (originalExteriorPositiveMeridianClass (ASDGeometry.endKnot (K := K) side) anchor)

theorem actualPhysicalEndInteger_positive_meridian (G : Completion.Geometry d) (side : Bool)
    (anchor : Circle) (D : GG19Data (ASDGeometry.endKnot (K := K) side) anchor) :
    actualPhysicalEndIntegerEquiv G side anchor D
      (actualPhysicalEndPositiveMeridianClass G side anchor)=1 := by
  change originalExteriorIntegerEquiv _ anchor D
    ((actualPhysicalEndHomologyEquiv G side 1)
      ((actualPhysicalEndHomologyEquiv G side 1).symm
        (originalExteriorPositiveMeridianClass _ anchor)))=1
  rw [LinearEquiv.apply_symm_apply]
  exact originalExteriorInteger_positive_meridian _ anchor D

theorem actualPhysicalEndSection_original_map (G : Completion.Geometry d) (side : Bool)
    (x : ExteriorOpen (ASDGeometry.endKnot (K := K) side)) :
    (actualPhysicalEndSection G side x).val.val = ASDGeometry.openEndMap side (x.val,fixedEndTime) := rfl

theorem actualPhysicalEndProjection_original_parameter (G : Completion.Geometry d) (side : Bool)
    (q : physicalEndOpen G side) :
    (actualPhysicalEndProjection G side q).val = (physicalEndParameter G side q).1 := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualPhysicalEndHomologyEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualPhysicalEndIntegerEquiv
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20.actualPhysicalEndInteger_positive_meridian
