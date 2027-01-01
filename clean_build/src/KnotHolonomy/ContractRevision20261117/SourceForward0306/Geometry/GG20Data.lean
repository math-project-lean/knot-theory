import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CapIntegerMatching
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG20CompactTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapPositiveMeridian
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family
open Geometry.GG18 Geometry.GG19 Geometry.GG20
open DifferentialGeometry.Topology
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)

/-- The entire original exterior/end integral contract. Both physical end
carriers retain their original quotient maps. The outgoing actual cap
character is transported through its literal boundary inclusion; no
preferred-longitude or real-period/logarithm assertion is made. -/
structure GG20Data where
  boundary : ∀ side, GG19Data (ASDGeometry.endKnot (K := d.representative) side) anchor
  exterior_integer : ∀ side, H1 (ExteriorOpen (ASDGeometry.endKnot (K := d.representative) side)) ≃+ ℤ
  exterior_integer_actual : ∀ side, exterior_integer side = originalExteriorIntegerEquiv _ anchor (boundary side)
  exterior_positive : ∀ side, exterior_integer side (originalExteriorPositiveMeridianClass _ anchor)=1
  exterior_primitive : ∀ side z, z=exterior_integer side z • originalExteriorPositiveMeridianClass _ anchor
  compact_integer : ∀ side, H1 (KnotExterior.Exterior (ASDGeometry.endKnot (K := d.representative) side)) ≃+ ℤ
  compact_integer_actual : ∀ side, compact_integer side = actualCompactExteriorIntegerEquiv _ anchor (boundary side)
  compact_positive : ∀ side, compact_integer side (originalCompactPositiveMeridianClass _ anchor)=1
  physical_product : ∀ side, physicalEndOpen S.completion side ≃ₜ ActualPuncturedEndSource (K := d.representative) side
  physical_product_actual : ∀ side, physical_product side=actualPhysicalEndProduct S.completion side
  physical_homotopy : ∀ side, (ContinuousMap.id (physicalEndOpen S.completion side)).Homotopy
    ((actualPhysicalEndSection S.completion side).comp (actualPhysicalEndProjection S.completion side))
  physical_homotopy_fixed : ∀ side t q, physical_homotopy side
    (t,actualPhysicalEndSection S.completion side q)=actualPhysicalEndSection S.completion side q
  physical_section_projection : ∀ side q, actualPhysicalEndProjection S.completion side
    (actualPhysicalEndSection S.completion side q)=q
  physical_section_original : ∀ side q, (actualPhysicalEndSection S.completion side q).val.val=
    ASDGeometry.openEndMap side (q.val,fixedEndTime)
  physical_projection_original : ∀ side q, (actualPhysicalEndProjection S.completion side q).val=
    (physicalEndParameter S.completion side q).1
  physical_integer : ∀ side, H1 (physicalEndOpen S.completion side) ≃+ ℤ
  physical_integer_actual : ∀ side, physical_integer side=actualPhysicalEndIntegerEquiv S.completion side anchor (boundary side)
  physical_positive : ∀ side, physical_integer side (actualPhysicalEndPositiveMeridianClass S.completion side anchor)=1
  cap_character : H1 (ExteriorOpen d.representative) →+ ℤ
  cap_character_actual : cap_character=actualBoundaryCapH1 x d
  cap_character_loop : ∀ γ : Path (capNativeMeridian x d 1 1) (capNativeMeridian x d 1 1),
    cap_character (loopClassZ γ)=Multiplicative.toAdd
      (originalBoundaryCapInteger x d (capNativeMeridian x d 1 1) (FundamentalGroup.fromPath ⟦γ⟧))
  cap_character_eq : cap_character=(exterior_integer true).toAddMonoidHom
  physical_cap_character_eq : cap_character.comp
    (integralSingularHomologyMap 1 (actualPhysicalEndProjection S.completion true)).toAddMonoidHom =
    (physical_integer true).toAddMonoidHom

def GG20Data.ofOriginal (D : ∀ side, GG19Data (ASDGeometry.endKnot (K := d.representative) side) anchor) :
    GG20Data x d S anchor where
  boundary := D
  exterior_integer := fun side => originalExteriorIntegerEquiv _ anchor (D side)
  exterior_integer_actual := fun _ => rfl
  exterior_positive := fun side => originalExteriorInteger_positive_meridian _ anchor (D side)
  exterior_primitive := fun side => originalExterior_positive_meridian_spans _ anchor (D side)
  compact_integer := fun side => actualCompactExteriorIntegerEquiv _ anchor (D side)
  compact_integer_actual := fun _ => rfl
  compact_positive := fun side => actualCompactExteriorInteger_positive_meridian _ anchor (D side)
  physical_product := actualPhysicalEndProduct S.completion
  physical_product_actual := fun _ => rfl
  physical_homotopy := actualPhysicalEndContraction S.completion
  physical_homotopy_fixed := actualPhysicalEndContraction_fixed S.completion
  physical_section_projection := actualPhysicalEndProjection_section S.completion
  physical_section_original := actualPhysicalEndSection_original_map S.completion
  physical_projection_original := actualPhysicalEndProjection_original_parameter S.completion
  physical_integer := fun side => actualPhysicalEndIntegerEquiv S.completion side anchor (D side)
  physical_integer_actual := fun _ => rfl
  physical_positive := fun side => actualPhysicalEndInteger_positive_meridian S.completion side anchor (D side)
  cap_character := actualBoundaryCapH1 x d
  cap_character_actual := rfl
  cap_character_loop := integerCharacterOnH1_loop (capNativeMeridian x d 1 1)
    (originalBoundaryCapInteger x d (capNativeMeridian x d 1 1))
  cap_character_eq := actualBoundaryCapH1_eq_original_integer x d anchor (D true)
  physical_cap_character_eq := by
    rw [actualBoundaryCapH1_eq_original_integer x d anchor (D true)]
    rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG20Data.ofOriginal
