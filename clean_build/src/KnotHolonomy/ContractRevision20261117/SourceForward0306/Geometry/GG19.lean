import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18ConsumerGG19
import Mathlib.Algebra.Module.NatInt
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family KnotBoundaryTorus
open DifferentialGeometry.Topology

def overlapH1EquivTorus (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    integralSingularHomology 1 (Overlap K) ≃ₗ[ℤ] integralSingularHomology 1 TorusSource := by
  let p := integralSingularHomologyMap 1 (overlapProjection K)
  let i := integralSingularHomologyMap 1 (torusInOverlap K)
  have hpi : p.comp i = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp]
    have he : (overlapProjection K).comp (torusInOverlap K) = ContinuousMap.id TorusSource := by
      apply ContinuousMap.ext
      intro s
      exact D.torus_projection_section s
    rw [he,integralSingularHomologyMap_id]
  have hip : i.comp p = LinearMap.id := by
    have hh := integralSingularHomologyMap_homotopic 1 ⟨D.overlap_homotopy⟩
    rw [integralSingularHomologyMap_id,integralSingularHomologyMap_comp] at hh
    exact hh.symm
  exact { toLinearMap := p
          invFun := i
          left_inv := fun x => congrArg (fun L => L x) hip
          right_inv := fun x => congrArg (fun L => L x) hpi }

abbrev H1 (X : Type) [TopologicalSpace X] := integralSingularHomology 1 X

def exteriorInSphere (K : Representative) : C(ExteriorOpen K,S3) :=
  ⟨Subtype.val,continuous_subtype_val⟩
def tubeInSphere (K : Representative) : C(TubeOpen K,S3) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def overlapToExterior (K : Representative) : C(Overlap K,ExteriorOpen K) :=
  ⟨fun p => ⟨p.val,p.property.1⟩,continuous_subtype_val.subtype_mk _⟩

/-- Actual MV difference inclusion, with explicit plus-exterior/minus-tube convention. -/
def mvDifference (K : Representative) : H1 (Overlap K) →ₗ[ℤ]
    H1 (ExteriorOpen K) × H1 (TubeOpen K) where
  toFun x := (integralSingularHomologyMap 1 (overlapToExterior K) x,
    -integralSingularHomologyMap 1 (overlapToTube K) x)
  map_add' x y := by simp [map_add]; abel
  map_smul' n x := by
    simp [map_smul]
    constructor
    · exact int_smul_eq_zsmul (H1 (ExteriorOpen K)).isModule n _
    · exact int_smul_eq_zsmul (H1 (TubeOpen K)).isModule n _

/-- Actual sum of the two S3 inclusion maps. -/
def mvSum (K : Representative) : (H1 (ExteriorOpen K) × H1 (TubeOpen K)) →ₗ[ℤ] H1 S3 where
  toFun x := integralSingularHomologyMap 1 (exteriorInSphere K) x.1 +
    integralSingularHomologyMap 1 (tubeInSphere K) x.2
  map_add' x y := by simp [map_add]; abel
  map_smul' n x := by
    simp [map_smul,smul_add]
    exact congrArg₂ (fun a b : H1 S3 => a+b)
      (int_smul_eq_zsmul (H1 S3).isModule n _).symm
      (int_smul_eq_zsmul (H1 S3).isModule n _).symm

theorem actual_overlap_inclusion_square (K : Representative) :
    (exteriorInSphere K).comp (overlapToExterior K) =
      (tubeInSphere K).comp (overlapToTube K) := by
  apply ContinuousMap.ext
  intro p
  rfl

theorem mvSum_comp_difference (K : Representative) : (mvSum K).comp (mvDifference K) = 0 := by
  have he := congrArg (integralSingularHomologyMap 1) (actual_overlap_inclusion_square K)
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_comp] at he
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun L => L x) he
  change integralSingularHomologyMap 1 (exteriorInSphere K)
    (integralSingularHomologyMap 1 (overlapToExterior K) x) +
    integralSingularHomologyMap 1 (tubeInSphere K)
    (-(integralSingularHomologyMap 1 (overlapToTube K) x)) = 0
  simp only [LinearMap.comp_apply] at hx
  rw [map_neg,hx]
  exact add_neg_cancel _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.overlapH1EquivTorus
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.mvSum_comp_difference
