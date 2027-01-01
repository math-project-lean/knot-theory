import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18Data
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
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
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open DifferentialGeometry.Topology

/-- Actual degree-one integral tube identification consumed by the forthcoming
MV segment. Both inverse maps are induced by the original geometric maps;
no rank assertion or chosen abstract Z-equivalence substitutes for them. -/
def tubeH1EquivCircle (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    integralSingularHomology 1 (TubeOpen K) ≃ₗ[ℤ] integralSingularHomology 1 Circle := by
  let p := integralSingularHomologyMap 1 (tubeProjection K)
  let i := integralSingularHomologyMap 1 (tubeCore K)
  have hpi : p.comp i = LinearMap.id := by
    rw [← integralSingularHomologyMap_comp]
    have he : (tubeProjection K).comp (tubeCore K) = ContinuousMap.id Circle := by
      apply ContinuousMap.ext
      intro s
      exact D.tube_projection_section s
    rw [he,integralSingularHomologyMap_id]
  have hip : i.comp p = LinearMap.id := by
    have hh := integralSingularHomologyMap_homotopic 1 ⟨D.tube_homotopy⟩
    rw [integralSingularHomologyMap_id,integralSingularHomologyMap_comp] at hh
    exact hh.symm
  exact { toLinearMap := p
          invFun := i
          left_inv := fun x => congrArg (fun L => L x) hip
          right_inv := fun x => congrArg (fun L => L x) hpi }

def torusLongitudeProjection : C(TorusSource,Circle) := ⟨Prod.fst,continuous_fst⟩

/-- Exact actual torus→tube H1 map under the actual tube retraction. This is
an actual MV matrix-entry producer, not the full MV exactness assertion. -/
theorem actual_torus_tube_H1_map (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    (tubeH1EquivCircle K anchor D).toLinearMap.comp
      ((integralSingularHomologyMap 1 (overlapToTube K)).comp
        (integralSingularHomologyMap 1 (torusInOverlap K))) =
      integralSingularHomologyMap 1 torusLongitudeProjection := by
  change (integralSingularHomologyMap 1 (tubeProjection K)).comp _ = _
  rw [← integralSingularHomologyMap_comp,← integralSingularHomologyMap_comp]
  congr 1
  apply ContinuousMap.ext
  intro x
  exact tubeProjection_overlapTorus K x

/-- The exterior-side integral map is the ORIGINAL boundary inclusion,
by the actual radial map readback in GG18Data. -/
theorem actual_torus_exterior_H1_map (K : Representative) (anchor : Circle) (D : GG18Data K anchor) :
    (integralSingularHomologyMap 1 (overlapToCompactExterior K)).comp
      (integralSingularHomologyMap 1 (torusInOverlap K)) =
      integralSingularHomologyMap 1
        ⟨KnotExterior.boundaryToExterior K,KnotExterior.boundaryToExterior_continuous K⟩ := by
  rw [← integralSingularHomologyMap_comp]
  congr 1
  apply ContinuousMap.ext
  intro x
  exact D.compact_exterior_torus_readback x

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
/-- Actual original-S production call, not a conditional or unused Data binding. -/
def originalBoundaryTubeH1Identification (S : ASDSetup.Raw.{u} d nu omega)
    (side : Bool) (anchor : Circle) :
    integralSingularHomology 1 (TubeOpen (ASDGeometry.endKnot (K := K) side)) ≃ₗ[ℤ]
      integralSingularHomology 1 Circle :=
  tubeH1EquivCircle _ anchor (GG18Data.ofOriginalBoundary S side anchor)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.tubeH1EquivCircle
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_torus_tube_H1_map
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.actual_torus_exterior_H1_map
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.originalBoundaryTubeH1Identification
