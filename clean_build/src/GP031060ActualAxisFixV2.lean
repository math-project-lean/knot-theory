import GP031060RetainedDefinitionsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapShrunkCover
open Geometry.GG01 Geometry.GG25Canonical Geometry.GG02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (p : Completion.Surface d.disk)

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048

theorem retained_uniformizing_fixes_plane (u : E2) :
    normalUniformizingCoordinates n (physicalPlaneIn u) = physicalPlaneIn u := by
  have hz : normalProjection (physicalPlaneIn u) = 0 :=
    (Geometry.GG13.normalProjection_eq_zero_iff _).mpr ⟨rfl, rfl⟩
  simp only [normalUniformizingCoordinates, hz, coverMap, norm_zero, zero_smul, map_zero, add_zero]
  ext i
  fin_cases i <;> simp [tangentialProjection, physicalPlaneIn, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_succ]
#print axioms retained_uniformizing_fixes_plane
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
