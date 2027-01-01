import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ExactSeedPacketAPI
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GP01 Geometry.GP02 PD06 PD05 PD04 GC11 DG01.RationalCap
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "P" => PuncturedSource d.disk
local notation "Y" => OriginalSigma x d G
local notation "Ih" => modelWithCornersEuclideanHalfSpace 2

private theorem ct08_plane_rank_two : Module.finrank ℝ E2 = 1+1 := by simp [E2]

/-- The exact original source point class reads the same rational positive
physical Σ primitive at the fixed genuine incoming-side interior seed. -/
theorem ct08_actual_original_source_point_is_physical_positive
    (P0 : GP01Data x d G) (z : Chain 2 P) (orig : SourceFundamentalCycle d.disk z) :
    letI := originalSigmaChartedSpace x d G
    letI := originalSigmaIsManifold x d G P0
    letI := originalSigmaHausdorff x d G
    ∀ (O : SmoothOrientation (n:=2) Y),
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d G P0 q w) →
      let p := ct08ParamCorePoint x d
      let f := actual_CT08_whole_original_source_to_Sigma x d G
      let q := f p
      ∀ hp : (Ih).IsInteriorPoint p,
      ExactSeedRationalReadback 2 p f (ct08_original_source_to_sigma_complement x d G p)
        (surfacePointChart O q) (surfacePointChart_source O q)
        (originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d.disk z orig p hp))
        literalPlaneTwo := by
  letI := originalSigmaChartedSpace x d G
  letI := originalSigmaIsManifold x d G P0
  letI := originalSigmaHausdorff x d G
  intro O ray
  let p := ct08ParamCorePoint x d
  let f := actual_CT08_whole_original_source_to_Sigma x d G
  let q := f p
  let b := surfacePointChart O q
  let h := surfacePointChart_source O q
  let m := ct08_original_source_to_sigma_complement x d G p
  change ∀ hp : (Ih).IsInteriorPoint p, ExactSeedRationalReadback 2 p f m b h
    (originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d.disk z orig p hp))
    literalPlaneTwo
  intro hp
  let v := originalRelativeTwoClass ({p}ᶜ) z (original_source_boundary_avoids_interior d.disk z orig p hp)
  exact ct08_exact_seed_packet_readback 1 ct08_plane_rank_two f p
    (ct08OriginalPlaneInterior x d) (sourceChartScale p) m b h v literalPlaneTwo
    (ct08_original_source_exact_seed_packet d.disk p z orig hp)
    (ct08_original_sigma_exact_seed_geometry_packet x d G P0 O ray)

#print axioms ct08_actual_original_source_point_is_physical_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
