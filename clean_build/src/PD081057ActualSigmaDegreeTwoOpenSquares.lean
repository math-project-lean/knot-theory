import PD081057OriginalOpenCofinalBoundary

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory Manifold DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD05 PD06
open Geometry.GP01 Geometry.GP02 Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open _root_.Topology
attribute [local instance] quotientTopology

/-- The two nonnegative target squares on one fixed degree-two class.
The signs are those of the actual cochain degree, never a renumbered δ. -/
def actualSigmaDegreeTwoOpenSquares (Y : TopCat.{0}) [T2Space Y]
    (v : (awQChains Y).homology 2) : Prop :=
  ∀ (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V),
    (∀ z : OpenCompactH Y (U ∪ V) 0,
      (actualOpenOrdinaryBoundary Y U V hU hV 1).hom
        (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) 0 2 v z) =
        ((-1 : ℤ)^(0+1 : ℕ)) •
          actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) 1 1 v
            (openMVBoundary Y U V hU hV 0 z)) ∧
    (∀ z : OpenCompactH Y (U ∪ V) 1,
      (actualOpenOrdinaryBoundary Y U V hU hV 0).hom
        (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) 1 1 v z) =
        ((-1 : ℤ)^(1+1 : ℕ)) •
          actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) 2 0 v
            (openMVBoundary Y U V hU hV 1 z))

/-- Consume exactly the original PD06 degree-two orientation field on
OriginalSigma with its original physical ray and signed integral capping
family. Both open squares use that single [Σ], including all the original
local positive point readbacks. No degree-four double, sphere substitute,
retuned sign, or negative-degree H₀ substitute is used. -/
theorem actual_originalSigma_degree_two_open_squares
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let G := S.completion
    let Y := OriginalSigma x d G
    letI := originalSigmaChartedSpace x d G
    letI := originalSigmaIsManifold x d G (actualGP01 x d n S)
    letI := originalSigmaHausdorff x d G
    ∃ O : SmoothOrientation (n:=2) Y,
      (∀ q w,0 < O.topForm q w ↔ actualSigmaRay x d G (actualGP01 x d n S) q w) ∧
      ∃ v : AbsoluteH Y 2,
        (∀ p : Y, (absoluteRestriction Y 2 {p}).hom v =
          trueTwoPointOrientation (surfacePointChart O) (surfacePointChart_source O) p) ∧
        OriginalCappingFamilyForSigmaClass x d G v ∧
        actualSigmaDegreeTwoOpenSquares (TopCat.of Y) v := by
  dsimp only
  let G := S.completion
  let Y := OriginalSigma x d G
  let := originalSigmaChartedSpace x d G
  let := originalSigmaIsManifold x d G (actualGP01 x d n S)
  let := originalSigmaHausdorff x d G
  obtain ⟨O,ray,v,hv,_hull,hcap⟩ := PD06.actual.{uRaw36}.originalClosedSurface x d n S
  refine ⟨O,ray,v,hv,hcap,?_⟩
  intro U V hU hV
  constructor
  · intro z
    have h := actual_original_open_cofinal_boundary (TopCat.of Y) U V hU hV 0 1 z v
    have hc : (actualAmbientHomologyDegreeCast (TopCat.of Y)
        (by decide : 0+1+1=(0+1)+1)).hom v = v := rfl
    rw [hc] at h
    exact h
  · intro z
    have h := actual_original_open_cofinal_boundary (TopCat.of Y) U V hU hV 1 0 z v
    have hc : (actualAmbientHomologyDegreeCast (TopCat.of Y)
        (by decide : 1+0+1=(1+1)+0)).hom v = v := rfl
    rw [hc] at h
    exact h

#print axioms actual_originalSigma_degree_two_open_squares

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
