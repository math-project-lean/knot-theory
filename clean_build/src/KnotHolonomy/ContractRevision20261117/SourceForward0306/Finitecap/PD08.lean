import PD081057ActualSigmaDegreeTwoOpenSquares
import PD081057ActualNegativeEndpoint

set_option maxHeartbeats 4200000

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits Manifold DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056 PD08Reentry1057 PD05 PD06
open Geometry.GP01 Geometry.GP02 Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open _root_.Topology
attribute [local instance] quotientTopology

/-- The original rational cohomology middle sign change is performed on
its own actual compactly supported cohomology modules, not on a homology row
reused in the opposite direction. -/
def pd08CohomologyMiddleS (Y : TopCat.{0}) (U V : Set Y) (p : ℕ) :
    (OpenCompactH Y U p × OpenCompactH Y V p) ≃ₗ[ℚ]
      (OpenCompactH Y U p × OpenCompactH Y V p) where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := Prod.ext rfl (neg_neg z.2)
  right_inv z := Prod.ext rfl (neg_neg z.2)
  map_add' z t := Prod.ext rfl (by simp [add_comm])
  map_smul' s z := Prod.ext rfl (by simp)

def PD08CohomologyMiddle (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) : Prop :=
  (∀ z : OpenCompactH Y (U ∩ V) p,
    pd08CohomologyMiddleS Y U V p (openMVDiagonal Y U V hU hV p z) =
      (openSupportExtension Y (show U ∩ V ⊆ U from inter_subset_left) (hU.inter hV) hU p z,
       -(openSupportExtension Y (show U ∩ V ⊆ V from inter_subset_right) (hU.inter hV) hV p z))) ∧
  (∀ z : OpenCompactH Y U p × OpenCompactH Y V p,
    openMVDifference Y U V hU hV p (pd08CohomologyMiddleS Y U V p z) =
      openSupportExtension Y (show U ⊆ U ∪ V from subset_union_left) hU (hU.union hV) p z.1 +
      openSupportExtension Y (show V ⊆ U ∪ V from subset_union_right) hV (hU.union hV) p z.2)

theorem pd08_actual_cohomology_middle (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) : PD08CohomologyMiddle Y U V hU hV p := by
  constructor
  · intro z
    exact congrArg (pd08CohomologyMiddleS Y U V p)
      (PD07Data.actual.diagonal_components Y U V hU hV p z)
  · intro z
    rw [PD07Data.actual.difference_components Y U V hU hV p]
    change openSupportExtension Y (show U ⊆ U ∪ V from subset_union_left)
      hU (hU.union hV) p z.1 - (openSupportExtension Y (show V ⊆ U ∪ V from subset_union_right)
      hV (hU.union hV) p (-z.2)) = _
    rw [map_neg, sub_neg_eq_add]

/-- The exact actual negative target uses the strict integer extension of
original ordinary chains, not a renamed degree-zero branch. -/
abbrev pd08MinusOneTarget (Y : TopCat.{0}) (U V : Set Y) :=
  (actualIntegerOrdinaryChains (subsetPair Y (U ∩ V)).left).homology (-1 : ℤ)

def pd08NegativeOrdinaryBoundary (Y : TopCat.{0}) (U V : Set Y) :
    (awQChains (subsetPair Y (U ∪ V)).left).homology 0 ⟶ pd08MinusOneTarget Y U V := 0

def pd08NegativeCompactCap (Y : TopCat.{0}) (U V : Set Y) :
    OpenCompactH Y (U ∩ V) 3 →ₗ[ℚ] pd08MinusOneTarget Y U V := 0

theorem pd08_negative_boundary_unique (Y : TopCat.{0}) (U V : Set Y)
    (δ : (awQChains (subsetPair Y (U ∪ V)).left).homology 0 ⟶ pd08MinusOneTarget Y U V) :
    δ = pd08NegativeOrdinaryBoundary Y U V :=
  actual_ordinary_minus_one_targets_agree Y U V _ _ _

theorem pd08_degree_two_covariant_negative_square (Y : TopCat.{0}) [T2Space Y]
    (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (v : (awQChains Y).homology 2) (z : OpenCompactH Y (U ∪ V) 2) :
    (pd08NegativeOrdinaryBoundary Y U V).hom
      (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) 2 0 v z) =
    ((-1 : ℤ)^(2+1 : ℕ)) •
      pd08NegativeCompactCap Y U V (openMVBoundary Y U V hU hV 2 z) := by
  simp [pd08NegativeOrdinaryBoundary, pd08NegativeCompactCap]

def PD08OriginalSigmaPacket (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (n : ℕ) (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega) : Prop :=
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
      actualSigmaDegreeTwoOpenSquares (TopCat.of Y) v ∧
      ∀ (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
        (z : OpenCompactH (TopCat.of Y) (U ∪ V) 2),
        (pd08NegativeOrdinaryBoundary (TopCat.of Y) U V).hom
          (actualLocalGradedCompactCap (TopCat.of Y) (U ∪ V) (hU.union hV) 2 0 v z) =
        ((-1 : ℤ)^(2+1 : ℕ)) • pd08NegativeCompactCap (TopCat.of Y) U V
          (openMVBoundary (TopCat.of Y) U V hU hV 2 z)

/-- Fixed C0306-276. These fields use the original maps, witnesses, support
classes and physical orientation rather than quantify over a substitute cap
or over an assumed signed comparison. -/
structure PD08Data : Prop where
  cohomologyMiddle (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (p : ℕ) : PD08CohomologyMiddle Y U V hU hV p
  capOnSupportClasses (Y : TopCat.{0}) (K U : Set Y)
      (hK : IsClosed K) (hU : IsOpen U) (inside : K ⊆ U) (p q : ℕ)
      (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
      (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0) :
      actualLocalGradedSupportClass Y K U hK hU inside p q (actualCoclass Y Kᶜ p a ha) =
        actualLocalAbsoluteGradedCap Y K U hK hU inside p q a ha
  signedOpenComparison (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
      (hU : IsOpen U) (hV : IsOpen V) (p q : ℕ)
      (x : OpenCompactH Y (U ∪ V) p) (v : (awQChains Y).homology (p+q+1)) :
      (actualOpenOrdinaryBoundary Y U V hU hV q).hom
        (actualLocalGradedCompactCap Y (U ∪ V) (hU.union hV) p (q+1) v x) =
      ((-1 : ℤ)^(p+1)) • actualLocalGradedCompactCap Y (U ∩ V) (hU.inter hV) (p+1) q
        ((actualAmbientHomologyDegreeCast Y (by omega : p+q+1=(p+1)+q)).hom v)
        (openMVBoundary Y U V hU hV p x)
  originalPhysicalSigma (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
      (n : ℕ) (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega) : PD08OriginalSigmaPacket x d n S
  negativeBoundaryUnique (Y : TopCat.{0}) (U V : Set Y)
      (δ : (awQChains (subsetPair Y (U ∪ V)).left).homology 0 ⟶ pd08MinusOneTarget Y U V) :
      δ = pd08NegativeOrdinaryBoundary Y U V

namespace PD08Data
theorem actual : PD08Data where
  cohomologyMiddle := pd08_actual_cohomology_middle
  capOnSupportClasses := actual_local_graded_class_representative
  signedOpenComparison := actual_original_open_cofinal_boundary
  originalPhysicalSigma := by
    intro x d n S
    dsimp only [PD08OriginalSigmaPacket]
    let G := S.completion
    let Y := OriginalSigma x d G
    let := originalSigmaChartedSpace x d G
    let := originalSigmaIsManifold x d G (actualGP01 x d n S)
    let := originalSigmaHausdorff x d G
    obtain ⟨O,ray,v,hv,hcap,hs⟩ := actual_originalSigma_degree_two_open_squares x d n S
    refine ⟨O,ray,v,hv,hcap,hs,?_⟩
    intro U V hU hV z
    exact pd08_degree_two_covariant_negative_square (TopCat.of Y) U V hU hV v z
  negativeBoundaryUnique := pd08_negative_boundary_unique

#print axioms actual
end PD08Data

end KnotHolonomy.ContractRevision20261117.SourceForward0306
