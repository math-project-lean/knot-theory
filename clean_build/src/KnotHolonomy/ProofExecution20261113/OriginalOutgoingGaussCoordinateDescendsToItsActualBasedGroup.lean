import KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement
import KnotHolonomy.ProofExecution20261018.Task0302
import KnotHolonomy.Family.DoubleTwistComplementPushout

/-! Independent actual consumer: descend the integral coordinate to the actual
physical knot-complement group, using the exact north-removal and access path
already used by the normalized presentation. No meridian value is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open CategoryTheory
open scoped Topology
open KnotHolonomy.Family.DoubleTwistCurve KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Family.DoubleTwistComplementInfinity
open KnotHolonomy.Family.DoubleTwistComplementPushout
open KnotHolonomy.Family.DoubleTwistCutMeridians (positiveRepresentative)
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open KnotHolonomy.ProofContracts20261013.Classical (gaussCoordinate)
open KnotHolonomy.ProofExecution20261018.Task0302 (closedLoopMapHomotopy)
open KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy (gaussCoordinate_homotopy)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop)
open KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateAddsOnItsActualComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup

private def homotopyDifference (m : ℕ) {b : SpatialComplement m} {γ δ : Path b b}
    (H : γ.Homotopy δ) (x : unitInterval × Torus) : E3 :=
  versionCoordinates .positive
    ((closedLoopMapHomotopy H (x.1,x.2.2)).1 -
      circleCurve m (closedLoopMap positiveLoop x.2.1))

private theorem homotopyDifference_ne (m : ℕ) {b : SpatialComplement m} {γ δ : Path b b}
    (H : γ.Homotopy δ) (x : unitInterval × Torus) : homotopyDifference m H x ≠ 0 := by
  intro h
  have he := (versionCoordinates .positive).injective
    (h.trans (map_zero (versionCoordinates .positive)).symm)
  exact (closedLoopMapHomotopy H (x.1,x.2.2)).property
    ⟨closedLoopMap positiveLoop x.2.1, (sub_eq_zero.mp he).symm⟩

private def actualGaussHomotopy (m : ℕ) {b : SpatialComplement m} {γ δ : Path b b}
    (H : γ.Homotopy δ) :
    (orderedGauss m γ).Homotopy (orderedGauss m δ) where
  toContinuousMap := normalizeToSphere2 (homotopyDifference m H)
    ((versionCoordinates .positive).continuous.comp
      ((continuous_subtype_val.comp ((closedLoopMapHomotopy H).toContinuousMap.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).sub
        (((circleCurve_smooth m).continuous.comp (closedLoopMap positiveLoop).continuous).comp
          (continuous_fst.comp continuous_snd))))
    (homotopyDifference_ne m H)
  map_zero_left x := by
    apply Subtype.ext
    change ‖homotopyDifference m H (0,x)‖⁻¹ • homotopyDifference m H (0,x) =
      ‖versionCoordinates .positive ((closedLoopMap γ x.2).1 -
        circleCurve m (closedLoopMap positiveLoop x.1))‖⁻¹ •
      versionCoordinates .positive ((closedLoopMap γ x.2).1 -
        circleCurve m (closedLoopMap positiveLoop x.1))
    have hh : (closedLoopMapHomotopy H) (0, x.2) = closedLoopMap γ x.2 :=
      (closedLoopMapHomotopy H).apply_zero x.2
    simp only [homotopyDifference, hh]
  map_one_left x := by
    apply Subtype.ext
    change ‖homotopyDifference m H (1,x)‖⁻¹ • homotopyDifference m H (1,x) =
      ‖versionCoordinates .positive ((closedLoopMap δ x.2).1 -
        circleCurve m (closedLoopMap positiveLoop x.1))‖⁻¹ •
      versionCoordinates .positive ((closedLoopMap δ x.2).1 -
        circleCurve m (closedLoopMap positiveLoop x.1))
    have hh : (closedLoopMapHomotopy H) (1, x.2) = closedLoopMap δ x.2 :=
      (closedLoopMapHomotopy H).apply_one x.2
    simp only [homotopyDifference, hh]

private theorem sameMValue (m : ℕ) {b : SpatialComplement m} (γ δ : Path b b) :
    gaussCoordinate (orderedGauss m (γ.trans δ)) =
      gaussCoordinate (orderedGauss m γ) + gaussCoordinate (orderedGauss m δ) := by
  obtain ⟨G,hG,hadd⟩ := actual_outgoing_gauss_coordinate_adds_on_the_same_based_complement m
  have hsame (η : Path b b) : G b η = orderedGauss m η := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact hG b η x
  simpa only [hsame] using hadd b γ δ

private def quotientCoordinate (m : ℕ) (b : SpatialComplement m) :
    Path.Homotopic.Quotient b b → ℤ := by
  change Quotient (Path.Homotopic.setoid b b) → ℤ
  refine Quotient.lift (fun γ : Path b b => gaussCoordinate (orderedGauss m γ)) ?_
  intro γ δ h
  change Path.Homotopic γ δ at h
  exact gaussCoordinate_homotopy (actualGaussHomotopy m h.some)

private def spatialCharacter (m : ℕ) : SpatialGroup m →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd (quotientCoordinate m (coverBasePoint m) p.toPath)
  map_one' := by
    let b := coverBasePoint m
    change gaussCoordinate (orderedGauss m (Path.refl b)) = 0
    have h := sameMValue m
      (Path.refl b) (Path.refl b)
    rw [Path.refl_trans_refl] at h
    omega
  map_mul' p q := by
    refine Quotient.inductionOn₂ p q ?_
    intro γ δ
    change gaussCoordinate (orderedGauss m (δ.trans γ)) =
      gaussCoordinate (orderedGauss m γ) + gaussCoordinate (orderedGauss m δ)
    rw [sameMValue, add_comm]

/-- A produced character on the full actual knot complement at the already
existing canonical boundary point; both chart inclusion and access are the
ones belonging to the normalized presentation. -/
def actualComplementGaussCharacter (m : ℕ) :
    ComplementGroup (positiveRepresentative m) →* Multiplicative ℤ :=
  (spatialCharacter m).comp (positiveBoundaryGroupEquiv m).symm.toMonoidHom

/-- Exact actual Gauss value on every chart loop after the real access to the
canonical basepoint. In particular this applies to the cut-meridian loop;
its local unit-degree computation is not an assumption or a conclusion here. -/
private theorem on_original_spatial_loop (m : ℕ)
    (γ : Path (coverBasePoint m) (coverBasePoint m)) :
    actualComplementGaussCharacter m
      (positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧)) =
        Multiplicative.ofAdd (gaussCoordinate (orderedGauss m γ)) := by
  change spatialCharacter m ((positiveBoundaryGroupEquiv m).symm
    (positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem actualComplementGaussCharacter_on_original_spatial_loop :
  ∀ (m : ℕ), ∃ L : ComplementGroup (positiveRepresentative m) →* Multiplicative ℤ,
    ∀ (γ : Path (coverBasePoint m) (coverBasePoint m)),
      L (positiveBoundaryGroupEquiv m (FundamentalGroup.fromPath ⟦γ⟧)) =
        Multiplicative.ofAdd (gaussCoordinate (orderedGauss m γ)) := by
  intro m
  exact ⟨actualComplementGaussCharacter m, on_original_spatial_loop m⟩
end KnotHolonomy.ProofExecution20261113.OriginalOutgoingGaussCoordinateDescendsToItsActualBasedGroup
