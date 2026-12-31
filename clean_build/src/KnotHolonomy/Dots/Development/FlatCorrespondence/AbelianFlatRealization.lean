import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalClosedFrames

/-! Actual original smooth flat connections realizing every supplied integer
character in the full diagonal SU2 subgroup, with the exact transport sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
local instance abelianRealizationComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- The original canonical full holonomy of an actual closed diagonal form is
the negative exponential of its proved native period cocycle. All frame/PDE
and flatness inputs of the generic covering calculation are discharged here. -/
theorem diagonalClosedForm_holonomy
    (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (hB : ∀ x v, SU2Coordinates.rootProjection (B.val x v) = 0)
    (γ : FundamentalGroup (Complement K) b) :
    complementFlatHolonomy K (su2FormToMatrix (𝓡 3) B.val) (fun x v => (B.val x v).property)
      (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val)
      (diagonalClosedForm_flat K B hB) b γ =
    Family.SU2Characters.meridian (-SU2Coordinates.diagonalProjection
      (zeroOriginalClosedFormCocycle K b p B γ)) := by
  let A := su2FormToMatrix (𝓡 3) B.val
  let hA := fun x v => (B.val x v).property
  let hreg := nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val
  let hflat := diagonalClosedForm_flat K B hB
  let C := complementSimplyConnectedOpenCover K
  let q := zeroClosedPrimitive K b p B
  let R := complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b
  let E := complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p
  let hU : ∀ i x, x ∈ C.baseSet i → MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun y => (diagonalPrimitiveFrame q i y : Matrix2)) x :=
    fun i x hx => (diagonalClosedFrame_contMDiffAt K b p B i (x := x) hx).mdifferentiableAt (by simp)
  let hP : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) (fun y => (diagonalPrimitiveFrame q i y : Matrix2)) x v =
        -(A x v * (diagonalPrimitiveFrame q i x : Matrix2)) :=
    fun i x hx v => diagonalClosedFrame_mvfderiv K b p B hB i (x := x) hx v
  have he := parallelFrameHolonomy_basedGauge C A (diagonalPrimitiveFrame q) hU hP
    (complementParallelCover K A hA hreg hflat) A (complementParallelFrame K A hA hreg hflat)
    (complementParallelFrame_mdifferentiableAt K A hA hreg hflat)
    (complementParallelFrame_mvfderiv K A hA hreg hflat) (fun _ => 1)
    mdifferentiable_const (manifoldGaugeTransform_one (𝓡 3) A) b rfl
  change parallelFrameHolonomy C A (diagonalPrimitiveFrame q) hU hP b =
    complementFlatHolonomy K A hA hreg hflat b at he
  rw [← he, zeroOriginalClosedFormCocycle_apply]
  exact diagonalPrimitiveFrameHolonomy_cocycle C p R q
    (complementClosedOneForm_shift K b p R (E.symm B)) A hU hP (complementFlatHolonomy_zero K b) γ

/-- Integer powers have their exact full signed exponential phase. -/
theorem meridian_int_mul (θ : ℝ) (n : ℤ) :
    Family.SU2Characters.meridian (θ * (n : ℝ)) = Family.SU2Characters.meridian θ ^ n := by
  have h := map_zpow diagonalExponentialHom (Multiplicative.ofAdd θ) n
  change Family.SU2Characters.meridian ((Multiplicative.ofAdd θ ^ n).toAdd) =
    Family.SU2Characters.meridian θ ^ n at h
  simpa only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_comm] using h

include p in
/-- Every supplied actual integer character admits an original smooth flat
SU2 connection with exactly the prescribed full diagonal representation. The
negative period scale is derived from the proved native transport convention. -/
theorem exists_flatComplementConnection_integerCharacter
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ) (θ : ℝ) :
    ∃ A : TangentMatrixForm (𝓡 3) (M := Complement K),
      ∃ hA : ∀ x v, A x v ∈ su2,
      ∃ hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2),
      ∃ hflat : ∀ x, complementCurvature K A x = 0,
        complementFlatHolonomy K A hA hreg hflat b = (integerMeridianPower θ).comp φ := by
  obtain ⟨B, hperiod, hB⟩ := exists_diagonal_zeroForm_with_integer_periods K b p φ (-θ)
  refine ⟨su2FormToMatrix (𝓡 3) B.val, (fun x v => (B.val x v).property),
    nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) B.val, diagonalClosedForm_flat K B hB, ?_⟩
  apply MonoidHom.ext
  intro γ
  rw [diagonalClosedForm_holonomy K b p B hB γ, hperiod, integerDiagonalPeriodCocycle_apply, map_smul]
  have hH : SU2Coordinates.diagonalProjection diagonalLie = 1 := by
    change (H 0 0).im = 1
    simp [H]
  rw [hH]
  change Family.SU2Characters.meridian (-((-θ * integerCharacterReal φ γ) * 1)) =
    Family.SU2Characters.meridian θ ^ (φ γ).toAdd
  simp only [mul_one, neg_mul, neg_neg, integerCharacterReal]
  exact meridian_int_mul θ (φ γ).toAdd

include p in
/-- A supplied genuine based group identification realizes the literal model
abelian endpoint in the actual original connection carrier. No geometric group
or peripheral identification is asserted to have been supplied. -/
theorem exists_flatComplementConnection_modelAbelian
    (m : ℕ) (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m) (θ : ℝ) :
    ∃ A : TangentMatrixForm (𝓡 3) (M := Complement K),
      ∃ hA : ∀ x v, A x v ∈ su2,
      ∃ hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2),
      ∃ hflat : ∀ x, complementCurvature K A x = 0,
        complementFlatHolonomy K A hA hreg hflat b = (birthAbelianRepresentation m θ).comp e.toMonoidHom := by
  simpa only [birthAbelianRepresentation_eq_integerCharacter, MonoidHom.comp_assoc] using
    exists_flatComplementConnection_integerCharacter K b p
      ((presentationIntegerCharacter m).comp e.toMonoidHom) θ

/-- The phase used by the constructed representation agrees with the existing
positive normal-circle test for A=-omega H dtheta, as a full SU2 equality. This
does not assert that the new connection already has the reference collar form. -/
theorem meridian_positiveDeckHolonomy (omega : ℝ) :
    Family.SU2Characters.meridian (2 * Real.pi * omega) =
      deckHolonomy omega 0 (Multiplicative.ofAdd (1, 0)) := by
  rw [meridian_eq_boundaryTransport]
  change KnotHolonomy.Analysis.SU2BoundaryAngular.boundaryTransport 1 (2 * Real.pi * omega) =
    KnotHolonomy.Analysis.SU2BoundaryAngular.boundaryTransport 1
      (phaseFunctional omega 0 (deckEmbedding (1, 0)))
  congr 1
  simp [phaseFunctional_apply, deckEmbedding, mul_comm]

end KnotHolonomy.Dots.Development.FlatCorrespondence
