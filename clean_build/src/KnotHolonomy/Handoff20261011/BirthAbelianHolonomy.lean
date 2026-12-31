import KnotHolonomy.Handoff20261011.BirthAbelianReference
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRelativeCollarGauge
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
Retain the genuine initial native closed form and its additive integer periods.
The normalized A0 is constructed from that one form. Real-residue scaling is
connected to full based holonomy through a scaled actual smooth real phase.
This does not infer additive periods from a single birth exponential value.
The actual knot-group equivalence and positive meridian identification remain
explicit geometric inputs, as in the original normalized-baseline supplier.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Handoff20261011
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

section PeriodCocycle

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)

local instance periodProposalComplement_locallyPathConnected :
    LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- Bundle the three already constructed genuine maps into a linear map. Its
underlying function is definitionally the original zero-connection cocycle. -/
private def zeroCocycleFromLinearComposition :
    complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K) →ₗ[ℝ]
      groupCohomology.cocycles₁ (adjointRep (1 : FundamentalGroup (Complement K) b →* SU2)) := by
  let ρ0 : FundamentalGroup (Complement K) b →* SU2 :=
    complementFlatHolonomy K (zeroComplementForm K) (zeroComplementForm_su2 K)
      (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b
  let E := complementClosedReconstruction K (zeroComplementForm K) (zeroComplementForm_su2 K)
    (zeroComplementForm_contMDiff K) (zeroComplementForm_flat K) b p
  exact (cocyclesOfTrivialRepresentation ρ0 (complementFlatHolonomy_zero K b)).toLinearMap.comp
    ((complementClosedFormCocycleLinear K b p ρ0).comp E.symm.toLinearMap)

/-- Actual periods scale through the original reconstruction, actual cocycle
linear map, and proved trivial-representation linear equivalence. -/
theorem zeroOriginalClosedFormCocycle_const_smul
    (B : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (c : ℝ) :
    zeroOriginalClosedFormCocycle K b p (c • B) =
      c • zeroOriginalClosedFormCocycle K b p B := by
  change zeroCocycleFromLinearComposition K b p (c • B) =
    c • zeroCocycleFromLinearComposition K b p B
  exact map_smul (zeroCocycleFromLinearComposition K b p) c B

/-- Scaling the coefficient scales the actual trivial-action cocycle. -/
theorem integerDiagonalPeriodCocycle_const_smul
    {G : Type} [Group G] (φ : G →* Multiplicative ℤ) (c scale : ℝ) :
    integerDiagonalPeriodCocycle φ (c * scale) =
      c • integerDiagonalPeriodCocycle φ scale := by
  apply Subtype.ext
  funext g
  change ((c * scale) * integerCharacterReal φ g) • diagonalLie =
    c • ((scale * integerCharacterReal φ g) • diagonalLie)
  simp only [smul_smul, mul_assoc]

/-- The literal native closed-submodule scalar multiple of the supplied B0. -/
def scaledOriginalClosedZeroForm
    (B0 : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (a omega : ℝ) :
    complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K) :=
  (omega / a) • B0

/-- The H-axis condition follows from the original condition by linearity of
rootProjection. No new H-axis certificate is required for the scaled form. -/
theorem originalClosedZeroForm_rootProjection_const_smul
    (B0 : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (hB0 : ∀ x v, SU2Coordinates.rootProjection (B0.val x v) = 0) (c : ℝ) :
    ∀ x v, SU2Coordinates.rootProjection ((c • B0).val x v) = 0 := by
  intro x v
  change SU2Coordinates.rootProjection (c • B0.val x v) = 0
  rw [map_smul, hB0 x v, smul_zero]

/-- Consumer of the already supplied actual hc0: the complete native period
cocycle for every real residue is proved by linearity and scalar cancellation. -/
theorem scaledOriginalClosedZeroForm_periods
    (B0 : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (φ : FundamentalGroup (Complement K) b →* Multiplicative ℤ)
    (a omega : ℝ) (ha : a ≠ 0)
    (hc0 : zeroOriginalClosedFormCocycle K b p B0 =
      integerDiagonalPeriodCocycle φ (-(a * (2 * Real.pi)))) :
    zeroOriginalClosedFormCocycle K b p (scaledOriginalClosedZeroForm K B0 a omega) =
      integerDiagonalPeriodCocycle φ (-(omega * (2 * Real.pi))) := by
  have hscale : (omega / a) * (-(a * (2 * Real.pi))) =
      -(omega * (2 * Real.pi)) := by
    rw [mul_neg, ← mul_assoc, div_mul_cancel₀ omega ha]
  calc
    zeroOriginalClosedFormCocycle K b p (scaledOriginalClosedZeroForm K B0 a omega) =
        (omega / a) • zeroOriginalClosedFormCocycle K b p B0 :=
      zeroOriginalClosedFormCocycle_const_smul K b p B0 (omega / a)
    _ = (omega / a) • integerDiagonalPeriodCocycle φ (-(a * (2 * Real.pi))) := by rw [hc0]
    _ = integerDiagonalPeriodCocycle φ ((omega / a) * (-(a * (2 * Real.pi)))) :=
      (integerDiagonalPeriodCocycle_const_smul φ (omega / a) (-(a * (2 * Real.pi)))).symm
    _ = integerDiagonalPeriodCocycle φ (-(omega * (2 * Real.pi))) := by rw [hscale]

/-- Exact recovery of the original native supplied form at the birth residue. -/
@[simp] theorem scaledOriginalClosedZeroForm_birth
    (B0 : complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K))
    (a : ℝ) (ha : a ≠ 0) : scaledOriginalClosedZeroForm K B0 a a = B0 := by
  simp [scaledOriginalClosedZeroForm, ha]


end PeriodCocycle

section ScaledGauge

open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (B0 : complementOriginalClosedOneForms K
    (zeroComplementForm K) (zeroComplementForm_su2 K))

/-- Scale the actual global real based phase before applying the full SU2
character.  No logarithm of an SU2-valued map is chosen. -/
def scaledGlobalBasedCollarGauge (a c : ℝ) (x : Complement K) : SU2 :=
  Family.SU2Characters.meridian (c * globalBasedCollarPhase K b B0 a x)

@[simp] theorem scaledGlobalBasedCollarGauge_base (a c : ℝ) :
    scaledGlobalBasedCollarGauge K b B0 a c b = 1 := by
  simp [scaledGlobalBasedCollarGauge, globalBasedCollarPhase]

include p in
/-- The scaled real phase is globally smooth, in the actual manifold model. -/
theorem scaledGlobalBasedCollarPhase_contMDiff (a c : ℝ)
    (hp0 : collarCoverPrimitive K B0 a collarMeridianDeck = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun x => c * globalBasedCollarPhase K b B0 a x) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun _ : Complement K => c) := contMDiff_const
  simpa only [Pi.mul_def] using
    hc.mul (globalBasedCollarPhase_contMDiff K b p B0 a hp0)

include p in
/-- This is a genuinely global smooth full SU2 gauge, with smoothness stated in
exactly the same matrix-valued carrier as GlobalCollarGauge. -/
theorem scaledGlobalBasedCollarGauge_contMDiff (a c : ℝ)
    (hp0 : collarCoverPrimitive K B0 a collarMeridianDeck = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun x => (scaledGlobalBasedCollarGauge K b B0 a c x : Matrix2)) :=
  meridianMatrix_contDiff.contMDiff.comp
    (scaledGlobalBasedCollarPhase_contMDiff K b p B0 a c hp0)

/-- Native subtype/section/continuous-linear-map scalar actions are literally
pointwise.  The diagonal coefficient here is that of the original B0. -/
theorem scaledOriginalClosedForm_nativeMatrix_diagonal
    (hdiag : ∀ x v, SU2Coordinates.rootProjection (B0.val x v) = 0)
    (c : ℝ) :
    su2FormToMatrix (𝓡 3) (c • B0).val =
      (fun x => (c • (SU2Coordinates.diagonalProjection.comp (B0.val x))).smulRight H) := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  change c • (B0.val x u : Matrix2) =
    (c * SU2Coordinates.diagonalProjection (B0.val x u)) • H
  rw [diagonal_su2_coe (B0.val x u) (hdiag x u), smul_smul]

include p in
/-- The exact current Mathlib derivative API is mvfderiv_smul; there is no need
for an unverified mvfderiv_const_smul declaration. -/
theorem scaledGlobalBasedCollarPhase_mvfderiv (a c : ℝ)
    (hp0 : collarCoverPrimitive K B0 a collarMeridianDeck = 0)
    (x : Complement K) :
    mvfderiv (𝓡 3) (fun y => c * globalBasedCollarPhase K b B0 a y) x =
      c • mvfderiv (𝓡 3) (globalBasedCollarPhase K b B0 a) x := by
  have hQ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (globalBasedCollarPhase K b B0 a) x :=
    (globalBasedCollarPhase_contMDiff K b p B0 a hp0 x).mdifferentiableAt (by simp)
  simpa [mvfderiv_const, smul_eq_mul, Pi.mul_def, Pi.smul_def] using
    (mvfderiv_smul (I := (𝓡 3))
      (a := fun _ : Complement K => c)
      (g := globalBasedCollarPhase K b B0 a)
      mdifferentiableAt_const hQ)

include p in
/-- With A0 literally globalCollarConnection K b B0 a, positive exp(c Q0 H)
normalizes the native closed form c B0 to the literal scaled connection c A0.
This is equality in TangentMatrixForm, including the full SU2 gauge action. -/
theorem scaledGlobalBasedCollarGauge_transform
    (hdiag : ∀ x v, SU2Coordinates.rootProjection (B0.val x v) = 0)
    (a c : ℝ)
    (hp0 : collarCoverPrimitive K B0 a collarMeridianDeck = 0) :
    manifoldGaugeTransform (𝓡 3) (su2FormToMatrix (𝓡 3) (c • B0).val)
      (scaledGlobalBasedCollarGauge K b B0 a c) =
        c • globalCollarConnection K b B0 a := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  have hQc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => c * globalBasedCollarPhase K b B0 a y) x :=
    (scaledGlobalBasedCollarPhase_contMDiff K b p B0 a c hp0 x).mdifferentiableAt
      (by simp)
  change manifoldGaugeTransform (𝓡 3) (su2FormToMatrix (𝓡 3) (c • B0).val)
      (fun y => Family.SU2Characters.meridian (c * globalBasedCollarPhase K b B0 a y)) x u =
        c • globalCollarConnection K b B0 a x u
  rw [scaledOriginalClosedForm_nativeMatrix_diagonal K B0 hdiag c,
    manifoldGaugeTransform_diagonal_exponential (𝓡 3) _ _ hQc u,
    globalCollarConnection_diagonal K b p B0 hdiag a hp0 x u,
    scaledGlobalBasedCollarPhase_mvfderiv K b p B0 a c hp0 x]
  change
    (c * SU2Coordinates.diagonalProjection (B0.val x u) -
      c * mvfderiv (𝓡 3) (globalBasedCollarPhase K b B0 a) x u) • H =
    c • ((SU2Coordinates.diagonalProjection (B0.val x u) -
      mvfderiv (𝓡 3) (globalBasedCollarPhase K b B0 a) x u) • H)
  rw [← mul_sub, smul_smul]

end ScaledGauge

/-- The unchanged actual geometric integer character pulled back from the
literal presented group. It is not a replacement definition of pi1. -/
def birthAbelianIntegerCharacter (K : Representative) (b : Complement K) (m : ℕ)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m) :
    FundamentalGroup (Complement K) b →* Multiplicative ℤ :=
  (presentationIntegerCharacter m).comp e.toMonoidHom

/-- This richer output retains the actual B0 produced by de Rham realization.
The scalar cocycle equality is an initial construction output, not the desired
family holonomy supplied as a certificate. -/
structure BirthAbelianPeriodBaseline (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m) where
  closedForm : complementOriginalClosedOneForms K
    (zeroComplementForm K) (zeroComplementForm_su2 K)
  periods : zeroOriginalClosedFormCocycle K b p closedForm =
    integerDiagonalPeriodCocycle (birthAbelianIntegerCharacter K b m e)
      (-(birthReferenceFrequency m * (2 * Real.pi)))
  diagonal : ∀ x v, SU2Coordinates.rootProjection (closedForm.val x v) = 0
  collar_period : collarCoverPrimitive K closedForm
    (birthReferenceFrequency m) collarMeridianDeck = 0

/-- Actual existing additive-period realization produces the richer record
from the same actual geometric group and positive-meridian inputs. -/
theorem exists_birthAbelianPeriodBaseline (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
    (hmu : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) = Family.CPresentation.meridian m) :
    Nonempty (BirthAbelianPeriodBaseline K b p m hm e) := by
  let phi := birthAbelianIntegerCharacter K b m e
  have hphi : (phi (collarBasedPositiveMeridian K b p)).toAdd = 1 := by
    rw [collarBasedPositiveMeridian_eq_basedRadialMeridian]
    change (presentationIntegerCharacter m (e _)).toAdd = 1
    rw [hmu, presentationIntegerCharacter_meridian]
  obtain ⟨B0, hc0, hB0, hp0⟩ :=
    exists_diagonal_zeroForm_with_zero_collar_period K b p (birthReferenceFrequency m) phi hphi
  exact ⟨⟨B0, hc0, hB0, hp0⟩⟩

namespace BirthAbelianPeriodBaseline
variable {K : Representative} {b : Complement K}
  {p : (x : Complement K) → Path.Homotopic.Quotient b x}
  {m : ℕ} {hm : 2 ≤ m}
  {e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m}

/-- Construct the normalized baseline from the retained B0 itself. Every
field is supplied by the actual native normalization and period theorems. -/
def toBaseline (D : BirthAbelianPeriodBaseline K b p m hm e) :
    BirthAbelianBaseline K b m hm e where
  form := globalCollarConnection K b D.closedForm (birthReferenceFrequency m)
  mem_su2 := globalCollarConnection_su2 K b p D.closedForm _ D.collar_period
  smooth := globalCollarConnection_contMDiff K b p D.closedForm _ D.collar_period
  flat := globalCollarConnection_flat K b p D.closedForm D.diagonal _ D.collar_period
  holonomy := by
    rw [globalCollarConnection_holonomy K b p D.closedForm D.diagonal _ D.collar_period,
      diagonalClosedForm_integer_holonomy K b p D.closedForm D.diagonal
        (birthAbelianIntegerCharacter K b m e) (birthReferenceFrequency m * (2 * Real.pi)) D.periods,
      birthComplementRepresentation_zero, birthAbelianRepresentation_eq_integerCharacter,
      birthAbelianIntegerCharacter, MonoidHom.comp_assoc]
    congr 2
    rw [birthReferenceFrequency, div_mul_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      birthPhaseAngle_zero m hm]
  diagonal := fun x v => ⟨_,
    globalCollarConnection_diagonal K b p D.closedForm D.diagonal _ D.collar_period x v⟩
  beta := collarLongitudinalForm K D.closedForm.val
  beta_smooth := collarLongitudinalForm_contMDiff K D.closedForm.val
  collar := globalCollarConnection_reference_plus_longitude K b p D.closedForm
    D.diagonal _ D.collar_period

/-- The same literal normalized A0 is available to the caller's joint family
factory. No equality with an independently chosen baseline is asserted. -/
@[simp] theorem toBaseline_form (D : BirthAbelianPeriodBaseline K b p m hm e) :
    D.toBaseline.form = globalCollarConnection K b D.closedForm (birthReferenceFrequency m) := rfl

/-- The unchanged full initial covector, including its entire real period. -/
@[simp] theorem toBaseline_beta (D : BirthAbelianPeriodBaseline K b p m hm e) :
    D.toBaseline.beta = collarLongitudinalForm K D.closedForm.val := rfl

/-- The precise H-commutation input to the existing actual relative-gauge
factory is derived from this same normalized A0. -/
theorem toBaseline_commutes_H (D : BirthAbelianPeriodBaseline K b p m hm e)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    D.toBaseline.form x v * H = H * D.toBaseline.form x v := by
  obtain ⟨a, ha⟩ := D.toBaseline.diagonal x v
  rw [ha, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- The actual scalar closed form used before the scaled real based gauge. -/
def closedReference (D : BirthAbelianPeriodBaseline K b p m hm e) (omega : ℝ) :
    complementOriginalClosedOneForms K (zeroComplementForm K) (zeroComplementForm_su2 K) :=
  scaledOriginalClosedZeroForm K D.closedForm (birthReferenceFrequency m) omega

theorem closedReference_periods (D : BirthAbelianPeriodBaseline K b p m hm e) (omega : ℝ) :
    zeroOriginalClosedFormCocycle K b p (D.closedReference omega) =
      integerDiagonalPeriodCocycle (birthAbelianIntegerCharacter K b m e) (-(omega * (2 * Real.pi))) :=
  scaledOriginalClosedZeroForm_periods K b p D.closedForm _ _ omega
    (birthReferenceFrequency_pos m hm).ne' D.periods

theorem closedReference_diagonal (D : BirthAbelianPeriodBaseline K b p m hm e) (omega : ℝ) :
    ∀ x v, SU2Coordinates.rootProjection ((D.closedReference omega).val x v) = 0 :=
  originalClosedZeroForm_rootProjection_const_smul K D.closedForm D.diagonal
    (omega / birthReferenceFrequency m)

/-- Full based holonomy of the actual scaled closed form. The subsequent
normalization bridge must preserve this exact representation. -/
theorem closedReference_holonomy (D : BirthAbelianPeriodBaseline K b p m hm e) (omega : ℝ) :
    complementFlatHolonomy K (su2FormToMatrix (𝓡 3) (D.closedReference omega).val)
      (fun x v => ((D.closedReference omega).val x v).property)
      (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) (D.closedReference omega).val)
      (diagonalClosedForm_flat K (D.closedReference omega) (D.closedReference_diagonal omega)) b =
    (birthAbelianRepresentation m (omega * (2 * Real.pi))).comp e.toMonoidHom := by
  rw [diagonalClosedForm_integer_holonomy K b p (D.closedReference omega)
    (D.closedReference_diagonal omega) (birthAbelianIntegerCharacter K b m e)
    (omega * (2 * Real.pi)) (D.closedReference_periods omega),
    birthAbelianRepresentation_eq_integerCharacter, birthAbelianIntegerCharacter, MonoidHom.comp_assoc]

/-- An honest common-baseline contact: the existing joint-family factory starts
at exactly this constructed A0, matching the scaled reference at birth. -/
theorem basedOriginalForm_initial (D : BirthAbelianPeriodBaseline K b p m hm e) :
    birthBasedOriginalForm K b p m hm e D.toBaseline.form D.toBaseline.mem_su2
      D.toBaseline.smooth D.toBaseline.flat (birthParameterZero m hm) = D.toBaseline.form :=
  complementBasedFamilyForm_initial K b p (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e)
    D.toBaseline.form D.toBaseline.mem_su2 D.toBaseline.smooth D.toBaseline.flat D.toBaseline.holonomy

/-- The actual gauge from the scaled closed form to the normalized reference.
It exponentiates the scaled real Q0, retaining the full SU2 center. -/
def normalizationGauge (D : BirthAbelianPeriodBaseline K b p m hm e)
    (omega : ℝ) : Complement K → SU2 :=
  scaledGlobalBasedCollarGauge K b D.closedForm (birthReferenceFrequency m)
    (omega / birthReferenceFrequency m)

@[simp] theorem normalizationGauge_base (D : BirthAbelianPeriodBaseline K b p m hm e)
    (omega : ℝ) : D.normalizationGauge omega b = 1 :=
  scaledGlobalBasedCollarGauge_base K b D.closedForm _ _

theorem normalizationGauge_contMDiff (D : BirthAbelianPeriodBaseline K b p m hm e)
    (omega : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun x => (D.normalizationGauge omega x : Matrix2)) :=
  scaledGlobalBasedCollarGauge_contMDiff K b p D.closedForm _ _ D.collar_period

/-- Literal original-carrier equality supplies the based-holonomy bridge.
At birth this is the same constructed A0 used by the joint family factory. -/
theorem normalizationGauge_transform (D : BirthAbelianPeriodBaseline K b p m hm e)
    (omega : ℝ) :
    manifoldGaugeTransform (𝓡 3) (su2FormToMatrix (𝓡 3) (D.closedReference omega).val)
      (D.normalizationGauge omega) =
    flatAbelianReference K D.toBaseline.form (birthReferenceFrequency m) omega := by
  simpa only [normalizationGauge, closedReference, scaledOriginalClosedZeroForm,
    flatAbelianReference, toBaseline_form] using
    scaledGlobalBasedCollarGauge_transform K b p D.closedForm D.diagonal
      (birthReferenceFrequency m) (omega / birthReferenceFrequency m) D.collar_period

/-- Full based holonomy for every real omega is derived from the actual
additive cocycle and actual based smooth gauge, not from a birth exponential. -/
theorem reference_holonomy (D : BirthAbelianPeriodBaseline K b p m hm e) (omega : ℝ) :
    complementFlatHolonomy K
      (flatAbelianReference K D.toBaseline.form (birthReferenceFrequency m) omega)
      (flatAbelianReference_mem_su2 K D.toBaseline.form D.toBaseline.mem_su2 _ _)
      (flatAbelianReference_contMDiff K D.toBaseline.form D.toBaseline.smooth _ _)
      (D.toBaseline.reference_flat omega) b =
    (birthAbelianRepresentation m (omega * (2 * Real.pi))).comp e.toMonoidHom := by
  have h := complementFlatHolonomy_basedGauge K
    (su2FormToMatrix (𝓡 3) (D.closedReference omega).val)
    (fun x v => ((D.closedReference omega).val x v).property)
    (nativeSmoothOneForm_su2FormToMatrix_contMDiff (𝓡 3) (D.closedReference omega).val)
    (diagonalClosedForm_flat K (D.closedReference omega) (D.closedReference_diagonal omega))
    (flatAbelianReference K D.toBaseline.form (birthReferenceFrequency m) omega)
    (flatAbelianReference_mem_su2 K D.toBaseline.form D.toBaseline.mem_su2 _ _)
    (flatAbelianReference_contMDiff K D.toBaseline.form D.toBaseline.smooth _ _)
    (D.toBaseline.reference_flat omega) (D.normalizationGauge omega)
    ((D.normalizationGauge_contMDiff omega).mdifferentiable (by simp))
    (D.normalizationGauge_transform omega) b (D.normalizationGauge_base omega)
  exact h.symm.trans (D.closedReference_holonomy omega)

/-- Reparameterizing by the genuine birth phase gives the corresponding
abelian representation. This does not identify it with the nonabelian birth
representation away from the birth endpoint. -/
theorem phase_reference_holonomy (D : BirthAbelianPeriodBaseline K b p m hm e)
    (t : birthParameterOpen m hm) :
    complementFlatHolonomy K
      (flatAbelianReference K D.toBaseline.form (birthReferenceFrequency m)
        (birthPhaseAngle m t.val / (2 * Real.pi)))
      (flatAbelianReference_mem_su2 K D.toBaseline.form D.toBaseline.mem_su2 _ _)
      (flatAbelianReference_contMDiff K D.toBaseline.form D.toBaseline.smooth _ _)
      (D.toBaseline.reference_flat _) b =
    (birthAbelianRepresentation m (birthPhaseAngle m t.val)).comp e.toMonoidHom := by
  simpa only [div_mul_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] using
    D.reference_holonomy (birthPhaseAngle m t.val / (2 * Real.pi))

end BirthAbelianPeriodBaseline

end KnotHolonomy.Handoff20261011
