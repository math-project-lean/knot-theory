import KnotHolonomy.ProofExecution20261021.SourceExistingFamilyTransport
import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
import KnotHolonomy.Dots.V2.RepresentationInput
import KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
import KnotHolonomy.Handoff20261011.BirthAbelianHolonomy
import KnotHolonomy.FullContracts20261013.FloerConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistCanonicalPeripheral
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Dots.Interface KnotHolonomy.Dots.V2
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 22000000
set_option maxRecDepth 13200

namespace KnotHolonomy.ProofExecution20261113.OriginalPreferredEigenlineReadsTheFullMinusReferenceDeckPhase

private theorem reference_preferred (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) :
    sourceReferenceModel m hm (oldResidue m x) (preferredLongitude m) = 1 := by
  let φ := (presentationIntegerCharacter m).comp
    (positiveComplementPi1EquivCPresentation m).toMonoidHom
  have hφ : φ (preferredLongitude m) = 1 := by
    change Abelianization.lift φ (Abelianization.of (preferredLongitude m)) = 1
    rw [preferredLongitude_abelianization_zero, map_one]
  unfold sourceReferenceModel
  rw [birthAbelianRepresentation_eq_integerCharacter]
  change integerMeridianPower ((oldResidue m x).val * (2 * Real.pi))
    (φ (preferredLongitude m)) = 1
  rw [hφ, map_one]

private def actVector (q : SU2) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  (q : Matrix2).mulVec v

private theorem act_mul (q r : SU2) (v : Fin 2 → ℂ) :
    actVector q (actVector r v) = actVector (q * r) v :=
  Matrix.mulVec_mulVec v (q : Matrix2) (r : Matrix2)

private theorem act_ne_zero (q : SU2) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    actVector q⁻¹ v ≠ 0 := by
  intro h
  have h' := congrArg (actVector q) h
  rw [act_mul, mul_inv_cancel] at h'
  change (1 : Matrix2).mulVec v = (q : Matrix2).mulVec 0 at h'
  rw [Matrix.one_mulVec, Matrix.mulVec_zero] at h'
  exact hv h'

private theorem move_eigenvector (q D U : SU2) (v : Fin 2 → ℂ) (z : ℂ)
    (hU : U = q * D * q⁻¹) (he : actVector U v = z • v) :
    actVector D (actVector q⁻¹ v) = z • actVector q⁻¹ v := by
  have h : q⁻¹ * U = D * q⁻¹ := by
    rw [hU, ← mul_assoc, inv_mul_cancel_left]
  rw [act_mul, ← h, ← act_mul, he]
  exact Matrix.mulVec_smul (q⁻¹ : SU2).val z v

private theorem upper_nonzero (freq v : ℝ) (w : Fin 2 → ℂ)
    (hw : w ≠ 0) (hpos : 0 < 2 * Real.pi * freq) (hle : 2 * Real.pi * freq ≤ Real.pi / 2)
    (he : actVector (deckHolonomy freq v (Multiplicative.ofAdd (1, 0))) w =
      Complex.exp (((2 * Real.pi * freq : ℝ) : ℂ) * Complex.I) • w) :
    w 0 ≠ 0 := by
  intro hz
  have hw1 : w 1 ≠ 0 := by
    intro h
    apply hw
    funext i
    fin_cases i
    · exact hz
    · exact h
  let D := deckHolonomy freq v (Multiplicative.ofAdd (1, 0))
  have hc := congrFun he 1
  change ((D : Matrix2).mulVec w) 1 =
    Complex.exp (((2 * Real.pi * freq : ℝ) : ℂ) * Complex.I) * w 1 at hc
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz, mul_zero, zero_add] at hc
  have hphase := mul_right_cancel₀ hw1 hc
  unfold D at hphase
  rw [deckHolonomy_lower_entry] at hphase
  have hexp : -(((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      ((freq * ((1 : ℤ) : ℝ) + v * ((0 : ℤ) : ℝ) : ℝ) : ℂ)) =
      ((-(2 * Real.pi * freq) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp] at hphase
  have him := congrArg Complex.im hphase
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hs := Real.sin_pos_of_pos_of_lt_pi hpos (hle.trans_lt (half_lt_self Real.pi_pos))
  linarith

private theorem upper_eigenvalue (freq v : ℝ) (n : ℤ) (w : Fin 2 → ℂ) (z : ℂ)
    (hw : w 0 ≠ 0)
    (he : actVector (deckHolonomy freq v (Multiplicative.ofAdd (-n, 1))) w = z • w) :
    (deckHolonomy freq v (Multiplicative.ofAdd (-n, 1)) : Matrix2) 0 0 = z := by
  let D := deckHolonomy freq v (Multiplicative.ofAdd (-n, 1))
  have h01 : (D : Matrix2) 0 1 = 0 := rfl
  have hc := congrFun he 0
  change ((D : Matrix2).mulVec w) 0 = z * w 0 at hc
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, zero_mul, add_zero] at hc
  exact mul_right_cancel₀ hw hc

private theorem phase_difference (freq vF vR : ℝ) (n : ℤ) (z : ℂ)
    (hF : (deckHolonomy freq vF (Multiplicative.ofAdd (-n, 1)) : Matrix2) 0 0 = z)
    (hR : deckHolonomy freq vR (Multiplicative.ofAdd (-n, 1)) = 1) :
    Complex.exp (((2 * Real.pi * (vF - vR) : ℝ) : ℂ) * Complex.I) = z := by
  have hR' : (deckHolonomy freq vR (Multiplicative.ofAdd (-n, 1)) : Matrix2) 0 0 = 1 := by
    rw [hR]
    rfl
  rw [deckHolonomy_upper_entry] at hF hR'
  let f := fun v : ℝ => ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
    ((freq * ((-n : ℤ) : ℝ) + v * ((1 : ℤ) : ℝ) : ℝ) : ℂ)
  have heq : ((2 * Real.pi * (vF - vR) : ℝ) : ℂ) * Complex.I = f vF - f vR := by
    unfold f
    push_cast
    ring
  change Complex.exp (f vF) = z at hF
  change Complex.exp (f vR) = 1 at hR'
  rw [heq, Complex.exp_sub, hF, hR', div_one]

theorem the_actual_preferred_eigenline_cancels_the_same_integer_framing_and_uses_two_independent_based_frames :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m) (hx : x ∈ spectralParameters m),
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    let R := sourceReferenceModel m hm (oldResidue m x)
    let F := fullSourceRepresentation m hm (oldResidue m x)
    let μ := complementMeridian K
    let L := preferredLongitude m
    let n := correctionInteger m
    let β := (KnotHolonomy.concretePhaseModel m hm).beta (2 * Real.pi * (x : ℝ))
    R L = 1 ∧
    ∀ (vR vF : ℝ) (qR qF : SU2),
      R L = qR * deckHolonomy (x : ℝ) vR (Multiplicative.ofAdd (-n, 1)) * qR⁻¹ →
      F μ = qF * deckHolonomy (x : ℝ) vF (Multiplicative.ofAdd (1, 0)) * qF⁻¹ →
      F L = qF * deckHolonomy (x : ℝ) vF (Multiplicative.ofAdd (-n, 1)) * qF⁻¹ →
      Complex.exp (((2 * Real.pi * (vF - vR) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((β : ℂ) * Complex.I) := by
  intro m hm x hx K R F μ L n β
  have hRL : R L = 1 := reference_preferred m hm x
  refine ⟨hRL, ?_⟩
  intro vR vF qR qF hR hμ hL
  have hdeck : deckHolonomy (x : ℝ) vR (Multiplicative.ofAdd (-n, 1)) = 1 := by
    have hc := hR.symm.trans hRL
    have hd := congrArg (fun g : SU2 => qR⁻¹ * g * qR) hc
    simpa only [mul_assoc, inv_mul_cancel, mul_one, one_mul, inv_mul_cancel_left] using hd
  obtain ⟨hv, heμ, heL⟩ :=
    SourceExistingFamilyTransport.source_actual_preferred_eigenphases m hm x hx
  rw [old_sourceRepresentation_eq_full] at heμ heL
  let v := SourceExistingFamilyTransport.sourceEigenvector m hm x hx
  let w := actVector qF⁻¹ v
  have hw : w ≠ 0 := act_ne_zero qF v hv
  have hwμ : actVector (deckHolonomy (x : ℝ) vF (Multiplicative.ofAdd (1, 0))) w =
      Complex.exp (((2 * Real.pi * (x : ℝ) : ℝ) : ℂ) * Complex.I) • w :=
    move_eigenvector qF _ (F μ) v _ hμ heμ
  have hwL : actVector (deckHolonomy (x : ℝ) vF (Multiplicative.ofAdd (-n, 1))) w =
      Complex.exp ((β : ℂ) * Complex.I) • w :=
    move_eigenvector qF _ (F L) v _ hL heL
  obtain ⟨hpos, hle⟩ := RepresentationInput.angle_pos_le_pi_half m hm x
  have h0 := upper_nonzero (x : ℝ) vF w hw hpos hle hwμ
  exact phase_difference (x : ℝ) vF vR n _ (upper_eigenvalue _ _ n w _ h0 hwL) hdeck

end KnotHolonomy.ProofExecution20261113.OriginalPreferredEigenlineReadsTheFullMinusReferenceDeckPhase
