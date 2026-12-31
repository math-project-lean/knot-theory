import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarDeckGenerators
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalParallelTransport

/-! Actual initial diagonal-axis preservation and literal peripheral deck factors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] complement_locallyPathConnected

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  (ρ : S → (FundamentalGroup (Complement K) b →* SU2))
  (hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
  (A0 : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA0 : ∀ x v, A0 x v ∈ su2)
  (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2))
  (hflat0 : ∀ x, complementCurvature K A0 x = 0)
  (hhol0 : complementFlatHolonomy K A0 hA0 hreg0 hflat0 b = ρ ⟨0, h0⟩)

variable (η : Path.Homotopic.Quotient b (collarComplementCover K 0))

/-- The exact initial original-form equality transfers its genuine coefficient
symmetry to the full collar frame; no adjoint-only frame is used. -/
theorem complementFamilyCollarFrame_initial_commutes_H
    (hH : ∀ x v, A0 x v * H = H * A0 x v) (w : CollarLogCoordinates) :
    (complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
      (w, ⟨0, h0⟩) : Matrix2) * H =
      H * (complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
        (w, ⟨0, h0⟩) : Matrix2) := by
  apply familyPullbackFrame_commutes_H
    (complementSimplyConnectedOpenCover K)
    (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (fun t i x hx => complementBasedFamilyFrame_mdifferentiableAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t i hx)
    (fun t i x hx v => complementBasedFamilyForm_frame_PDE K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i t hx v)
    ⟨collarComplementCover K, (collarComplementCover_contMDiff K).continuous⟩ η
    (fun v => Path.Homotopic.Quotient.mk (Path.segment 0 v)) ⟨0, h0⟩ _ w
  intro x v
  rw [complementBasedFamilyForm_initial K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0]
  exact hH x v

/-- The exact positive meridian phase is the right deck multiplier of the
constructed full frame, after the actual generator/cast identification. -/
theorem complementFamilyCollarFrame_meridian (θ : S → ℝ)
    (hθ : ∀ t, ρ t (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K))) =
        Family.SU2Characters.meridian (θ t)) (w : CollarLogCoordinates) (t : S) :
    complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
      (w + (0, (0, 2 * Real.pi)), t) =
      complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (w, t) *
        Family.SU2Characters.meridian (θ t) := by
  have he := complementFamilyCollarFrame_deck K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
    collarMeridianDeck (collarComplementCover_meridian_period K) w t
  rw [collarBasedDeckClass_meridian, hθ] at he
  exact he

/-- The unrestricted geometric longitude phase is the other full right deck
multiplier, with the same actual access path and positive radius. -/
theorem complementFamilyCollarFrame_longitude (α : S → ℝ)
    (hα : ∀ t, ρ t (radialPeripheralHom K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) (η.cast rfl (collarRadialBase_eq K)) peripheralLongitudeTorusClass) =
        Family.SU2Characters.meridian (α t)) (w : CollarLogCoordinates) (t : S) :
    complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
      (w + (2 * Real.pi, (0, 0)), t) =
      complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (w, t) *
        Family.SU2Characters.meridian (α t) := by
  have he := complementFamilyCollarFrame_deck K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η
    collarLongitudeDeck (collarComplementCover_longitude_period K) w t
  rw [collarBasedDeckClass_longitude, hα] at he
  exact he

end KnotHolonomy.Dots.Development.FlatCorrespondence
