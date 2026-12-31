import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFamilyRelativeGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthCollarAngles

/-! The actual signed birth family has a constructed smooth relative collar
gauge on a genuine neighborhood of birth. Its peripheral phase inputs are
discharged from the explicit geometric group and positive-meridian data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (m : ℕ) (hm : 2 ≤ m)
  (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
  (A0 : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA0 : ∀ x v, A0 x v ∈ su2)
  (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2))
  (hflat0 : ∀ x, complementCurvature K A0 x = 0)
  (hhol0 : complementFlatHolonomy K A0 hA0 hreg0 hflat0 b =
    birthComplementRepresentation K b m hm e (birthParameterZero m hm))

/-- The existing constructed original family, with the actual signed birth
representation and its genuine interval inserted. -/
def birthBasedOriginalForm : birthParameterOpen m hm → TangentMatrixForm (𝓡 3) (M := Complement K) :=
  complementBasedFamilyForm K b p (birthParameterOpen m hm) (by exact convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e) A0 hA0 hreg0 hflat0

include hhol0 in
/-- The actual local parameter restriction and real longitude lift are
constructed. The resulting smooth full-SU2 collar gauge is literally one at
birth and satisfies the native source equation for the genuine original family. -/
theorem exists_birth_relativeCollarGauge
    (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) = Family.CPresentation.meridian m)
    (hH : ∀ x v, A0 x v * H = H * A0 x v) :
    ∃ V : TopologicalSpace.Opens (birthParameterOpen m hm),
    ∃ h0V : birthParameterZero m hm ∈ V,
    ∃ α : birthParameterOpen m hm → ℝ,
    ∃ g : collarSourceOpen (innerRadius K) × V → SU2,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : V => α t.val) ∧
      (∀ t, Family.SU2Characters.meridian (α t) = birthComplementRepresentation K b m hm e t
        (radialPeripheralHom K b (collarBaseRadius K) (collarBaseRadius_pos K)
          (collarBaseRadius_lt_tube K) (collarRadialWhisker K b p) peripheralLongitudeTorusClass)) ∧
      ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)) ∧
      (∀ x, g (x, ⟨birthParameterZero m hm, h0V⟩) = 1) ∧
      ∀ (t : V) (x : collarSourceOpen (innerRadius K)) (v : TangentSpace sourceModel x),
        manifoldGaugeTransform sourceModel
          (manifoldPullback sourceModel (𝓡 3)
            (birthBasedOriginalForm K b p m hm e A0 hA0 hreg0 hflat0 t.val) (collarTubeMap K))
          (fun y => g (y, t)) x v =
          manifoldPullback sourceModel (𝓡 3) A0 (collarTubeMap K) x v -
            collarPhaseDifferenceCovector (innerRadius K) (⟨birthParameterZero m hm, h0V⟩ : V)
              (fun t : V => birthPhaseAngle m t.val.val) (fun t : V => α t.val) t x v • H := by
  let S := birthParameterOpen m hm
  have hS : Convex ℝ (S : Set ℝ) := convex_Ioo _ _
  let η := p (collarComplementCover K 0)
  obtain ⟨V, h0V, α, hα, hθ, hαval, hθval⟩ := exists_birth_collarAngles K b m hm e
    (collarBaseRadius K) (collarBaseRadius_pos K) (collarBaseRadius_lt_tube K)
    (collarRadialWhisker K b p) hμ
  let t0 : V := ⟨birthParameterZero m hm, h0V⟩
  let f : V → S := Subtype.val
  let θ : V → ℝ := fun t => birthPhaseAngle m t.val.val
  let a : V → ℝ := fun t => α t.val
  have hfs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := contMDiff_subtype_val
  have hθs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ θ := by
    intro t
    exact contMDiffAt_subtype_iff.mpr ((hθ t.val t.property).contMDiffAt (V.isOpen.mem_nhds t.property))
  have hαs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ a := by
    intro t
    exact contMDiffAt_subtype_iff.mpr ((hα t.val t.property).contMDiffAt (V.isOpen.mem_nhds t.property))
  have hθv : ∀ t : V, birthComplementRepresentation K b m hm e (f t)
      (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) 1 (η.cast rfl (collarRadialBase_eq K))) =
        Family.SU2Characters.meridian (θ t) := fun t => (hθval t.val).symm
  have hαv : ∀ t : V, birthComplementRepresentation K b m hm e (f t)
      (radialPeripheralHom K b (collarBaseRadius K) (collarBaseRadius_pos K)
        (collarBaseRadius_lt_tube K) (η.cast rfl (collarRadialBase_eq K)) peripheralLongitudeTorusClass) =
        Family.SU2Characters.meridian (a t) := fun t => (hαval t.val).symm
  let g := complementFamilyRelativeCollarGauge K b p S hS (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
    A0 hA0 hreg0 hflat0 hhol0 η f t0 θ a
  refine ⟨V, h0V, α, g, hαs, hαval, ?_, ?_, ?_⟩
  · exact complementFamilyRelativeCollarGauge_contMDiff K b p S hS (zero_mem_birthParameterInterval m hm)
      (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
      A0 hA0 hreg0 hflat0 hhol0 η 𝓘(ℝ, ℝ) f t0 θ a hθv hαv hfs hθs hαs
  · intro x
    exact complementFamilyRelativeCollarGauge_initial K b p S hS (zero_mem_birthParameterInterval m hm)
      (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
      A0 hA0 hreg0 hflat0 hhol0 η f t0 θ a x
  · intro t x v
    exact complementFamilyRelativeCollarGauge_transform K b p S hS (zero_mem_birthParameterInterval m hm)
      (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
      A0 hA0 hreg0 hflat0 hhol0 η 𝓘(ℝ, ℝ) f t0 rfl θ a hθv hαv hfs hθs hαs hH t x v

end KnotHolonomy.Dots.Development.FlatCorrespondence
