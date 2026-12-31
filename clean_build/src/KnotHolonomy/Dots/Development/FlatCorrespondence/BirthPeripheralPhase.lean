import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialPeripheralMeridian
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthFamilyBundle

/-! The proved signed birth family has a genuine local smooth geometric
longitude angle after the explicit actual based meridian identification.
All noncentrality and word smoothness premises are discharged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The actual signed birth interval stays uniformly away from central
meridian values, including its reducible parameter zero. -/
theorem birthInterval_meridian_noncentral (m : ℕ) (hm : 2 ≤ m)
    (t : birthParameterOpen m hm) : Real.sin (birthPhaseAngle m t.val) ≠ 0 := by
  have hs := (birthParameter_bounds m hm t.property).2.2.2.1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hpos : 0 < (1 : ℝ) / (4 * (m : ℝ)) := by positivity
  exact (lt_trans hpos hs).ne'

variable (K : Representative) (b : Complement K) (m : ℕ) (hm : 2 ≤ m)
  (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
  (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
  (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1)))
  (hμ : e (basedRadialMeridian K b r hr hrR 1 η) = Family.CPresentation.meridian m)

include hμ in
/-- The exact actual positive normal-circle image follows from the supplied
literal based meridian equality, with no mirror or inverse substitution. -/
theorem birthComplementRepresentation_basedRadialMeridian (t : birthParameterOpen m hm) :
    birthComplementRepresentation K b m hm e t (basedRadialMeridian K b r hr hrR 1 η) =
      Family.SU2Characters.meridian (birthPhaseAngle m t.val) := by
  change birthRepresentationCurve m hm t.val (e (basedRadialMeridian K b r hr hrR 1 η)) = _
  rw [hμ, birthRepresentationCurve_of_mem m hm t.property]
  simp only [Family.CPresentation.meridian, birthRepresentation_generator, birthGenerators_a]
  rfl

include hμ in
/-- A genuine smooth local longitude angle for the actual signed birth family.
Only the actual group and meridian identifications remain geometric inputs;
the chosen geometric longitude's angle and period are unrestricted. -/
theorem exists_birth_radialLongitudeAngle (a : birthParameterOpen m hm) :
    ∃ V : Set (birthParameterOpen m hm), IsOpen V ∧ a ∈ V ∧
      ∃ α : birthParameterOpen m hm → ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ α V ∧
        ∀ t, Family.SU2Characters.meridian (α t) =
          birthComplementRepresentation K b m hm e t
            (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass) :=
  exists_radialLongitudeAngle_of_basedMeridian K b r hr hrR η 𝓘(ℝ, ℝ)
    (birthComplementRepresentation K b m hm e)
    (fun t => birthPhaseAngle m t.val) (birthInterval_meridian_noncentral m hm)
    (birthComplementRepresentation_basedRadialMeridian K b m hm e r hr hrR η hμ)
    (birthComplementRepresentation_word_contMDiff K b m hm e) a

end KnotHolonomy.Dots.Development.FlatCorrespondence
