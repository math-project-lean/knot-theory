import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialPeripheralPhase
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridionalBoundary

/-! The exact radial torus meridian is the existing basedRadialMeridian,
with its actual positive circle, radius, basepoint and whisker unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Topology.CircleFundamentalGroup
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (K : Representative) (b : Complement K)
  (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
  (η : Path.Homotopic.Quotient b (radialTubePoint K r hr hrR (1, 1)))

/-- Literal equality of the actual class with the previously used positive
normal meridian. No abstract cyclic identification or inverse is introduced. -/
theorem radialPeripheralHom_meridian :
    radialPeripheralHom K b r hr hrR η peripheralMeridianTorusClass =
      basedRadialMeridian K b r hr hrR 1 η := by
  change (η.trans (Path.Homotopic.Quotient.map
      (Path.Homotopic.prod (Path.Homotopic.Quotient.refl (1 : Circle))
        (Path.Homotopic.Quotient.mk positiveLoop))
      ⟨radialTubePoint K r hr hrR, (radialTubePoint_contMDiff K r hr hrR).continuous⟩)).trans η.symm =
    (η.trans (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk positiveLoop)
      ⟨radialMeridianCircleMap K r hr hrR 1,
        (radialMeridianCircleMap K r hr hrR 1).contMDiff.continuous⟩)).trans η.symm
  congr 2

/-- The actual chosen longitude commutes with the exact old meridian class. -/
theorem radialLongitude_commutes_basedRadialMeridian :
    Commute (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass)
      (basedRadialMeridian K b r hr hrR 1 η) := by
  rw [← radialPeripheralHom_meridian K b r hr hrR η]
  exact radialPeripheralClasses_commute K b r hr hrR η

/-- The phase construction consumes the existing literal based meridian input,
and derives its smooth local longitude lift on the actual parameter manifold. -/
theorem exists_radialLongitudeAngle_of_basedMeridian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    (ρ : M → (FundamentalGroup (Complement K) b →* SU2))
    (θ : M → ℝ) (hθ : ∀ x, Real.sin (θ x) ≠ 0)
    (hμ : ∀ x, ρ x (basedRadialMeridian K b r hr hrR 1 η) = Family.SU2Characters.meridian (θ x))
    (hs : ∀ γ, ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (ρ x γ : Matrix2))) (a : M) :
    ∃ V : Set M, IsOpen V ∧ a ∈ V ∧ ∃ α : M → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ α V ∧
      ∀ x, Family.SU2Characters.meridian (α x) =
        ρ x (radialPeripheralHom K b r hr hrR η peripheralLongitudeTorusClass) := by
  apply exists_radialLongitudeAngle K b r hr hrR η I ρ θ hθ _ hs a
  intro x
  rw [radialPeripheralHom_meridian K b r hr hrR η]
  exact hμ x

end KnotHolonomy.Dots.Development.FlatCorrespondence
