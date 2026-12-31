import KnotHolonomy.Dots.Development.SphereIntegration.ChartSmoothInverse
import KnotHolonomy.Family.KnotComplement

/-! A genuine single oriented coordinate domain for the fixed actual open
Complement K. Its omitted pole is the actual point K z₀, and the codomain is
an open subset of the explicit Pi-coordinate R3; the inherited complement
atlas and every supplied knot representative remain unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- The actual coordinate preimage of the genuine open complement. -/
def complementCoordinateOpen (K : Representative) (z₀ : Circle) : TopologicalSpace.Opens R3 :=
  ⟨(rotatedChart (K z₀)) ⁻¹' (range K)ᶜ,
    (complement_isOpen K).preimage (rotatedChart_contMDiff (K z₀)).continuous⟩

theorem complementPoint_ne_pole (K : Representative) (z₀ : Circle) (p : Complement K) :
    (p : S3) ≠ K z₀ := by
  intro h
  apply p.property
  exact ⟨z₀, h.symm⟩

/-- Actual forward coordinates on every point of the open complement. -/
def complementCoordinates (K : Representative) (z₀ : Circle) (p : Complement K) : R3 :=
  rotatedChartInverse (K z₀) p

theorem complementCoordinates_contMDiff (K : Representative) (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞ (complementCoordinates K z₀) := by
  intro p
  exact (rotatedChartInverse_contMDiffAt (K z₀) p (complementPoint_ne_pole K z₀ p)).comp p
    contMDiff_subtype_val.contMDiffAt

theorem complementCoordinates_mem (K : Representative) (z₀ : Circle) (p : Complement K) :
    complementCoordinates K z₀ p ∈ complementCoordinateOpen K z₀ := by
  change rotatedChart (K z₀) (rotatedChartInverse (K z₀) (p : S3)) ∉ range K
  rw [rotatedChart_right_inv _ _ (complementPoint_ne_pole K z₀ p)]
  exact p.property

/-- The inverse uses the actual rotated sphere map, restricted to its literal
preimage of the knot complement. -/
def complementParametrization (K : Representative) (z₀ : Circle)
    (x : complementCoordinateOpen K z₀) : Complement K :=
  ⟨rotatedChart (K z₀) x, x.property⟩

theorem complementParametrization_contMDiff (K : Representative) (z₀ : Circle) :
    ContMDiff 𝓘(ℝ, R3) (𝓡 3) ∞ (complementParametrization K z₀) := by
  apply (ContMDiff.subtypeVal_comp_iff (complementOpen K) _).mp
  exact (rotatedChart_contMDiff (K z₀)).comp contMDiff_subtype_val

/-- Actual diffeomorphism onto the open coordinate domain, with no new
manifold structure placed on the fixed Complement K. -/
def complementCoordinateDiffeomorph (K : Representative) (z₀ : Circle) :
    Complement K ≃ₘ⟮𝓡 3, 𝓘(ℝ, R3)⟯ complementCoordinateOpen K z₀ where
  toFun p := ⟨complementCoordinates K z₀ p, complementCoordinates_mem K z₀ p⟩
  invFun := complementParametrization K z₀
  left_inv p := by
    apply Subtype.ext
    exact rotatedChart_right_inv _ _ (complementPoint_ne_pole K z₀ p)
  right_inv x := by
    apply Subtype.ext
    exact rotatedChart_left_inv _ x
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (complementCoordinateOpen K z₀) _).mp
    exact complementCoordinates_contMDiff K z₀
  contMDiff_invFun := complementParametrization_contMDiff K z₀

@[simp] theorem complementCoordinateDiffeomorph_apply (K : Representative) (z₀ : Circle)
    (p : Complement K) :
    (complementCoordinateDiffeomorph K z₀ p : R3) = complementCoordinates K z₀ p := rfl

@[simp] theorem complementCoordinateDiffeomorph_symm_apply (K : Representative) (z₀ : Circle)
    (x : complementCoordinateOpen K z₀) :
    ((complementCoordinateDiffeomorph K z₀).symm x : S3) = rotatedChart (K z₀) x := rfl

/-- A genuine compact subset of the open complement has compact coordinate
image in all of R3, even though the open coordinate domain need not be bounded. -/
theorem complementCoordinates_image_compact (K : Representative) (z₀ : Circle)
    {s : Set (Complement K)} (hs : IsCompact s) :
    IsCompact (complementCoordinates K z₀ '' s) :=
  hs.image (complementCoordinates_contMDiff K z₀).continuous

end KnotHolonomy.Dots.Development.SphereIntegration
