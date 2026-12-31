import KnotHolonomy.Dots.Development.SphereIntegration.ComplementChart
import Mathlib.Topology.Algebra.Support

/-! Genuine compactly supported functions on the fixed open complement admit
smooth zero extensions in its actual global coordinate domain. The zero
extension is the native Function.extend construction; compact support, rather
than an assumed boundary regularity certificate, justifies smooth gluing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Topology
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

section ZeroSupport
variable {V : Type*} [Zero V]

/-- Pull the actual function through the proved complement diffeomorphism and
extend by zero outside the literal open coordinate domain. -/
def complementCoordinateExtension (K : Representative) (z₀ : Circle)
    (f : Complement K → V) : R3 → V :=
  Subtype.val.extend (f ∘ (complementCoordinateDiffeomorph K z₀).symm) 0

theorem complementCoordinateExtension_apply (K : Representative) (z₀ : Circle)
    (f : Complement K → V) (p : Complement K) :
    complementCoordinateExtension K z₀ f (complementCoordinates K z₀ p) = f p := by
  change Subtype.val.extend (f ∘ (complementCoordinateDiffeomorph K z₀).symm) 0
    ((complementCoordinateDiffeomorph K z₀ p : complementCoordinateOpen K z₀) : R3) = f p
  rw [Subtype.val_injective.extend_apply, Function.comp_apply,
    (complementCoordinateDiffeomorph K z₀).symm_apply_apply]

theorem complementCoordinateExtension_zero (K : Representative) (z₀ : Circle)
    (f : Complement K → V) {x : R3} (hx : x ∉ complementCoordinateOpen K z₀) :
    complementCoordinateExtension K z₀ f x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

theorem complementCoordinateExtension_hasCompactSupport (K : Representative) (z₀ : Circle)
    {f : Complement K → V} (hf : HasCompactSupport f) :
    HasCompactSupport (complementCoordinateExtension K z₀ f) :=
  (hf.comp_isClosedEmbedding (complementCoordinateDiffeomorph K z₀).symm.toHomeomorph.isClosedEmbedding)
    |>.extend_zero continuous_subtype_val

/-- The closed support stays inside the actual open coordinate domain, so
there is a genuine zero neighborhood at every point of its exterior. -/
theorem complementCoordinateExtension_tsupport_subset (K : Representative) (z₀ : Circle)
    {f : Complement K → V} (hf : HasCompactSupport f) :
    tsupport (complementCoordinateExtension K z₀ f) ⊆ complementCoordinateOpen K z₀ := by
  have hs := (hf.comp_isClosedEmbedding
    (complementCoordinateDiffeomorph K z₀).symm.toHomeomorph.isClosedEmbedding)
      |>.tsupport_extend_zero_subset continuous_subtype_val
  intro x hx
  obtain ⟨y, _, rfl⟩ := hs hx
  exact y.property

end ZeroSupport

section Smooth
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual global smoothness of the zero extension, proved from native compact
support and the genuine manifold-coordinate pullback. -/
theorem complementCoordinateExtension_contDiff (K : Representative) (z₀ : Circle)
    {f : Complement K → V} (hs : HasCompactSupport f)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) :
    ContDiff ℝ ∞ (complementCoordinateExtension K z₀ f) := by
  have hsc := hs.comp_isClosedEmbedding
    (complementCoordinateDiffeomorph K z₀).symm.toHomeomorph.isClosedEmbedding
  have hfc := hf.comp (complementCoordinateDiffeomorph K z₀).symm.contMDiff
  exact (ContMDiff.extend_zero hsc hfc).contDiff

end Smooth
end KnotHolonomy.Dots.Development.SphereIntegration
