import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarRadialReparam
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSource
import KnotHolonomy.Dots.Development.ReferenceConnection.Cutoff

/-! A genuine globally smooth map from unrestricted cover coordinates into
the actual inner collar of the complement. All tube-range inputs are proved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Filter Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Actual membership in the existing punctured tube source. -/
theorem collarInnerPolar_mem_nativeTube (K : Representative) (w : CollarLogCoordinates) :
    collarInnerPolar (innerRadius K) w ∈ nativeTubeSourceOpen K := by
  have hw := collarInnerPolar_mem (innerRadius_pos K) w
  exact ⟨hw.2.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)), hw.1⟩

/-- The native map has no arbitrary values outside a logarithmic coordinate domain. -/
def collarInnerSource (K : Representative) (w : CollarLogCoordinates) : nativeTubeSourceOpen K :=
  ⟨collarInnerPolar (innerRadius K) w, collarInnerPolar_mem_nativeTube K w⟩

theorem collarInnerSource_contMDiff (K : Representative) :
    ContMDiff 𝓘(ℝ, CollarLogCoordinates) sourceModel ∞ (collarInnerSource K) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) _).mp
  exact collarInnerPolar_contMDiff _

/-- The actual smooth inner-collar cover map into the fixed complement. -/
def collarComplementCover (K : Representative) (w : CollarLogCoordinates) : Complement K :=
  nativeTubeParam K (collarInnerSource K w)

theorem collarComplementCover_contMDiff (K : Representative) :
    ContMDiff 𝓘(ℝ, CollarLogCoordinates) (𝓡 3) ∞ (collarComplementCover K) :=
  (nativeTubeParam_contMDiff K).comp (collarInnerSource_contMDiff K)

@[simp] theorem collarComplementCover_coe (K : Representative) (w : CollarLogCoordinates) :
    (collarComplementCover K w : S3) = tubeMap K (collarInnerPolar (innerRadius K) w) := rfl

theorem collarComplementCover_longitude_period (K : Representative) (w : CollarLogCoordinates) :
    collarComplementCover K (w + (2 * Real.pi, (0, 0))) = collarComplementCover K w := by
  apply Subtype.ext
  simp only [collarComplementCover_coe, collarInnerPolar_longitude_period]

theorem collarComplementCover_meridian_period (K : Representative) (w : CollarLogCoordinates) :
    collarComplementCover K (w + (0, (0, 2 * Real.pi))) = collarComplementCover K w := by
  apply Subtype.ext
  simp only [collarComplementCover_coe, collarInnerPolar_meridian_period]

end KnotHolonomy.Dots.Development.FlatCorrespondence
