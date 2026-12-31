import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalFamily
import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeFrameFamilyRegularity
import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeConnectionPathReparam

/-! Genuine joint regularity of the constructed original family, and its
explicit smooth-parameter consumer on the shared NativeConnectionPath carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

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

local instance originalFamilyRegularity_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
include hhol0

/-- The original family has actual joint spatial-tangent/parameter C∞,
derived through the genuine tangent-product inclusion and frame descent. -/
theorem complementOriginalFamilyForm_joint_contMDiff :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × S =>
        complementOriginalFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 z.2 z.1.proj z.1.2) :=
  nativeFrameConnection_family_contMDiff (𝓡 3) 𝓘(ℝ, ℝ) (complementSimplyConnectedOpenCover K) p ρ _
    (fun t i j x => complementOriginalFamilyFrame_transition K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun i z hz => (complementOriginalFamilyFrame_contMDiffAt K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 i hz.1).contMDiffWithinAt)

/-- A supplied genuinely smooth real-time parameter map into the actual
interval gives the shared original connection-path carrier, without extending
the interval family by arbitrary values outside its smooth domain. -/
def complementOriginalFamily_nativePath (χ : ℝ → S)
    (hχ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ χ) : NativeConnectionPath K :=
  nativeConnectionPath_reparam K S
    (complementOriginalFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (complementOriginalFamilyForm_su2 K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (complementOriginalFamilyForm_joint_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0) χ hχ

/-- Every slice of this shared native path has the proved actual flatness. -/
theorem complementOriginalFamily_nativePath_flat (χ : ℝ → S)
    (hχ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ χ) (t : ℝ) (x : Complement K) :
    complementCurvature K ((complementOriginalFamily_nativePath K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 hhol0 χ hχ).val t) x = 0 :=
  complementOriginalFamilyForm_flat K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 (χ t) x

/-- A true zero-preserving parameter map retains the literal initial A0. -/
theorem complementOriginalFamily_nativePath_initial (χ : ℝ → S)
    (hχ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ χ) (hχ0 : χ 0 = ⟨0, h0⟩) :
    (complementOriginalFamily_nativePath K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 χ hχ).val 0 = A0 := by
  change complementOriginalFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 (χ 0) = A0
  rw [hχ0]
  exact complementOriginalFamilyForm_initial K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0

end KnotHolonomy.Dots.Development.FlatCorrespondence
