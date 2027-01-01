import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore

/-! Reconstruct genuine native smooth extended sections from their SAME
fixed-cone orthonormal coordinates. The reconstructed one-form acts on the
original tangent spaces through the actual patched-cone coframe. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone

variable (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)

theorem nativeSmoothCoordinate_component (g : Complement K → RealForm)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ g) (i : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun p => g p i) :=
  (PiLp.proj 2 (fun _ : Fin 4 => HilbertSU2) i : RealForm →L[ℝ] HilbertSU2).contMDiff.comp hg

include hnu in
theorem nativeSmoothCoordinate_covector_evaluation (g : Complement K → RealForm)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ g) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ,HilbertSU2) ∞
      (fun v : TangentBundle (𝓡 3) (Complement K) =>
        (fiberReconstruct K nu z₀ v.proj (g v.proj)).2 v.2) := by
  simp only [fiberReconstruct, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  apply contMDiff_finsetSum
  intro i _
  exact (patchedConeCoframe_contMDiff K hnu z₀ i).smul
    ((nativeSmoothCoordinate_component K g hg i.succ).comp
      (contMDiff_proj (TangentSpace (𝓡 3))))

def nativeSmoothExtendedFromCoordinates (g : Complement K → RealForm)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ g) : SmoothExtended K :=
  (⟨fun p => g p 0,
      (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mpr
        (nativeSmoothCoordinate_component K g hg 0)⟩,
    ⟨fun p => (fiberReconstruct K nu z₀ p (g p)).2,
      tangentForm_section_contMDiff_of_evaluation (𝓡 3) _
        (nativeSmoothCoordinate_covector_evaluation K hnu z₀ g hg)⟩)

theorem nativeSmoothExtendedFromCoordinates_field (g : Complement K → RealForm)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ g) :
    smoothNativeField K (nativeSmoothExtendedFromCoordinates K hnu z₀ g hg) =
      fun p => fiberReconstruct K nu z₀ p (g p) := rfl

theorem nativeSmoothExtendedFromCoordinates_coordinates (g : Complement K → RealForm)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ g) :
    fieldCoordinates K nu z₀
      (smoothNativeField K (nativeSmoothExtendedFromCoordinates K hnu z₀ g hg)) = g := by
  funext p
  exact fiberCoordinates_reconstruct K hnu z₀ p (g p)

theorem nativeSmoothExtendedFromCoordinates_compact (g : Complement K → RealForm)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ,RealForm) ∞ g) (hs : HasCompactSupport g) :
    HasCompactSupport (fieldCoordinates K nu z₀
      (smoothNativeField K (nativeSmoothExtendedFromCoordinates K hnu z₀ g hg))) := by
  rw [nativeSmoothExtendedFromCoordinates_coordinates K hnu z₀ g hg]
  exact hs

end KnotHolonomy.ContractRevision20261020.NativeFredholm
