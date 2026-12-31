import KnotHolonomy.Dots.Development.SphereIntegration.ConeOneFormPairing
import KnotHolonomy.Dots.Development.ChernSimonsFunctional.ConeFrameVolumeBasis
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeHodgeTwo

/-! The actual Hilbert-valued wedge pairing and its genuine oriented cone-volume coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ChernSimonsFunctional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The unchanged target Hilbert inner product as a real bilinear map. -/
def coneInnerBilinear : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u := (innerSL ℝ u).toLinearMap
  map_add' u v := by ext w; exact inner_add_left u v w
  map_smul' r u := by
    ext v
    change ⟪r • u, v⟫_ℝ = r * ⟪u, v⟫_ℝ
    simp only [real_inner_smul_left]

/-- Forget only continuity of the original two-form; the actual tangent carrier is retained. -/
def nativeBilinearToLinear (K : Representative) (p : Complement K)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V) :
    TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] V where
  toFun u := (W u).toLinearMap
  map_add' u v := by ext w; exact congrArg (fun L => L w) (map_add W u v)
  map_smul' r u := by ext v; exact congrArg (fun L => L v) (map_smul W r u)

def nativeInnerWedge (K : Representative) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] V)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) : TangentSpace (𝓡 3) p [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  cyclicPairingAlternating coneInnerBilinear a.toLinearMap (nativeBilinearToLinear K p W) hW

@[simp] theorem nativeInnerWedge_apply (K : Representative) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] V)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeInnerWedge K p a W hW v =
      ⟪a (v 0), W (v 1) (v 2)⟫_ℝ + ⟪a (v 1), W (v 2) (v 0)⟫_ℝ +
      ⟪a (v 2), W (v 0) (v 1)⟫_ℝ := rfl

/-- Exact unit-normalized positive Hodge coefficient; no extra factor two appears. -/
theorem nativeInnerWedge_eq_cone_volume (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] V)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeInnerWedge K p a W hW v =
      nativeConeOneFormInner K nu z₀ p a (patchedConeHodgeTwo K nu z₀ p W) *
        patchedConeVolumeForm K nu z₀ p v := by
  rw [nativeThreeForm_eq_cone_coefficient K hnu z₀ p]
  congr 1
  simp [nativeInnerWedge_apply, nativeConeOneFormInner, patchedConeHodgeTwo_frame K hnu,
    Fin.sum_univ_three, coneHodgeFirst, coneHodgeSecond]

/-- In the true coordinate frame the signed volume is the positive coordinate density. -/
theorem nativeInnerWedge_coordinates (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] V)
    (W : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p →L[ℝ] V)
    (hW : ∀ u, W u u = 0) :
    nativeInnerWedge K p a W hW
      (fun i => complementCoordinateFrame K z₀ p (Pi.single i 1)) =
      nativeConeOneFormInner K nu z₀ p a (patchedConeHodgeTwo K nu z₀ p W) *
        nativeConeCoordinateDensity K nu z₀ p := by
  rw [nativeInnerWedge_eq_cone_volume K hnu z₀, patchedConeVolumeForm_coordinates,
    ← nativeConeCoordinateDensity_eq_sqrt_det]

end KnotHolonomy.Dots.Development.SphereIntegration
