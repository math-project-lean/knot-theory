import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeFrameCoefficients

/-! A genuine globally smooth orthonormal spanning frame for the actual
patched native metric. It depends on K, the fixed cone parameter and an
implementation chart anchor, never on the connection holonomy parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold Bundle
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Actual normalized tangent vectors, transported through the actual round frame. -/
def patchedConeFrame (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (i : Fin 3) : TangentSpace (𝓡 3) p :=
  complementRoundFrame K z₀ p (gsThreeNormalized (patchedConeCoefficientBilin K nu z₀ p) i)

/-- The corresponding actual coefficient-to-tangent linear map. -/
def patchedConeFrameMap (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    R3 →ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (complementRoundFrame K z₀ p).toLinearMap.comp (gsThreeLinear (patchedConeCoefficientBilin K nu z₀ p))

theorem patchedConeFrameMap_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (x : R3) :
    patchedConeFrameMap K nu z₀ p x = ∑ i : Fin 3, x i • patchedConeFrame K nu z₀ p i := by
  change complementRoundFrame K z₀ p (gsThreeLinear _ x) = _
  rw [gsThreeLinear_apply, map_sum]
  simp only [map_smul, patchedConeFrame]

theorem patchedConeFrame_inner (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (i j : Fin 3) :
    patchedConeInner K nu p (patchedConeFrame K nu z₀ p i) (patchedConeFrame K nu z₀ p j) =
      if i = j then 1 else 0 := by
  rw [patchedConeFrame, patchedConeFrame, ← patchedConeCoefficientBilin_apply]
  exact gsThreeNormalized_inner _ (patchedConeCoefficientBilin_isSymm K nu z₀ p)
    (patchedConeCoefficientBilin_posDef K hnu z₀ p) i j

theorem patchedConeFrameMap_inner (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (x y : R3) :
    patchedConeInner K nu p (patchedConeFrameMap K nu z₀ p x) (patchedConeFrameMap K nu z₀ p y) =
      ∑ i : Fin 3, x i * y i := by
  change patchedConeInner K nu p (complementRoundFrame K z₀ p (gsThreeLinear _ x))
    (complementRoundFrame K z₀ p (gsThreeLinear _ y)) = _
  rw [← patchedConeCoefficientBilin_apply]
  exact gsThreeLinear_inner _ (patchedConeCoefficientBilin_isSymm K nu z₀ p)
    (patchedConeCoefficientBilin_posDef K hnu z₀ p) x y

theorem patchedConeFrameMap_surjective (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : Surjective (patchedConeFrameMap K nu z₀ p) :=
  (complementRoundFrame_surjective K z₀ p).comp
    (gsThreeLinear_surjective _ (patchedConeCoefficientBilin_isSymm K nu z₀ p)
      (patchedConeCoefficientBilin_posDef K hnu z₀ p))

/-- Exact finite expansion in the already proved native round frame. -/
theorem complementRoundFrame_expansion (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : R3) :
    complementRoundFrame K z₀ p x = ∑ i : Fin 3, x i • complementRoundFrame K z₀ p (Pi.single i 1) := by
  have hx : (∑ i : Fin 3, x i • (Pi.single i 1 : R3)) = x := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [← hx, map_sum]
  simp only [map_smul]

/-- A varying smooth coefficient vector yields a genuinely smooth native tangent section. -/
theorem complementRoundFrame_contMDiff_apply (K : Representative) (z₀ : Circle)
    (x : Complement K → R3) (hx : ContMDiff (𝓡 3) 𝓘(ℝ, R3) ∞ x) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p, complementRoundFrame K z₀ p (x p)⟩ :
        TangentBundle (𝓡 3) (Complement K))) := by
  have hsum : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p, ∑ i : Fin 3,
        x p i • complementRoundFrame K z₀ p (Pi.single i 1)⟩ : TangentBundle (𝓡 3) (Complement K))) :=
    ContMDiff.sum_section (fun i _ => (contMDiff_pi_space.mp hx i).smul_section
      (complementRoundFrame_contMDiff K z₀ (Pi.single i 1)))
  convert hsum using 1
  funext p
  exact congrArg (fun v : TangentSpace (𝓡 3) p => (⟨p, v⟩ : TangentBundle (𝓡 3) (Complement K)))
    (complementRoundFrame_expansion K z₀ p (x p))

/-- The constructed orthonormal frame is actually globally smooth in the native tangent bundle. -/
theorem patchedConeFrame_contMDiff (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (i : Fin 3) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p : Complement K => (⟨p, patchedConeFrame K nu z₀ p i⟩ :
        TangentBundle (𝓡 3) (Complement K))) :=
  complementRoundFrame_contMDiff_apply K z₀ _ (gsThreeNormalized_native_contMDiff K hnu z₀ i)

end KnotHolonomy.Dots.Development.SphereIntegration
