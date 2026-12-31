import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalInnerPatchedTubeUsesTheSamePolarCoefficients

-- The ordered coordinates of the actual contract projection.
private theorem normalCoordinatesAndNorm (z : Model 4) :
    normalProjection z 0 = z 2 ∧ normalProjection z 1 = z 3 ∧
    ‖normalProjection z‖ = normalRadius z ∧
    normalRadius z ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
  have h : normalProjection z 0 = z 2 ∧ normalProjection z 1 = z 3 := by
    simp [normalProjection, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left]
  have hsq : ‖normalProjection z‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, NormalCone.inner_coordinates, h.1, h.2]
    simp only [pow_two]
  have hr : ‖normalProjection z‖ = normalRadius z := by
    unfold normalRadius
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hr] at hsq
  exact ⟨h.1, h.2, hr, hsq⟩

-- The unit angular covector contributes a factor of r in each slot.
set_option maxHeartbeats 900000 in
private theorem normalCoframe (z u : Model 4) (hz : normalProjection z ≠ 0) :
    NormalCone.radialForm (normalProjection z) (normalProjection u) =
      radialCoefficient z u ∧
    NormalCone.angularForm (normalProjection z) (normalProjection u) =
      normalRadius z * angularCoefficient z u := by
  obtain ⟨hz0, hz1, hr, hs⟩ := normalCoordinatesAndNorm z
  obtain ⟨hu0, hu1, _, _⟩ := normalCoordinatesAndNorm u
  have hn : normalRadius z ≠ 0 := by rw [← hr]; exact norm_ne_zero_iff.mpr hz
  constructor
  · rw [NormalCone.radialForm_apply, NormalCone.radialUnit, real_inner_smul_left,
      NormalCone.inner_coordinates, hz0, hz1, hu0, hu1, hr]
    unfold radialCoefficient
    rw [div_eq_mul_inv, mul_comm]
  · have ht :
        ⟪NormalCone.quarterTurn (normalProjection z), normalProjection u⟫_ℝ =
          z 2 * u 3 - z 3 * u 2 := by
      rw [NormalCone.inner_coordinates]
      change -(normalProjection z 1) * normalProjection u 0 +
        normalProjection z 0 * normalProjection u 1 = _
      rw [hz0, hz1, hu0, hu1]
      ring
    rw [NormalCone.angularForm_apply, NormalCone.angularUnit, real_inner_smul_left,
      ht, hr, angularCoefficient, ← hs]
    field_simp

-- Both definitions use the same totalized inverse of the cone integer.
private theorem normalPairing (ν : ℕ) (z u v : Model 4)
    (hz : normalProjection z ≠ 0) :
    NormalCone.metric (ν : ℝ) (normalProjection z)
      (normalProjection u) (normalProjection v) =
      radialCoefficient z u * radialCoefficient z v +
      normalRadius z ^ 2 / (ν : ℝ) ^ 2 *
        angularCoefficient z u * angularCoefficient z v := by
  obtain ⟨hu, hθu⟩ := normalCoframe z u hz
  obtain ⟨hv, hθv⟩ := normalCoframe z v hz
  rw [NormalCone.metric, hu, hv, NormalCone.coneAngularForm_apply,
    NormalCone.coneAngularForm_apply, hθu, hθv, div_eq_mul_inv, ← inv_pow]
  ring

-- Read both components of the same inverse differential. Work in the
-- fixed model before comparing tangents at equal base points.
set_option maxHeartbeats 900000 in
private theorem readInverseDerivative
    (K : Representative) (x : Model 4)
    (c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement K)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4)
    (hc : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x)
    (hp : MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x)
    (hf : DifferentiableAt ℝ f x)
    (ht : c x ∈ puncturedTube K)
    (he : tubeInverse K ∘ c =ᶠ[𝓝 x] fun y => ((p y).1, normalProjection (f y))) :
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let Dc := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let X := fun u => mfderiv (𝓡 3) sourceModel (tubeInverse K) (c x) (Dc u)
    ∀ u, tubeLongitudeForm (tubeInverse K (c x)).1 (X u).1 =
        tubeLongitudeForm (p x).1 (P u).1 ∧
      ((X u).2 : Model 2) = normalProjection (fderiv ℝ f x u) := by
  intro P Dc X u
  have hi : MDifferentiableAt (𝓡 3) sourceModel (tubeInverse K) (c x) :=
    (tubeInverse_contMDiffAt K ht).mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt Completion.surfaceEndModel (𝓡 1)
      (Prod.fst : Circle × Completion.PositiveTime → Circle) (p x) :=
    mdifferentiableAt_fst
  have hfirst : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 1) (Prod.fst ∘ p) x :=
    hπ.comp x hp
  have hn : HasFDerivAt (normalProjection ∘ f)
      (normalProjection.comp (fderiv ℝ f x)) x :=
    normalProjection.hasFDerivAt.comp x hf.hasFDerivAt
  have hsecond : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 2)
      (normalProjection ∘ f) x := hn.differentiableAt.mdifferentiableAt
  have hg : tubeInverse K ∘ c =ᶠ[𝓝 x]
      fun y => ((Prod.fst ∘ p) y, (normalProjection ∘ f) y) := he
  have hd := hg.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := sourceModel)
  have hDp := mfderiv_comp x hπ hp
  rw [mfderiv_fst] at hDp
  have hX : ((X u).1 : Model 1) = (P u).1 ∧
      ((X u).2 : Model 2) = normalProjection (fderiv ℝ f x u) := by
    rw [mfderiv_comp x hi hc, mfderiv_prodMk hfirst hsecond, hDp,
      mfderiv_eq_fderiv, hn.fderiv] at hd
    have hh := DFunLike.congr_fun hd ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  have hbase : (tubeInverse K (c x)).1 = (p x).1 := congrArg Prod.fst he.eq_of_nhds
  have transport : ∀ (a b : Circle), a = b →
      ∀ (v : TangentSpace (𝓡 1) a) (w : TangentSpace (𝓡 1) b),
        (v : Model 1) = w → tubeLongitudeForm a v = tubeLongitudeForm b w := by
    intro a b hab
    subst b
    intro v w hv
    exact congrArg (tubeLongitudeForm a) hv
  exact ⟨transport _ _ hbase _ _ hX.1, hX.2⟩

set_option maxHeartbeats 900000 in
theorem innerPatchedTubeFormula :
    ∀ (K : Representative) (ν : ℕ) (x : Model 4)
    (c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement K)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
    DifferentiableAt ℝ f x →
    c x ∈ puncturedTube K →
    ‖normalProjection (f x)‖ ≤ innerRadius K →
    tubeInverse K ∘ c =ᶠ[𝓝 x] (fun y => ((p y).1, normalProjection (f y))) →
    let L := fderiv ℝ f x
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let Dc := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    ∀ u v, patchedConeInner K (ν : ℝ) (c x) (Dc u) (Dc v) =
      tubeLongitudinalSpeed K (p x).1 ^ 2 *
        tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1 +
      radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
      normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
        angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := by
  intro K ν x c p f hc hp hf ht hr he L P Dc u v
  have hpos : tubeInverse K (c x) = ((p x).1, normalProjection (f x)) :=
    he.eq_of_nhds
  have hθ : (tubeInverse K (c x)).1 = (p x).1 := congrArg Prod.fst hpos
  have hz : (tubeInverse K (c x)).2 = normalProjection (f x) := congrArg Prod.snd hpos
  have hn := tubeInverse_normal_ne_zero K ht
  rw [hz] at hn
  have hnear : ‖(tubeInverse K (c x)).2‖ ≤ innerRadius K := by
    rw [hz]
    exact hr
  have hu := readInverseDerivative K x c p f hc hp hf ht he u
  have hv := readInverseDerivative K x c p f hc hp hf ht he v
  have hspeed : tubeLongitudinalSpeed K (tubeInverse K (c x)).1 =
      tubeLongitudinalSpeed K (p x).1 := congrArg (tubeLongitudinalSpeed K) hθ
  rw [patchedConeInner_near K (ν : ℝ) ht hnear, nativeTubeConeInner,
    tubeProductConeTensor_apply, hu.1, hv.1, hspeed, hu.2, hv.2, hz,
    normalPairing ν (f x) (L u) (L v) hn, add_assoc]

private theorem checkedExpected :
  ∀ (K : Representative) (ν : ℕ) (x : Model 4)
    (c : Model 4 → KnotHolonomy.Family.KnotComplement.Complement K)
    (p : Model 4 → Circle × Completion.PositiveTime) (f : Model 4 → Model 4),
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 3) c x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x →
    DifferentiableAt ℝ f x →
    c x ∈ puncturedTube K →
    ‖normalProjection (f x)‖ ≤ innerRadius K →
    tubeInverse K ∘ c =ᶠ[𝓝 x] (fun y => ((p y).1, normalProjection (f y))) →
    let L := fderiv ℝ f x
    let P := fun u => mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    let Dc := fun u => mfderiv 𝓘(ℝ, Model 4) (𝓡 3) c x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
    ∀ u v, patchedConeInner K (ν : ℝ) (c x) (Dc u) (Dc v) =
      tubeLongitudinalSpeed K (p x).1 ^ 2 *
        tubeLongitudeForm (p x).1 (P u).1 * tubeLongitudeForm (p x).1 (P v).1 +
      radialCoefficient (f x) (L u) * radialCoefficient (f x) (L v) +
      normalRadius (f x) ^ 2 / (ν : ℝ) ^ 2 *
        angularCoefficient (f x) (L u) * angularCoefficient (f x) (L v) := innerPatchedTubeFormula

end KnotHolonomy.ProofExecution20261113.OriginalInnerPatchedTubeUsesTheSamePolarCoefficients
