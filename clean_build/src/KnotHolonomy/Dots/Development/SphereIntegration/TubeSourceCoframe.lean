import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceCover
import KnotHolonomy.Dots.Development.SphereIntegration.NormalCoverCoframe

/-! Actual true-speed coframe and its genuine pullback through the punctured source cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The literal coframe (speed ds, dr, (r/nu)dtheta) on the original source tangent. -/
def tubeConeSourceCoframe (K : Representative) (nu : ℝ) (x : Source) :
    Fin 3 → TangentSpace sourceModel x →L[ℝ] ℝ :=
  ![tubeLongitudinalSpeed K x.1 • tubeSourceLongitudeForm x,
    (NormalCone.radialForm x.2).comp (tubeSourceNormalVelocity x),
    (NormalCone.coneAngularForm nu x.2).comp (tubeSourceNormalVelocity x)]

/-- Pointwise formula keeps all actual tangent projections explicit. -/
theorem tubeConeSourceCoframe_apply (K : Representative) (nu : ℝ) (x : Source)
    (i : Fin 3) (u : TangentSpace sourceModel x) :
    tubeConeSourceCoframe K nu x i u =
      ![tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1,
        NormalCone.radialForm x.2 u.2, NormalCone.coneAngularForm nu x.2 u.2] i := by
  fin_cases i <;> rfl

/-- Duality is in the actual point-dependent tangent space and uses the actual knot speed. -/
theorem tubeConeSourceCoframe_frame (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) (i j : Fin 3) :
    tubeConeSourceCoframe K nu x i (tubeConeSourceFrame K nu x j) = if i = j then 1 else 0 := by
  have hs := (tubeLongitudinalSpeed_pos K x.1).ne'
  fin_cases i <;> fin_cases j <;>
    simp [tubeConeSourceCoframe_apply, tubeConeSourceFrame, tubeLongitudeForm_angularDirection, NormalCone.coneAngularForm,
      NormalCone.coneAngularUnit, hx, hnu, hs]

/-- Genuine spanning identity of the declared source frame and coframe. -/
theorem tubeConeSourceCoframe_expansion (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) (u : TangentSpace sourceModel x) :
    (∑ j : Fin 3, tubeConeSourceCoframe K nu x j u • tubeConeSourceFrame K nu x j) = u := by
  simp only [Fin.sum_univ_three]
  apply Prod.ext
  · change (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1) •
      ((tubeLongitudinalSpeed K x.1)⁻¹ • DiagramReparametrization.angularDirection x.1) +
      NormalCone.radialForm x.2 u.2 • (0 : TangentSpace (𝓡 1) x.1) +
      NormalCone.coneAngularForm nu x.2 u.2 • (0 : TangentSpace (𝓡 1) x.1) = u.1
    rw [smul_zero, smul_zero, add_zero, add_zero, smul_smul]
    have hc : tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1 *
        (tubeLongitudinalSpeed K x.1)⁻¹ = tubeLongitudeForm x.1 u.1 := by
      field_simp [(tubeLongitudinalSpeed_pos K x.1).ne']
    rw [hc, tubeLongitudeForm_expansion]
  · change (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1) • (0 : E2) +
      NormalCone.radialForm x.2 u.2 • NormalCone.radialUnit x.2 +
      NormalCone.coneAngularForm nu x.2 u.2 • NormalCone.coneAngularUnit nu x.2 = u.2
    rw [smul_zero, zero_add]
    exact NormalCone.cone_frame_expansion hnu hx u.2

/-- Exact pullback of all three genuine coframe members, retaining the longitude speed. -/
theorem tubeConeSourceCoframe_cover (K : Representative) {n : ℕ} (hn : n ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) (i : Fin 3) :
    (tubeConeSourceCoframe K (n : ℝ) (tubeSourceCover n x) i).comp
      (mfderiv sourceModel sourceModel (tubeSourceCover n) x) = tubeConeSourceCoframe K 1 x i := by
  ext u
  rw [ContinuousLinearMap.comp_apply, tubeSourceCover_mfderiv n hx]
  fin_cases i
  · rfl
  · exact normalCover_radialForm n hx u.2
  · change NormalCone.coneAngularForm (n : ℝ) (NormalCone.coverMap n x.2)
      (fderiv ℝ (NormalCone.coverMap n) x.2 u.2) = NormalCone.coneAngularForm 1 x.2 u.2
    rw [normalCover_coneAngularForm hn hx]
    simp [NormalCone.coneAngularForm]

/-- The actual open-subtype coframe uses its proved inclusion derivative. -/
def nativeTubeSourceCoframe (K : Representative) (nu : ℝ) (x : nativeTubeSourceOpen K)
    (i : Fin 3) : TangentSpace sourceModel x →L[ℝ] ℝ :=
  (tubeConeSourceCoframe K nu (x : Source) i).comp
    (nativeTubeSourceDerivativeEquiv K x).toContinuousLinearMap

/-- Exact coframe pullback on the actual punctured open manifold. -/
theorem nativeTubeSourceCoframe_cover (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    (nativeTubeSourceCoframe K (n : ℝ) (nativeTubeSourceCover K n x) i).comp
      (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x) =
      nativeTubeSourceCoframe K 1 x i := by
  ext u
  change tubeConeSourceCoframe K (n : ℝ) (tubeSourceCover n (x : Source)) i
    (nativeTubeSourceDerivativeEquiv K (nativeTubeSourceCover K n x)
      (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x u)) = _
  rw [nativeTubeSourceCover_mfderiv]
  exact congrArg (fun L => L (nativeTubeSourceDerivativeEquiv K x u))
    (tubeConeSourceCoframe_cover K hn x.property.2 i)

end KnotHolonomy.Dots.Development.SphereIntegration
