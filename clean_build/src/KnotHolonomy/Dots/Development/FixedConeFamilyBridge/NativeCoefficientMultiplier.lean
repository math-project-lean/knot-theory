import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSpatialMultiplier

/-!
# Norm control and linearity of the actual native coefficient multiplier

Every multiplier below is the existing L2 multiplier of the physical spatial
commutator block.  The hypotheses bound the displayed coefficient on the
patched native cone; no operator continuity or bounded-operator certificate
is assumed.  The new estimates retain the exact CP021 constant `4`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open FixedConeBridge

variable (K : Representative) (nu : ℝ)
  (b b' : Complement K → RealForm)
  (hm : AEStronglyMeasurable b (patchedConeMeasure K nu))
  (hm' : AEStronglyMeasurable b' (patchedConeMeasure K nu))
  (C C' : ℝ)
  (hb : ∀ᵐ p ∂patchedConeMeasure K nu, ‖b p‖ ≤ C)
  (hb' : ∀ᵐ p ∂patchedConeMeasure K nu, ‖b' p‖ ≤ C')

/-- Changing only the chosen coefficient bound does not change the native L2 map. -/
theorem nativeSpatialMultiplier_congr
    (heq : b =ᵐ[patchedConeMeasure K nu] b') :
    nativeSpatialMultiplier K nu b hm C hb =
      nativeSpatialMultiplier K nu b' hm' C' hb' := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [nativeSpatialMultiplier_ae_apply K nu b hm C hb u,
    nativeSpatialMultiplier_ae_apply K nu b' hm' C' hb' u, heq] with p hp hp' he
  rw [hp, hp', he]

/-- Subtraction of actual coefficient fields gives subtraction of actual L2 maps. -/
theorem nativeSpatialMultiplier_sub
    (D : ℝ)
    (hd : ∀ᵐ p ∂patchedConeMeasure K nu, ‖b' p - b p‖ ≤ D) :
    nativeSpatialMultiplier K nu b' hm' C' hb' -
      nativeSpatialMultiplier K nu b hm C hb =
    nativeSpatialMultiplier K nu (fun p => b' p - b p) (hm'.sub hm) D hd := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [nativeSpatialMultiplier_ae_apply K nu b' hm' C' hb' u,
    nativeSpatialMultiplier_ae_apply K nu b hm C hb u,
    nativeSpatialMultiplier_ae_apply K nu (fun p => b' p - b p) (hm'.sub hm) D hd u,
    Lp.coeFn_sub (nativeSpatialMultiplier K nu b' hm' C' hb' u)
      (nativeSpatialMultiplier K nu b hm C hb u)] with p hp' hp hd' hs
  change (nativeSpatialMultiplier K nu b' hm' C' hb' u -
    nativeSpatialMultiplier K nu b hm C hb u) p = _
  rw [hs]
  change (nativeSpatialMultiplier K nu b' hm' C' hb' u) p -
    (nativeSpatialMultiplier K nu b hm C hb u) p = _
  rw [hp', hp, hd']
  simp only [← spatialConnectionBlockBilinear_apply, map_sub,
    ContinuousLinearMap.sub_apply]

/-- The actual multiplier is `4`-Lipschitz for the displayed essential spatial
coefficient norm.  The input is a physical coefficient estimate, not an
operator estimate. -/
theorem nativeSpatialMultiplier_norm_sub_le
    (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ᵐ p ∂patchedConeMeasure K nu, ‖b' p - b p‖ ≤ D) :
    ‖nativeSpatialMultiplier K nu b' hm' C' hb' -
      nativeSpatialMultiplier K nu b hm C hb‖ ≤ 4 * D := by
  rw [nativeSpatialMultiplier_sub K nu b b' hm hm' C C' hb hb' D hd]
  exact nativeSpatialMultiplier_norm_le K nu _ (hm'.sub hm) D hD hd

/-- A scalar identity of the actual coefficients gives the same scalar
identity of the actual native multiplier, regardless of bounding witnesses. -/
theorem nativeSpatialMultiplier_eq_smul
    (c : ℝ) (hcoeff : ∀ᵐ p ∂patchedConeMeasure K nu, b' p = c • b p) :
    nativeSpatialMultiplier K nu b' hm' C' hb' =
      c • nativeSpatialMultiplier K nu b hm C hb := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [nativeSpatialMultiplier_ae_apply K nu b' hm' C' hb' u,
    nativeSpatialMultiplier_ae_apply K nu b hm C hb u,
    Lp.coeFn_smul c (nativeSpatialMultiplier K nu b hm C hb u), hcoeff]
    with p hp' hp hs hc
  change (nativeSpatialMultiplier K nu b' hm' C' hb' u) p =
    (c • nativeSpatialMultiplier K nu b hm C hb u) p
  rw [hp', hs]
  change spatialConnectionBlock (b' p) (u p) =
    c • ((nativeSpatialMultiplier K nu b hm C hb u) p)
  rw [hp, hc]
  simp only [← spatialConnectionBlockBilinear_apply, map_smul,
    ContinuousLinearMap.smul_apply]

/-- The zero physical coefficient gives the zero native multiplier. -/
theorem nativeSpatialMultiplier_eq_zero
    (hzero : ∀ᵐ p ∂patchedConeMeasure K nu, b p = 0) :
    nativeSpatialMultiplier K nu b hm C hb = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [nativeSpatialMultiplier_ae_apply K nu b hm C hb u, hzero,
    (Lp.coeFn_zero (E := RealForm) (p := 2) (μ := patchedConeMeasure K nu))]
    with p hp hz h0
  change (nativeSpatialMultiplier K nu b hm C hb u) p = (0 : H K nu) p
  rw [hp, hz, h0]
  simp only [← spatialConnectionBlockBilinear_apply, map_zero,
    zero_apply, Pi.zero_apply]

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
