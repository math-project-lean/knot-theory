import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianHodge

/-!
The actual compatible finite cover has a smooth positive full-source metric.
Its original longitudinal speed is retained and its normal factor is the
literal Euclidean inner product.  Equality with the original patched cone
metric is proved on the actual inner punctured cover; the full-source value
at the axis is an extension established by that equality.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis ReferenceConnection

def nativeTubeFullSourceInner (K : Representative) (x : Source)
    (u v : TangentSpace sourceModel x) : ℝ :=
  tubeLongitudinalSpeed K x.1 ^ 2 * tubeLongitudeForm x.1 u.1 *
    tubeLongitudeForm x.1 v.1 + inner ℝ u.2 v.2

theorem nativeTubeFullSourceInner_eq_productCone (K : Representative)
    (x : Source) (hx : x.2 ≠ 0) (u v : TangentSpace sourceModel x) :
    nativeTubeFullSourceInner K x u v = tubeProductConeTensor K 1 x u v := by
  rw [tubeProductConeTensor_apply, NormalCone.metric_one hx]
  rfl

/-- Equality with the unchanged original metric after the genuine
finite-cover differential, on its actual inner punctured source. -/
theorem nativeTubeFullSourceInner_native_pullback
    (K : Representative) {nu : ℕ} (hnu : nu ≠ 0)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K)
    (u v : TangentSpace sourceModel x) :
    patchedConeInner K (nu : ℝ) (nativeTubeCoveredParam K nu x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K nu) x u)
      (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K nu) x v) =
    nativeTubeFullSourceInner K x.val
      (nativeTubeSourceDerivativeEquiv K x u) (nativeTubeSourceDerivativeEquiv K x v) := by
  rw [patchedConeInner_coveredParam K hnu x hx]
  exact (nativeTubeFullSourceInner_eq_productCone K x.val x.property.2 _ _).symm

theorem nativeTubeFullSourceInner_self_nonneg
    (K : Representative) (x : Source) (u : TangentSpace sourceModel x) :
    0 ≤ nativeTubeFullSourceInner K x u u := by
  rw [nativeTubeFullSourceInner, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1),
    sq_nonneg ‖u.2‖]

/-- Positivity includes the literal normal axis. -/
theorem nativeTubeFullSourceInner_self_pos
    (K : Representative) (x : Source) (u : TangentSpace sourceModel x) (hu : u ≠ 0) :
    0 < nativeTubeFullSourceInner K x u u := by
  have hnonneg := nativeTubeFullSourceInner_self_nonneg K x u
  apply lt_of_le_of_ne hnonneg
  intro he
  have hz : nativeTubeFullSourceInner K x u u = 0 := he.symm
  rw [nativeTubeFullSourceInner, real_inner_self_eq_norm_sq] at hz
  have hn : ‖u.2‖ = 0 := by
    nlinarith [sq_nonneg (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1),
      norm_nonneg u.2]
  have hn0 : u.2 = 0 := norm_eq_zero.mp hn
  have hs : tubeLongitudinalSpeed K x.1 ≠ 0 := (tubeLongitudinalSpeed_pos K x.1).ne'
  have hl : tubeLongitudeForm x.1 u.1 = 0 := by
    have hm : (tubeLongitudinalSpeed K x.1 * tubeLongitudeForm x.1 u.1)^2 = 0 := by
      nlinarith
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hm)).resolve_left hs
  exact hu (Prod.ext ((tubeLongitudeForm_eq_zero_iff x.1 u.1).mp hl) hn0)

/-- Actual tangent-bundle smoothness across the full source, with no
speed-one substitution and no differentiability premise at the axis. -/
theorem nativeTubeFullSourceInner_quadratic_contMDiff (K : Representative) :
    ContMDiff sourceModel.tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle sourceModel Source =>
        nativeTubeFullSourceInner K z.proj z.2 z.2) := by
  have hb : ContMDiff sourceModel.tangent sourceModel ∞
      (fun z : TangentBundle sourceModel Source => z.proj) := contMDiff_proj _
  have hs := (tubeSpeedSquared_contMDiff K).comp (contMDiff_fst.comp hb)
  have hnormal := (contDiff_inner (𝕜 := ℝ) (E := E2)).comp_contMDiff
    (tubeNormalVelocity_contMDiff.prodMk_space tubeNormalVelocity_contMDiff)
  have h := ((hs.mul tubeLongitudeVelocity_contMDiff).mul tubeLongitudeVelocity_contMDiff).add hnormal
  convert h using 1
  funext z
  rfl

end KnotHolonomy.ContractRevision20261020.NativeFredholm
