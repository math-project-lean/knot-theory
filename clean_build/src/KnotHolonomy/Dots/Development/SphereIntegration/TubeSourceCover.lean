import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSourcePullback

/-! The actual radius-preserving normal cover on the genuine punctured tube source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

/-- The actual normal angle map fixes the original longitudinal circle and radius. -/
def tubeSourceCover (n : ℕ) (x : Source) : Source := (x.1, NormalCone.coverMap n x.2)

theorem tubeSourceCover_contMDiffAt (n : ℕ) {x : Source} (hx : x.2 ≠ 0) :
    ContMDiffAt sourceModel sourceModel ∞ (tubeSourceCover n) x :=
  contMDiffAt_fst.prodMk ((NormalCone.coverMap_contDiffAt n hx).contMDiffAt.comp x contMDiffAt_snd)

/-- The literal product-map manifold differential, with the original circle tangent retained. -/
theorem tubeSourceCover_mfderiv (n : ℕ) {x : Source} (hx : x.2 ≠ 0)
    (u : TangentSpace sourceModel x) :
    mfderiv sourceModel sourceModel (tubeSourceCover n) x u =
      (u.1, fderiv ℝ (NormalCone.coverMap n) x.2 u.2) := by
  change mfderiv sourceModel sourceModel (Prod.map (id : Circle → Circle) (NormalCone.coverMap n)) x u = _
  rw [mfderiv_prodMap mdifferentiableAt_id
    ((NormalCone.coverMap_contDiffAt n hx).differentiableAt (by simp)).mdifferentiableAt,
    mfderiv_id, mfderiv_eq_fderiv]
  rfl

/-- The same map genuinely maps the actual punctured open tube to itself. -/
def nativeTubeSourceCover (K : Representative) (n : ℕ)
    (x : nativeTubeSourceOpen K) : nativeTubeSourceOpen K :=
  ⟨tubeSourceCover n (x : Source), by
    constructor
    · change ‖NormalCone.coverMap n x.1.2‖ < _
      rw [NormalCone.coverMap_norm]
      exact x.property.1
    · exact NormalCone.coverMap_ne_zero n x.property.2⟩

@[simp] theorem nativeTubeSourceCover_coe (K : Representative) (n : ℕ)
    (x : nativeTubeSourceOpen K) :
    (nativeTubeSourceCover K n x : Source) = tubeSourceCover n (x : Source) := rfl

/-- Genuine source-subtype smoothness holds off the removed normal axis. -/
theorem nativeTubeSourceCover_contMDiff (K : Representative) (n : ℕ) :
    ContMDiff sourceModel sourceModel ∞ (nativeTubeSourceCover K n) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) _).mp
  intro x
  exact (tubeSourceCover_contMDiffAt n x.property.2).comp x contMDiff_subtype_val.contMDiffAt

/-- The actual open-subtype differential commutes with the proved inclusion derivative equivalences. -/
theorem nativeTubeSourceCover_mfderiv (K : Representative) (n : ℕ)
    (x : nativeTubeSourceOpen K) (u : TangentSpace sourceModel x) :
    nativeTubeSourceDerivativeEquiv K (nativeTubeSourceCover K n x)
      (mfderiv sourceModel sourceModel (nativeTubeSourceCover K n) x u) =
      mfderiv sourceModel sourceModel (tubeSourceCover n) (x : Source)
        (nativeTubeSourceDerivativeEquiv K x u) := by
  let inc : nativeTubeSourceOpen K → Source := fun y => (y : Source)
  have hi : MDifferentiable sourceModel sourceModel inc :=
    (show ContMDiff sourceModel sourceModel ∞ inc from contMDiff_subtype_val).mdifferentiable (by simp)
  have hf := (nativeTubeSourceCover_contMDiff K n).mdifferentiable (by simp)
  have hg := (tubeSourceCover_contMDiffAt n x.property.2).mdifferentiableAt (by simp)
  have he : inc ∘ nativeTubeSourceCover K n = tubeSourceCover n ∘ inc := rfl
  have h := congrArg (fun f : nativeTubeSourceOpen K → Source => mfderiv sourceModel sourceModel f x u) he
  rw [mfderiv_comp x (hi _) (hf x), mfderiv_comp x hg (hi x)] at h
  exact h

/-- The actual source product metric pulls back to the true-speed Euclidean product metric. -/
theorem tubeProductConeTensor_sourceCover (K : Representative) {n : ℕ} (hn : n ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) (u v : TangentSpace sourceModel x) :
    tubeProductConeTensor K (n : ℝ) (tubeSourceCover n x)
      (mfderiv sourceModel sourceModel (tubeSourceCover n) x u)
      (mfderiv sourceModel sourceModel (tubeSourceCover n) x v) =
      tubeProductConeTensor K 1 x u v := by
  rw [tubeSourceCover_mfderiv n hx, tubeSourceCover_mfderiv n hx,
    tubeProductConeTensor_apply, tubeProductConeTensor_apply]
  change _ + NormalCone.metric (n : ℝ) (NormalCone.coverMap n x.2)
    (fderiv ℝ (NormalCone.coverMap n) x.2 u.2) (fderiv ℝ (NormalCone.coverMap n) x.2 v.2) = _
  rw [NormalCone.coverMap_metric_pullback hn hx, NormalCone.metric_one hx]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
