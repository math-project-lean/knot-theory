import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCoverGauge
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverFiniteDeck

/-! Actual full-source deck rotations and their genuine native differential.
The rotations extend to the axis; the singular angle cover itself does not. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection CompatibleCover

/-- The actual normal rotation fixes the original longitudinal Circle. -/
def sourceDeckRotation (c : Circle) (x : Source) : Source := (x.1, normalRotation c x.2)

theorem sourceDeckRotation_contMDiff (c : Circle) :
    ContMDiff sourceModel sourceModel ∞ (sourceDeckRotation c) :=
  contMDiff_fst.prodMk ((normalRotation c).toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_snd)

theorem sourceDeckRotation_mfderiv (c : Circle) (x : Source) (v : TangentSpace sourceModel x) :
    mfderiv sourceModel sourceModel (sourceDeckRotation c) x v = (v.1,normalRotation c v.2) := by
  change mfderiv sourceModel sourceModel (Prod.map (id : Circle → Circle) (normalRotation c)) x v = _
  rw [mfderiv_prodMap mdifferentiableAt_id
    (normalRotation_hasFDerivAt c x.2).differentiableAt.mdifferentiableAt,
    mfderiv_id, mfderiv_eq_fderiv, (normalRotation_hasFDerivAt c x.2).fderiv]
  rfl

/-- Restriction is a genuine map of the existing punctured open source. -/
def nativeDeckRotation (K : Representative) (c : Circle)
    (x : nativeTubeSourceOpen K) : nativeTubeSourceOpen K :=
  ⟨sourceDeckRotation c (x : Source), by
    constructor
    · change ‖normalRotation c x.1.2‖ < _
      rw [normalRotation_norm]
      exact x.property.1
    · exact normalRotation_ne_zero c x.property.2⟩

theorem nativeDeckRotation_contMDiff (K : Representative) (c : Circle) :
    ContMDiff sourceModel sourceModel ∞ (nativeDeckRotation K c) := by
  apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen K) _).mp
  exact (sourceDeckRotation_contMDiff c).comp contMDiff_subtype_val

/-- The genuine source cover lies over the same actual base point for every deck root. -/
theorem nativeTubeSourceCover_deck (K : Representative) (n : ℕ) (c : Circle) (hc : c^n=1)
    (x : nativeTubeSourceOpen K) :
    nativeTubeSourceCover K n (nativeDeckRotation K c x) = nativeTubeSourceCover K n x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact coverMap_deck n c hc x.1.2

/-- Literal native parameter invariance, with the actual full knot complement as target. -/
theorem nativeTubeCoveredParam_deck (K : Representative) (n : ℕ) (c : Circle) (hc : c^n=1)
    (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredParam K n (nativeDeckRotation K c x) = nativeTubeCoveredParam K n x := by
  change nativeTubeParam K (nativeTubeSourceCover K n (nativeDeckRotation K c x)) = _
  rw [nativeTubeSourceCover_deck K n c hc x]
  rfl

/-- The actual native rotation differential commutes with the open-inclusion derivative. -/
theorem nativeDeckRotation_mfderiv (K : Representative) (c : Circle)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    nativeTubeSourceDerivativeEquiv K (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v) =
      ((nativeTubeSourceDerivativeEquiv K x v).1,
        normalRotation c (nativeTubeSourceDerivativeEquiv K x v).2) := by
  let inc : nativeTubeSourceOpen K → Source := fun y => (y : Source)
  have hi : MDifferentiable sourceModel sourceModel inc :=
    (show ContMDiff sourceModel sourceModel ∞ inc from contMDiff_subtype_val).mdifferentiable (by simp)
  have hf := (nativeDeckRotation_contMDiff K c).mdifferentiable (by simp)
  have hg := (sourceDeckRotation_contMDiff c).mdifferentiable (by simp)
  have he : inc ∘ nativeDeckRotation K c = sourceDeckRotation c ∘ inc := rfl
  have h := congrArg (fun f : nativeTubeSourceOpen K → Source => mfderiv sourceModel sourceModel f x v) he
  rw [mfderiv_comp x (hi _) (hf x), mfderiv_comp x (hg _) (hi x)] at h
  exact h.trans (sourceDeckRotation_mfderiv c (x : Source) (nativeTubeSourceDerivativeEquiv K x v))

/-- Actual native derivative consequence of a genuine map invariance identity.
Keeping the maps explicit also avoids expanding the entire tube construction in the proof. -/
theorem nativeDerivative_of_map_invariance (K : Representative)
    (f : nativeTubeSourceOpen K → Complement K) (g : nativeTubeSourceOpen K → nativeTubeSourceOpen K)
    (hf : MDifferentiable sourceModel (𝓡 3) f) (hg : MDifferentiable sourceModel sourceModel g)
    (he : f ∘ g = f) (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    mfderiv sourceModel (𝓡 3) f (g x) (mfderiv sourceModel sourceModel g x v) =
      mfderiv sourceModel (𝓡 3) f x v := by
  have hd := mfderiv_comp x (hf (g x)) (hg x)
  rw [he] at hd
  exact (DFunLike.congr_fun hd v).symm

/-- Actual derivative deck law for the full map into the original complement. -/
theorem nativeTubeCoveredParam_mfderiv_deck (K : Representative) (n : ℕ)
    (c : Circle) (hc : c^n=1) (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v) =
      mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x v := by
  exact nativeDerivative_of_map_invariance K (nativeTubeCoveredParam K n) (nativeDeckRotation K c)
    ((nativeTubeCoveredParam_contMDiff K n).mdifferentiable (by simp))
    ((nativeDeckRotation_contMDiff K c).mdifferentiable (by simp))
    (funext (nativeTubeCoveredParam_deck K n c hc)) x v

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
