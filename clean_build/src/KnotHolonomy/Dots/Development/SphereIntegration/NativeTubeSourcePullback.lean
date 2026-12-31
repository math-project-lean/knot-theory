import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeSectionDifferential

/-! Genuine tangent and covector transport on the actual punctured open tube source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- The actual open-source tangent lift of the ordered true-speed cone frame. -/
def nativeTubeSourceConeFrame (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) : TangentSpace sourceModel x :=
  (nativeTubeSourceDerivativeEquiv K x).symm (tubeConeSourceFrame K nu (x : Source) i)

/-- Its image under the literal tube differential is exactly the positive native frame. -/
theorem nativeTubeSourceConeFrame_pushforward (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x (nativeTubeSourceConeFrame K nu x i) =
      nativeTubeConeFrame K nu x i := by
  unfold nativeTubeSourceConeFrame
  rw [← tubeConeSourceFrame_eq_combination]
  simp only [map_sum, map_smul, nativeTubeConeFrame, nativeFrameCombination, nativeTubeTangent]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal native cotangent pullback by the genuine tube parameter. -/
def nativeTubeOneFormPullback (K : Representative)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V)
    (x : nativeTubeSourceOpen K) : TangentSpace sourceModel x →L[ℝ] V :=
  (α (nativeTubeParam K x)).comp (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x)

theorem nativeTubeOneFormPullback_frame (K : Representative) (nu : ℝ)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeOneFormPullback K α x (nativeTubeSourceConeFrame K nu x i) =
      α (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) := by
  simp only [nativeTubeOneFormPullback, ContinuousLinearMap.comp_apply,
    nativeTubeSourceConeFrame_pushforward]

/-- Chain rule on the actual open subtype, for an arbitrary native coefficient. -/
theorem nativeTubeParam_mvfderiv (K : Representative) (f : Complement K → V)
    (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (nativeTubeParam K x))
    (u : TangentSpace sourceModel x) :
    mvfderiv sourceModel (f ∘ nativeTubeParam K) x u =
      mvfderiv (𝓡 3) f (nativeTubeParam K x)
        (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x u) := by
  rw [mvfderiv_comp x hf ((nativeTubeParam_contMDiff K).mdifferentiable (by simp) x)]
  rfl

/-- Exact coefficient derivative in the positive normalized source frame. -/
theorem nativeTubeParam_mvfderiv_frame (K : Representative) (nu : ℝ)
    (f : Complement K → V) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (nativeTubeParam K x)) (i : Fin 3) :
    mvfderiv sourceModel (f ∘ nativeTubeParam K) x (nativeTubeSourceConeFrame K nu x i) =
      mvfderiv (𝓡 3) f (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) := by
  rw [nativeTubeParam_mvfderiv K f x hf, nativeTubeSourceConeFrame_pushforward]

/-- The original matrix one-form pulled back through the actual manifold differential. -/
def nativeTubeMatrixPullback (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) :
    TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K) :=
  nativeTubeOneFormPullback K A

theorem nativeTubeMatrixPullback_su2 (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (x : nativeTubeSourceOpen K) (u : TangentSpace sourceModel x) :
    nativeTubeMatrixPullback K A x u ∈ su2 :=
  hA (nativeTubeParam K x) (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x u)

/-- The actual native connection of the pulled original A intertwines on every differentiable coefficient. -/
theorem nativeTubeHilbertConnection_pullback (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : Complement K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) f (nativeTubeParam K x))
    (u : TangentSpace sourceModel x) :
    hilbertNativeAdjointConnection sourceModel (nativeTubeMatrixPullback K A)
      (nativeTubeMatrixPullback_su2 K A hA) (f ∘ nativeTubeParam K) x u =
      hilbertNativeAdjointConnection (𝓡 3) A hA f (nativeTubeParam K x)
        (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x u) := by
  rw [hilbertNativeAdjointConnection_apply, hilbertNativeAdjointConnection_apply,
    nativeTubeParam_mvfderiv K f x hf]
  rfl

theorem nativeTubeHilbertConnection_pullback_frame (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (f : Complement K → HilbertSU2) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, HilbertSU2) f (nativeTubeParam K x)) (i : Fin 3) :
    hilbertNativeAdjointConnection sourceModel (nativeTubeMatrixPullback K A)
      (nativeTubeMatrixPullback_su2 K A hA) (f ∘ nativeTubeParam K) x
        (nativeTubeSourceConeFrame K nu x i) =
      hilbertNativeAdjointConnection (𝓡 3) A hA f (nativeTubeParam K x)
        (nativeTubeConeFrame K nu x i) := by
  rw [nativeTubeHilbertConnection_pullback K A hA f x hf,
    nativeTubeSourceConeFrame_pushforward]

/-- The original pulled connection has a genuine smooth tangent evaluation. -/
theorem nativeTubeMatrixPullback_contMDiff (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    ContMDiff sourceModel.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle sourceModel (nativeTubeSourceOpen K) =>
        nativeTubeMatrixPullback K A z.proj z.2) := by
  exact hreg.comp ((nativeTubeParam_contMDiff K).contMDiff_tangentMap (m := ∞) (by simp))

/-- The existing native smooth-connection predicate holds for the genuine pulled A. -/
theorem nativeTubeHilbertConnection_pullback_contMDiff (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (hilbertNativeAdjointConnection sourceModel (nativeTubeMatrixPullback K A)
        (nativeTubeMatrixPullback_su2 K A hA)) ∞ :=
  hilbertNativeAdjointConnection_contMDiff sourceModel _ _
    (nativeTubeMatrixPullback_contMDiff K A hreg)

/-- True knot speed is retained by the actual open-source tangent conversion. -/
theorem nativeTubeSourceConeFrame_longitude (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) :
    nativeTubeSourceConeFrame K nu x 0 = (tubeLongitudinalSpeed K x.1.1)⁻¹ •
      (nativeTubeSourceDerivativeEquiv K x).symm
        (KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization.angularDirection x.1.1, 0) := by
  unfold nativeTubeSourceConeFrame
  rw [← map_smul]
  congr 1
  apply Prod.ext
  · rfl
  · change (0 : E2) = _ • (0 : E2)
    rw [smul_zero]

end KnotHolonomy.Dots.Development.SphereIntegration
