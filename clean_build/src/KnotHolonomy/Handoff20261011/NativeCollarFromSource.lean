import KnotHolonomy.Handoff20261011.BirthGlobalGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarNativeDomain
import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual

/-!
Transport the literal smaller-collar source formula to the original native
collar normal form through the actual open inclusions and their derivatives.
The full longitudinal covector is retained, with the same circle coordinate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotExterior
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection FlatCorrespondence
open SingularAnalysis.FixedCone hiding H
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

/-- The derivative of the actual collar open inclusion is an equivalence. -/
def collarSourceDerivativeEquiv (R : ℝ) (y : collarSourceOpen R) :
    TangentSpace sourceModel y ≃L[ℝ] TangentSpace sourceModel (y : Source) :=
  (LinearMap.linearEquivOfInjective
    (mfderiv sourceModel sourceModel
      (fun z : collarSourceOpen R => (z : Source)) y).toLinearMap
    ((TauCeti.SmoothEmbedding.ofOpens (I := sourceModel) (n := ∞)
      (collarSourceOpen R)).isImmersion.mfderiv_injective
      (by simp) y) rfl).toContinuousLinearEquiv

@[simp] theorem collarSourceDerivativeEquiv_apply (R : ℝ)
    (y : collarSourceOpen R) (u : TangentSpace sourceModel y) :
    collarSourceDerivativeEquiv R y u =
      mfderiv sourceModel sourceModel
        (fun z : collarSourceOpen R => (z : Source)) y u := rfl

/-- Differentiating the two actual open inclusions gives the same source tangent. -/
theorem collarTubeInclusion_derivativeEquiv (K : Representative)
    (y : collarSourceOpen (innerRadius K)) (u : TangentSpace sourceModel y) :
    nativeTubeSourceDerivativeEquiv K (collarTubeInclusion K y)
      (mfderiv sourceModel sourceModel (collarTubeInclusion K) y u) =
    collarSourceDerivativeEquiv (innerRadius K) y u := by
  have he : (fun z : nativeTubeSourceOpen K => (z : Source)) ∘
      collarTubeInclusion K =
      (fun z : collarSourceOpen (innerRadius K) => (z : Source)) := rfl
  have hsub := (contMDiff_subtype_val :
    ContMDiff sourceModel sourceModel ∞
      (fun z : nativeTubeSourceOpen K => (z : Source))).mdifferentiable (by simp)
  have hinc := (collarTubeInclusion_contMDiff K).mdifferentiable (by simp)
  have hd := mfderiv_comp y (hsub (collarTubeInclusion K y)) (hinc y)
  rw [he] at hd
  exact (congrArg (fun L => L u) hd).symm

/-- The collar clock uses exactly the first component of the source tangent. -/
theorem collarClock_mfderiv (R : ℝ) (y : collarSourceOpen R)
    (u : TangentSpace sourceModel y) :
    mfderiv sourceModel (𝓡 1) (collarClock R) y u =
      (collarSourceDerivativeEquiv R y u).1 := by
  have hsub := (contMDiff_subtype_val :
    ContMDiff sourceModel sourceModel ∞
      (fun z : collarSourceOpen R => (z : Source))).mdifferentiable (by simp)
  have hd := mfderiv_comp y (mdifferentiableAt_fst (x := (y : Source))) (hsub y)
  change mfderiv sourceModel (𝓡 1)
    (Prod.fst ∘ (fun z : collarSourceOpen R => (z : Source))) y u = _
  rw [mfderiv_fst] at hd
  exact congrArg (fun L => L u) hd

/-- The actual collar pullback equals the actual native pullback on lifted tangents. -/
theorem nativeTubeMatrixPullback_collarTubeInclusion (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (y : collarSourceOpen (innerRadius K)) (u : TangentSpace sourceModel y) :
    nativeTubeMatrixPullback K A (collarTubeInclusion K y)
      (mfderiv sourceModel sourceModel (collarTubeInclusion K) y u) =
    manifoldPullback sourceModel (𝓡 3) A (collarTubeMap K) y u := by
  have hp := (nativeTubeParam_contMDiff K).mdifferentiable (by simp)
  have hi := (collarTubeInclusion_contMDiff K).mdifferentiable (by simp)
  have hd := mfderiv_comp y (hp (collarTubeInclusion K y)) (hi y)
  unfold nativeTubeMatrixPullback nativeTubeOneFormPullback
  rw [ContinuousLinearMap.comp_apply, manifoldPullback_apply]
  change A (collarTubeMap K y)
    (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) (collarTubeInclusion K y)
      (mfderiv sourceModel sourceModel (collarTubeInclusion K) y u)) =
    A (collarTubeMap K y)
      (mfderiv sourceModel (𝓡 3) (collarTubeMap K) y u)
  congr 1
  exact (congrArg (fun L => L u) hd).symm

/-- Transport the actual angular-plus-full-longitude collar formula. -/
theorem nativeCollarNormalForm_of_sourceInner (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (R : ℝ) (hRi : R ≤ innerRadius K)
    (hsource : ∀ y : collarSourceOpen (innerRadius K), ‖y.1.2‖ < R →
      ∀ u : TangentSpace sourceModel y,
        manifoldPullback sourceModel (𝓡 3) A (collarTubeMap K) y u =
        (-omega * sourceAngularForm (y : Source)
          (collarSourceDerivativeEquiv (innerRadius K) y u)) • H +
        beta y.1.1 (collarSourceDerivativeEquiv (innerRadius K) y u).1 • H) :
    NativeCollarNormalForm K A omega beta R := by
  intro x hx v
  let y : collarSourceOpen (innerRadius K) :=
    ⟨x.val, ⟨x.property.2, hx.trans_le hRi⟩⟩
  let u : TangentSpace sourceModel y :=
    (collarSourceDerivativeEquiv (innerRadius K) y).symm
      (nativeTubeSourceDerivativeEquiv K x v)
  have hdu : mfderiv sourceModel sourceModel (collarTubeInclusion K) y u = v := by
    apply (nativeTubeSourceDerivativeEquiv K x).injective
    change nativeTubeSourceDerivativeEquiv K (collarTubeInclusion K y)
      (mfderiv sourceModel sourceModel (collarTubeInclusion K) y u) =
      nativeTubeSourceDerivativeEquiv K x v
    rw [collarTubeInclusion_derivativeEquiv]
    exact (collarSourceDerivativeEquiv (innerRadius K) y).apply_symm_apply _
  calc
    nativeTubeMatrixPullback K A x v =
        manifoldPullback sourceModel (𝓡 3) A (collarTubeMap K) y u := by
      rw [← hdu]
      exact nativeTubeMatrixPullback_collarTubeInclusion K A y u
    _ = _ := by
      simpa only [u, ContinuousLinearEquiv.apply_symm_apply] using hsource y hx u

/-- The literal source-reference-plus-longitude formula implies the original native formula.
Only genuine pullback values on the smaller collar are assumed. -/
theorem nativeCollarNormalForm_of_sourcePullback (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (rho R : ℝ) (hRi : R ≤ innerRadius K) (hRrho : R ≤ rho)
    (hsource : ∀ y : collarSourceOpen (innerRadius K), ‖y.1.2‖ < rho →
      ∀ u : TangentSpace sourceModel y,
        manifoldPullback sourceModel (𝓡 3) A (collarTubeMap K) y u =
        manifoldPullback sourceModel sourceModel (sourceReferenceForm K omega)
          (fun z : collarSourceOpen (innerRadius K) => (z : Source)) y u +
        beta (collarClock (innerRadius K) y)
          (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) y u) • H) :
    NativeCollarNormalForm K A omega beta R := by
  apply nativeCollarNormalForm_of_sourceInner K A omega beta R hRi
  intro y hy u
  have hs := hsource y (hy.trans_le hRrho) u
  rw [manifoldPullback_apply, manifoldPullback_apply,
    sourceReferenceForm_near K omega (y : Source) y.property.2.le,
    collarClock_mfderiv] at hs
  simpa only [manifoldPullback_apply, ContinuousLinearMap.smulRight_apply, smul_smul,
    collarSourceDerivativeEquiv_apply, collarClock, mul_neg, neg_mul, mul_comm] using hs

/-- One explicit common radius retains a positive collar inside both actual domains. -/
def nativeCollarCommonRadius (K : Representative) (rho : ℝ) : ℝ :=
  min (innerRadius K) rho

theorem nativeCollarCommonRadius_pos (K : Representative) (rho : ℝ) (hrho : 0 < rho) :
    0 < nativeCollarCommonRadius K rho :=
  lt_min (innerRadius_pos K) hrho

theorem nativeCollarCommonRadius_le_inner (K : Representative) (rho : ℝ) :
    nativeCollarCommonRadius K rho ≤ innerRadius K := min_le_left _ _

theorem nativeCollarCommonRadius_le_source (K : Representative) (rho : ℝ) :
    nativeCollarCommonRadius K rho ≤ rho := min_le_right _ _

/-- A supplied actual smaller-collar identity gives a positive native collar. -/
theorem positive_nativeCollarNormalForm_of_sourcePullback (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (rho : ℝ) (hrho : 0 < rho)
    (hsource : ∀ y : collarSourceOpen (innerRadius K), ‖y.1.2‖ < rho →
      ∀ u : TangentSpace sourceModel y,
        manifoldPullback sourceModel (𝓡 3) A (collarTubeMap K) y u =
        manifoldPullback sourceModel sourceModel (sourceReferenceForm K omega)
          (fun z : collarSourceOpen (innerRadius K) => (z : Source)) y u +
        beta (collarClock (innerRadius K) y)
          (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) y u) • H) :
    0 < nativeCollarCommonRadius K rho ∧
      nativeCollarCommonRadius K rho ≤ innerRadius K ∧
      nativeCollarCommonRadius K rho ≤ rho ∧
      NativeCollarNormalForm K A omega beta (nativeCollarCommonRadius K rho) := by
  exact ⟨nativeCollarCommonRadius_pos K rho hrho,
    nativeCollarCommonRadius_le_inner K rho, nativeCollarCommonRadius_le_source K rho,
    nativeCollarNormalForm_of_sourcePullback K A omega beta rho
      (nativeCollarCommonRadius K rho) (nativeCollarCommonRadius_le_inner K rho)
      (nativeCollarCommonRadius_le_source K rho) hsource⟩




/-- Consume the actual birth family and its constructed global based gauge.
The common positive radius and the native formula are derived from its literal
source pullback identity, with no analytic conclusion supplied as an input. -/
theorem exists_birth_globalBasedNativeCollarGauge (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* KnotHolonomy.Family.CPresentation.Presented m)
    (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) =
      KnotHolonomy.Family.CPresentation.meridian m) :
    ∃ A : birthParameterOpen m hm → TangentMatrixForm (𝓡 3) (M := Complement K),
    ∃ hA : ∀ t x v, A t x v ∈ su2,
    ∃ hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A t z.proj z.2),
    ∃ hflat : ∀ t x, complementCurvature K (A t) x = 0,
      ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) × birthParameterOpen m hm =>
          A z.2 z.1.proj z.1.2) ∧
      (∀ t, complementFlatHolonomy K (A t) (hA t) (hreg t) (hflat t) b =
        birthComplementRepresentation K b m hm e t) ∧
      ∃ S : TopologicalSpace.Opens ℝ, ∃ h0 : (0 : ℝ) ∈ S,
      ∃ f : S → birthParameterOpen m hm,
      ∃ beta : S → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
      ∃ G : Complement K × S → SU2, ∃ R : ℝ,
        0 < R ∧ R ≤ innerRadius K ∧
        (∀ t, (f t).val = t.val) ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
        f ⟨0, h0⟩ = birthParameterZero m hm ∧
        ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle × S => beta z.2 z.1.proj z.1.2) ∧
        ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
          (fun z => (G z : Matrix2)) ∧
        (∀ t, G (b, t) = 1) ∧
        (∀ x, G (x, ⟨0, h0⟩) = 1) ∧
        ∀ t : S,
          NativeCollarNormalForm K
            (manifoldGaugeTransform (𝓡 3) (A (f t)) (fun y => G (y, t)))
            (birthPhaseAngle m t.val / (2 * Real.pi)) (beta t) R := by
  obtain ⟨A, hA, hreg, hflat, hjoint, hhol, S, h0, f, beta, G, rho,
    hrho, hfval, hf, hf0, hbeta, hG, hGb, hG0, hsource⟩ :=
    BirthGlobalGauge.exists_birth_globalBasedCollarGauge K b p m hm e hμ
  refine ⟨A, hA, hreg, hflat, hjoint, hhol, S, h0, f, beta, G,
    nativeCollarCommonRadius K rho, nativeCollarCommonRadius_pos K rho hrho,
    nativeCollarCommonRadius_le_inner K rho, hfval, hf, hf0, hbeta, hG, hGb, hG0, ?_⟩
  intro t
  exact nativeCollarNormalForm_of_sourcePullback K
    (manifoldGaugeTransform (𝓡 3) (A (f t)) (fun y => G (y, t)))
    (birthPhaseAngle m t.val / (2 * Real.pi)) (beta t) rho
    (nativeCollarCommonRadius K rho) (nativeCollarCommonRadius_le_inner K rho)
    (nativeCollarCommonRadius_le_source K rho) (hsource t)

end KnotHolonomy.Handoff20261011

