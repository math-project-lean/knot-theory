import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFundamentalFrame

/-!
# Actual native frames on an open coordinate domain

The base is the native open submanifold S of the original real normed space.
The form is literally the canonical manifold pullback along its actual inclusion.
Local regularity, SU2 membership and the matrix PDE are consumed only on S;
no extension of the frame equation outside S is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace TopologicalSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The existing coordinate form pulled back to the actual open submanifold
by its actual inclusion derivative. The output is the canonical tangent form. -/
def openDomainForm (S : Opens E) (A : E → E →L[ℝ] Matrix2) :
    TangentMatrixForm 𝓘(ℝ, E) (M := S) :=
  manifoldPullback 𝓘(ℝ, E) 𝓘(ℝ, E)
    (fun q => (A q).comp (fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap)
    (Subtype.val : S → E)

@[simp] theorem openDomainForm_apply (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (x : S) (v : TangentSpace 𝓘(ℝ, E) x) :
    openDomainForm S A x v = A x ((fromTangentSpace (𝕜 := ℝ) (x : E))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → E) x v)) := rfl

/-- The pullback has actual su2 range whenever the original form does on
the selected open domain. No range premise outside S is used. -/
theorem openDomainForm_mem_su2 (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (hA : ∀ x ∈ S, ∀ v : E, A x v ∈ su2)
    (x : S) (v : TangentSpace 𝓘(ℝ, E) x) : openDomainForm S A x v ∈ su2 :=
  hA x x.property _

/-- Restriction of the supplied matrix field to the original full SU2 carrier
on precisely the open domain where its membership has been proved. -/
def openDomainSU2Frame (S : Opens E) (U : E → Matrix2)
    (hSU : ∀ x ∈ S, U x ∈ SU2) : S → SU2 := fun x => ⟨U x, hSU x x.property⟩

omit [NormedSpace ℝ E] in
@[simp] theorem openDomainSU2Frame_matrix (S : Opens E) (U : E → Matrix2)
    (hSU : ∀ x ∈ S, U x ∈ SU2) (x : S) :
    (openDomainSU2Frame S U hSU x : Matrix2) = U x := rfl

/-- Genuine local C∞ regularity gives genuine smoothness of the matrix
inclusion on the actual open submanifold. -/
theorem openDomainSU2Frame_contMDiff (S : Opens E) (U : E → Matrix2)
    (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞
      (fun x : S => (openDomainSU2Frame S U hSU x : Matrix2)) := by
  intro x
  apply contMDiffAt_subtype_iff.mpr
  exact ((hU x x.property).contDiffAt (S.isOpen.mem_nhds x.property)).contMDiffAt

/-- The actual ambient matrix PDE becomes the native tangent PDE through
the true chain rule for the open-domain inclusion. -/
theorem openDomainSU2Frame_mvfderiv (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (U : E → Matrix2) (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S)
    (hPDE : ∀ x ∈ S, ∀ v : E, fderiv ℝ U x v = -(A x v * U x))
    (x : S) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y : S => (openDomainSU2Frame S U hSU y : Matrix2)) x v =
      -(openDomainForm S A x v * (openDomainSU2Frame S U hSU x : Matrix2)) := by
  have hUa : DifferentiableAt ℝ U (x : E) :=
    ((hU x x.property).contDiffAt (S.isOpen.mem_nhds x.property)).differentiableAt (by simp)
  have hi : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : S → E) x :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiable (by simp) x
  have hc := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] Matrix2 => L v)
    (mvfderiv_comp x hUa.mdifferentiableAt hi)
  rw [mvfderiv_eq_fderiv] at hc
  exact hc.trans (hPDE x x.property _)

/-- The actual restricted full-SU2 columns are native parallel for the
literal original coefficient pullback. -/
theorem openDomainSU2Frame_nativeParallel (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (U : E → Matrix2) (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S)
    (hPDE : ∀ x ∈ S, ∀ v : E, fderiv ℝ U x v = -(A x v * U x))
    (c : FundamentalFiber) (x : S) (v : TangentSpace 𝓘(ℝ, E) x) :
    nativeFundamentalConnection 𝓘(ℝ, E) (openDomainForm S A)
      (fun y => fundamentalAction (openDomainSU2Frame S U hSU y) c) x v = 0 :=
  nativeFundamentalConnection_su2Frame_parallel 𝓘(ℝ, E) (openDomainForm S A)
    (openDomainSU2Frame S U hSU) ((openDomainSU2Frame_contMDiff S U hSU hU).mdifferentiable (by simp))
    (openDomainSU2Frame_mvfderiv S A U hSU hU hPDE) c x v

/-- These actual faithful defining columns are genuinely smooth native
section values on the open submanifold. -/
theorem openDomainSU2Frame_column_contMDiff (S : Opens E) (U : E → Matrix2)
    (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S) (c : FundamentalFiber) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, FundamentalFiber) ∞
      (fun y : S => fundamentalAction (openDomainSU2Frame S U hSU y) c) :=
  fundamentalMatrixColumn_contMDiff 𝓘(ℝ, E) _ (openDomainSU2Frame_contMDiff S U hSU hU) c

/-- The actual inverse frame gauge sends the original pulled-back form to
zero on the actual open domain, with no assertion outside that domain. -/
theorem openDomainSU2Frame_inverseGauge (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (U : E → Matrix2) (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S)
    (hPDE : ∀ x ∈ S, ∀ v : E, fderiv ℝ U x v = -(A x v * U x)) :
    manifoldGaugeTransform 𝓘(ℝ, E) (openDomainForm S A)
      (fun y => (openDomainSU2Frame S U hSU y)⁻¹) = 0 :=
  manifoldGaugeTransform_inverse_of_parallelFrame 𝓘(ℝ, E) (openDomainForm S A)
    (openDomainSU2Frame S U hSU) ((openDomainSU2Frame_contMDiff S U hSU hU).mdifferentiable (by simp))
    (openDomainSU2Frame_mvfderiv S A U hSU hU hPDE)

/-- The actual original form is precisely the gauge of zero by its supplied
full-SU2 parallel frame, on the chosen open submanifold. -/
theorem openDomainForm_eq_frameGauge (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (U : E → Matrix2) (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S)
    (hPDE : ∀ x ∈ S, ∀ v : E, fderiv ℝ U x v = -(A x v * U x)) :
    openDomainForm S A = manifoldGaugeTransform 𝓘(ℝ, E) 0 (openDomainSU2Frame S U hSU) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  have hinv : (openDomainSU2Frame S U hSU x : Matrix2) *
      (((openDomainSU2Frame S U hSU x)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((openDomainSU2Frame S U hSU x * (openDomainSU2Frame S U hSU x)⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [manifoldGaugeTransform_apply, openDomainSU2Frame_mvfderiv S A U hSU hU hPDE x v]
  change openDomainForm S A x v =
    (openDomainSU2Frame S U hSU x : Matrix2) * 0 * ((openDomainSU2Frame S U hSU x)⁻¹ : SU2) -
      (-(openDomainForm S A x v * (openDomainSU2Frame S U hSU x : Matrix2))) *
        ((openDomainSU2Frame S U hSU x)⁻¹ : SU2)
  simp only [mul_zero, zero_mul, neg_mul, zero_sub, neg_neg, mul_assoc, hinv, mul_one]

/-- The genuine smooth frame PDE itself derives actual tangent-evaluation
smoothness of the original pullback, by its proved equality to a gauge of zero. -/
theorem openDomainForm_contMDiff_of_parallelFrame (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (U : E → Matrix2) (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S)
    (hPDE : ∀ x ∈ S, ∀ v : E, fderiv ℝ U x v = -(A x v * U x)) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle 𝓘(ℝ, E) S => openDomainForm S A z.proj z.2) := by
  rw [openDomainForm_eq_frameGauge S A U hSU hU hPDE]
  exact manifoldGaugeTransform_contMDiff 𝓘(ℝ, E) 0 (openDomainSU2Frame S U hSU)
    contMDiff_const (openDomainSU2Frame_contMDiff S U hSU hU)

/-- The existing faithful connection on this actual open base has the native
C∞ connection predicate derived from the actual frame construction. -/
theorem nativeFundamentalConnection_openDomain_contMDiff_of_parallelFrame
    [FiniteDimensional ℝ E] (S : Opens E) (A : E → E →L[ℝ] Matrix2)
    (U : E → Matrix2) (hSU : ∀ x ∈ S, U x ∈ SU2) (hU : ContDiffOn ℝ ∞ U S)
    (hPDE : ∀ x ∈ S, ∀ v : E, fderiv ℝ U x v = -(A x v * U x)) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (nativeFundamentalConnection 𝓘(ℝ, E) (openDomainForm S A)) ∞ :=
  nativeFundamentalConnection_contMDiff 𝓘(ℝ, E) (openDomainForm S A)
    (openDomainForm_contMDiff_of_parallelFrame S A U hSU hU hPDE)

end KnotHolonomy.Dots.Development.GaugeGeometry
