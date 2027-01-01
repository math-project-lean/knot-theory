import KnotHolonomy.ContractRevision20261024.NativeComplexGlobalFrame
import KnotHolonomy.ContractRevision20261024.NativeComplexConnectionLocality
import KnotHolonomy.ContractRevision20261024.NativeComplexHomEvaluation

/-!
Construct a genuine native real-base covariant derivative on the SAME
complex dual bundle. Its coefficient is the actual derivative of
evaluation minus the given connection's action, using the genuine
pointwise global smooth-frame germs. Additivity and the native real
Leibniz law are proved here. Smoothness and frame-independent duality are
separate subsequent obligations requiring the original complex clause.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexDualConnection
open NativeComplexGlobalFrame NativeComplexHomEvaluation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {V : M → Type*} [∀ p, NormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] [∀ p, NormedSpace ℝ (V p)]
  [∀ p, IsScalarTower ℝ ℂ (V p)]
  [TopologicalSpace (TotalSpace ℂ V)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V I]

def dualDerivative (b : CovariantDerivative I ℂ V)
    (f : ∀ p, V p →L[ℂ] ℂ) (p : M) :
    TangentSpace I p →L[ℝ] (V p →L[ℂ] ℂ) :=
  (mvfderiv I (fun q => f q (smoothFrame I (V := V) p q)) p -
    ((f p).restrictScalars ℝ).comp (b (smoothFrame I (V := V) p) p)).smulRight
      (lineCoordinates (V := V) p).toContinuousLinearMap

theorem dualDerivative_apply (b : CovariantDerivative I ℂ V)
    (f : ∀ p, V p →L[ℂ] ℂ) (p : M) (v : TangentSpace I p) (w : V p) :
    dualDerivative I b f p v w =
      (mvfderiv I (fun q => f q (smoothFrame I (V := V) p q)) p v -
        f p (b (smoothFrame I (V := V) p) p v)) * lineCoordinates (V := V) p w := rfl

omit [∀ p, IsScalarTower ℝ ℂ (V p)] in
theorem complexDual_apply_frame (f : ∀ p, V p →L[ℂ] ℂ) (p : M) (w : V p) :
    f p w = lineCoordinates (V := V) p w * f p (smoothFrame I (V := V) p p) := by
  rw [smoothFrame_value]
  calc
    f p w = f p (lineCoordinates (V := V) p w • lineUnit (V := V) p) :=
      congrArg (f p) (lineUnit_generates (V := V) p w).symm
    _ = lineCoordinates (V := V) p w * f p (lineUnit (V := V) p) := (f p).map_smul _ _

theorem dualDerivative_add (b : CovariantDerivative I ℂ V)
    {f g : ∀ p, V p →L[ℂ] ℂ} {p : M}
    (hf : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun r => V r →L[ℂ] ℂ))) p)
    (hg : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) (fun q => (⟨q, g q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun r => V r →L[ℂ] ℂ))) p) :
    dualDerivative I b (f + g) p = dualDerivative I b f p + dualDerivative I b g p := by
  have he := (smoothFrame_contMDiff I (V := V) p p).mdifferentiableAt (by simp)
  have hfe := mdifferentiableAt_eval I hf he
  have hge := mdifferentiableAt_eval I hg he
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [add_apply, dualDerivative_apply, Pi.add_apply]
  have hadd : mvfderiv I (fun q =>
      f q (smoothFrame I (V := V) p q) + g q (smoothFrame I (V := V) p q)) p =
      mvfderiv I (fun q => f q (smoothFrame I (V := V) p q)) p +
      mvfderiv I (fun q => g q (smoothFrame I (V := V) p q)) p :=
    mvfderiv_add hfe hge
  rw [hadd]
  simp only [add_apply]
  ring

theorem dualDerivative_leibniz (b : CovariantDerivative I ℂ V)
    {f : ∀ p, V p →L[ℂ] ℂ} {a : M → ℝ} {p : M}
    (hf : MDifferentiableAt I (I.prod 𝓘(ℝ, ℂ →L[ℂ] ℂ)) (fun q => (⟨q, f q⟩ : TotalSpace (ℂ →L[ℂ] ℂ) (fun r => V r →L[ℂ] ℂ))) p)
    (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a p) :
    dualDerivative I b (a • f) p = a p • dualDerivative I b f p +
      (mvfderiv I a p).smulRight (f p) := by
  have he := (smoothFrame_contMDiff I (V := V) p p).mdifferentiableAt (by simp)
  have hfe := mdifferentiableAt_eval I hf he
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change (mvfderiv I (a • (fun q => f q (smoothFrame I (V := V) p q))) p v -
      a p • f p (b (smoothFrame I (V := V) p) p v)) * lineCoordinates (V := V) p w =
    a p • ((mvfderiv I (fun q => f q (smoothFrame I (V := V) p q)) p v -
      f p (b (smoothFrame I (V := V) p) p v)) * lineCoordinates (V := V) p w) +
      (mvfderiv I a p v) • f p w
  rw [mvfderiv_smul ha hfe]
  change (a p • mvfderiv I (fun q => f q (smoothFrame I (V := V) p q)) p v +
      (mvfderiv I a p v) • f p (smoothFrame I (V := V) p p) -
      a p • f p (b (smoothFrame I (V := V) p) p v)) * lineCoordinates (V := V) p w = _
  rw [complexDual_apply_frame I f p w]
  simp only [Complex.real_smul]
  ring

/-- The actual native connection, with its real-base connection laws proved. -/
def dualConnection (b : CovariantDerivative I ℂ V) :
    CovariantDerivative I (ℂ →L[ℂ] ℂ) (fun p => V p →L[ℂ] ℂ) where
  toFun := dualDerivative I b
  isCovariantDerivativeOnUniv := {
    add := fun hf hg _ => dualDerivative_add I b hf hg
    leibniz := fun hf ha _ => dualDerivative_leibniz I b hf ha }

theorem dualConnection_apply (b : CovariantDerivative I ℂ V)
    (f : ∀ p, V p →L[ℂ] ℂ) (p : M) (v : TangentSpace I p) (w : V p) :
    dualConnection I b f p v w =
      (mvfderiv I (fun q => f q (smoothFrame I (V := V) p q)) p v -
        f p (b (smoothFrame I (V := V) p) p v)) * lineCoordinates (V := V) p w := rfl

end KnotHolonomy.ContractRevision20261024.NativeComplexDualConnection
