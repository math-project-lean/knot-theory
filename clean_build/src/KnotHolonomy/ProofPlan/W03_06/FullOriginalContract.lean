import KnotHolonomy.ProofPlan.W03_06.Contract

/-!
Full original task03.06, retaining the real LT interval of manuscript A.2.
The earlier numerical/target LT statements cover rational strict-interior
spectral inputs only. They remain available, but do not replace the assertion
for every real frequency above birth through the included upper endpoint.

The actual four-dimensional comparison keeps its separate rational,
integral-compatible cone domain. No irrational Floer invariant or comparison
is asserted. Every full-interval LT and geometric existence proof stays open.
-/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.FullContracts20261013.ClassicalRealization
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofContracts20261013.Classical

/-- The actual Hermitian inertia on the whole real interval (birth,upper].
ParameterInterval supplies the included upper bound; there is no rationality
or strict-upper hypothesis. The original actual Gauss form and basis remain. -/
def FullIntervalSurfaceLTSignatureGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ x : ParameterInterval m, birthFrequency (m : ℝ) < (x : ℝ) →
      actualSurfaceLTSignature m hm (spectralUnit (x : ℝ)) = -2

/-- The same actual target form and exp(4*pi*i*omega), on all real (birth,upper].
Its geometric Seifert realization remains the original upstream03.03 output. -/
def FullIntervalTargetLTSignatureGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m),
    birthFrequency (m : ℝ) < (x : ℝ) → TargetLTSignature m hm (x : ℝ) = -2

def FullIntervalLTOutput : Prop :=
  FullIntervalSurfaceLTSignatureGoal ∧ FullIntervalTargetLTSignatureGoal

/-- Exact restriction of a future full-interval proof to the older spectral set. -/
theorem fullIntervalSurface_to_spectral
    (h : FullIntervalSurfaceLTSignatureGoal) : ActualSurfaceLTSignatureGoal := by
  intro m hm hm2 x hx
  exact h m hm hm2 x hx.1

theorem fullIntervalTarget_to_spectral
    (h : FullIntervalTargetLTSignatureGoal) : ActualTargetLTSignatureGoal := by
  intro m hm x hx
  exact h m hm x hx.1

/-- The target is the same actual surface form, not a freely supplied invariant. -/
theorem fullIntervalTarget_of_surface
    (h : FullIntervalSurfaceLTSignatureGoal) : FullIntervalTargetLTSignatureGoal := by
  intro m hm x hx
  exact h m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hm) hm x hx

theorem fullIntervalLT_to_classical
    (h : FullIntervalLTOutput) : Task0306.ClassicalOutput :=
  ⟨fullIntervalSurface_to_spectral h.1, fullIntervalTarget_to_spectral h.2⟩

end KnotHolonomy.FullContracts20261013.ClassicalRealization

namespace KnotHolonomy.FullContracts20261013.EndpointIndexContracts.Task0306
universe u

/-- Original rational-domain4D output and the restored full real LT assertion.
No original input, same-S condition or cone/weight quantifier is removed. -/
def FullOriginalOutput : Prop :=
  Output.{u} ∧ ClassicalRealization.FullIntervalLTOutput

/-- The input is literally the existing full-task Input. No conclusion is
added as a premise to repair the inherited numerical domain gap. -/
def FullOriginalContract : Prop := Input → FullOriginalOutput.{u}

theorem fullOriginalOutput_to_existing
    (h : FullOriginalOutput.{u}) : Output.{u} := h.1

theorem fullOriginalContract_to_existing
    (h : FullOriginalContract.{u}) : Contract.{u} := fun hi => (h hi).1

/-- Conditional record packing only; neither supplied mathematical output is proved. -/
theorem fullOriginalOutput_of_fullInterval_and_geometric
    (hLT : ClassicalRealization.FullIntervalLTOutput)
    (hGeometry : GeometricIncomingNormalizationOutput.{u}) : FullOriginalOutput.{u} :=
  ⟨⟨ClassicalRealization.fullIntervalLT_to_classical hLT, hGeometry⟩, hLT⟩

end KnotHolonomy.FullContracts20261013.EndpointIndexContracts.Task0306
