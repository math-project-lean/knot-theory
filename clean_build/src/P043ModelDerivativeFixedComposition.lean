import P043ModelDerivative

/-! Composition is elaborated once using the fixed model spaces.  The
resulting expression is definitionally the ordinary continuous-linear
composition of the actual manifold derivatives. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 100000
open Function Filter
open scoped Topology Manifold ContDiff
namespace P043ModelDerivative
universe uK uE uF uH uH' uM uN
variable {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The typeclass arguments of composition are the fixed model spaces. -/
abbrev modelComp (A : E→L[𝕜]F) (T : E→L[𝕜]E) : E→L[𝕜]F :=
  A.comp T

variable {H : Type uH} [TopologicalSpace H]
  {H' : Type uH'} [TopologicalSpace H']
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')

theorem to_mfderiv_fixed (f : M→N) (g : M→M) (p : M) (T : E→L[𝕜]E)
    (h : modelComp (E:=E) (F:=F) (modelDerivative I J f (g p)) T=modelDerivative I J f p) :
    modelComp (E:=E) (F:=F) (mfderiv I J f (g p) : E→L[𝕜]F) T=
      (mfderiv I J f p : E→L[𝕜]F) :=
  to_mfderiv I J f g p T h

#print axioms to_mfderiv_fixed
end P043ModelDerivative
