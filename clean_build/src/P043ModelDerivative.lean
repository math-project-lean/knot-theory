import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! A fixed-model derivative with an implemented opaque value-and-proof
carrier. Its actual mfderiv equality is an ordinary checked projection
of that carrier. Generic composition and concrete invariant-map callers
therefore use fixed model instances before returning to actual mfderiv.
No derivative value, smoothness or invariance is assumed by this wrapper. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
open Function Filter
open scoped Topology Manifold ContDiff
namespace P043ModelDerivative
universe uK uE uF uH uH' uM uN
variable {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type uH} [TopologicalSpace H]
  {H' : Type uH'} [TopologicalSpace H']
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')

/-- A completely implemented derivative value with its exact equality.
Opacity prevents downstream kernel conversion from expanding the concrete
manifold's point-dependent tangent instances; the equality stays accessible. -/
opaque modelDerivativeData (f : M→N) (p : M) :
    {A : E→L[𝕜]F // A=(mfderiv I J f p : E→L[𝕜]F)} :=
  ⟨(mfderiv I J f p : E→L[𝕜]F),rfl⟩

def modelDerivative (f : M→N) (p : M) : E→L[𝕜]F :=
  (modelDerivativeData I J f p).val

theorem eq_mfderiv (f : M→N) (p : M) :
    modelDerivative I J f p=(mfderiv I J f p : E→L[𝕜]F) :=
  (modelDerivativeData I J f p).property

theorem mfderiv_eq (f : M→N) (p : M) :
    (mfderiv I J f p : E→L[𝕜]F)=modelDerivative I J f p :=
  (eq_mfderiv I J f p).symm

theorem comp (f : M→N) (g : M→M) (p : M)
    (hf : MDifferentiableAt I J f (g p)) (hg : MDifferentiableAt I I g p) :
    modelDerivative I J (f∘g) p=
      (modelDerivative I J f (g p)).comp (modelDerivative I I g p) := by
  rw [eq_mfderiv,eq_mfderiv,eq_mfderiv]
  exact mfderiv_comp p hf hg

theorem congr_germ (f h : M→N) (p : M) (he : f =ᶠ[𝓝 p] h) :
    modelDerivative I J f p=modelDerivative I J h p := by
  rw [eq_mfderiv,eq_mfderiv]
  exact he.mfderiv_eq (I:=I) (I':=J)

theorem invariant (f : M→N) (g : M→M) (p : M)
    (hf : MDifferentiableAt I J f (g p)) (hg : MDifferentiableAt I I g p)
    (he : f∘g =ᶠ[𝓝 p] f) :
    (modelDerivative I J f (g p)).comp (modelDerivative I I g p)=
      modelDerivative I J f p :=
  (comp I J f g p hf hg).symm.trans (congr_germ I J (f∘g) f p he)

theorem invariant_with (f : M→N) (g : M→M) (p : M) (T : E→L[𝕜]E)
    (hf : MDifferentiableAt I J f (g p)) (hg : MDifferentiableAt I I g p)
    (hT : modelDerivative I I g p=T) (he : f∘g =ᶠ[𝓝 p] f) :
    (modelDerivative I J f (g p)).comp T=modelDerivative I J f p := by
  rw [←hT]
  exact invariant I J f g p hf hg he

theorem of_contMDiff (f : M→N) (g : M→M) (p : M) (T : E→L[𝕜]E)
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I I ∞ g)
    (hT : modelDerivative I I g p=T) (he : ∀q,f (g q)=f q) :
    (modelDerivative I J f (g p)).comp T=modelDerivative I J f p :=
  invariant_with I J f g p T (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)) hT (Filter.Eventually.of_forall he)

/-- This final bridge consumes only the fixed-model equality. Concrete
callers can store that equality as a separate opaque theorem first. -/
theorem to_mfderiv (f : M→N) (g : M→M) (p : M) (T : E→L[𝕜]E)
    (h : (modelDerivative I J f (g p)).comp T=modelDerivative I J f p) :
    (mfderiv I J f (g p) : E→L[𝕜]F).comp T=(mfderiv I J f p : E→L[𝕜]F) := by
  rw [←eq_mfderiv I J f (g p),←eq_mfderiv I J f p]
  exact h

#print axioms modelDerivativeData
#print axioms eq_mfderiv
#print axioms comp
#print axioms of_contMDiff
#print axioms to_mfderiv
end P043ModelDerivative
