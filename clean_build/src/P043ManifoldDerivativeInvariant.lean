import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! Derivative invariance is proved over abstract manifolds before the
original geometric point maps are substituted.  Concrete callers supply
their already proved smoothness, actual derivative, and invariance. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 100000
open Function Filter
open scoped Topology Manifold ContDiff

namespace P043ManifoldDerivativeInvariant
universe uK uE uF uH uH' uM uN
variable {𝕜 : Type uK} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type uH} [TopologicalSpace H]
  {H' : Type uH'} [TopologicalSpace H']
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
  (f : M→N) (g : M→M) (p : M) (T : E→L[𝕜]E)

theorem of_eventuallyEq
    (hf : MDifferentiableAt I J f (g p))
    (hg : MDifferentiableAt I I g p)
    (hT : (mfderiv I I g p : E→L[𝕜]E)=T)
    (he : f∘g =ᶠ[𝓝 p] f) :
    (mfderiv I J f (g p) : E→L[𝕜]F).comp T=(mfderiv I J f p : E→L[𝕜]F) := by
  have hc : (mfderiv I J (f∘g) p : E→L[𝕜]F)=
      (mfderiv I J f (g p) : E→L[𝕜]F).comp (mfderiv I I g p : E→L[𝕜]E) :=
    mfderiv_comp p hf hg
  have hi : (mfderiv I J (f∘g) p : E→L[𝕜]F)=(mfderiv I J f p : E→L[𝕜]F) :=
    he.mfderiv_eq (I:=I) (I':=J)
  have ht : (mfderiv I J f (g p) : E→L[𝕜]F).comp T=
      (mfderiv I J f (g p) : E→L[𝕜]F).comp (mfderiv I I g p : E→L[𝕜]E) :=
    congrArg (fun A : E→L[𝕜]E=>(mfderiv I J f (g p) : E→L[𝕜]F).comp A) hT.symm
  exact ht.trans (hc.symm.trans hi)

theorem of_pointwise
    (hf : MDifferentiableAt I J f (g p))
    (hg : MDifferentiableAt I I g p)
    (hT : (mfderiv I I g p : E→L[𝕜]E)=T)
    (he : ∀q,f (g q)=f q) :
    (mfderiv I J f (g p) : E→L[𝕜]F).comp T=(mfderiv I J f p : E→L[𝕜]F) :=
  of_eventuallyEq I J f g p T hf hg hT (Filter.Eventually.of_forall he)

/-- Smooth callers also avoid elaborating the differentiability
conversion over their concrete geometric data. -/
theorem of_contMDiff
    (hf : ContMDiff I J ∞ f) (hg : ContMDiff I I ∞ g)
    (hT : (mfderiv I I g p : E→L[𝕜]E)=T) (he : ∀q,f (g q)=f q) :
    (mfderiv I J f (g p) : E→L[𝕜]F).comp T=(mfderiv I J f p : E→L[𝕜]F) :=
  of_pointwise I J f g p T
    (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) hT he

#print axioms of_eventuallyEq
#print axioms of_contMDiff
end P043ManifoldDerivativeInvariant
