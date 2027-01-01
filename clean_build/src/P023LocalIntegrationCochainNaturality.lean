import P023LocalIntegrationOriginalReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function CategoryTheory CategoryTheory.Limits Manifold Convexity
open scoped Simplicial ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
open SC20Actual SC22 SC22R1
open KnotHolonomy.Dots.SharedGeometry

section Absolute
variable (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓡∂4) ∞ M] [IsManifold (𝓡∂4) ∞ N]
  (P : M → N) (hP : ContMDiff (𝓡∂4) (𝓡∂4) ∞ P)

/-- Cochain naturality for a literal smooth-simplex map, proved from the
same original coordinate integral on each rational generator. -/
theorem absoluteIntegration_natural
    (f : actualSmoothSingular M ⟶ actualSmoothSingular N) (k : ℕ)
    (hpost : ∀ (s : (actualSmoothSingular M) _⦋k⦌) (w : StdSimplex ℝ (Fin (k+1))),
      (TopCat.toSSetObjEquiv (TopCat.of N) (Opposite.op ⦋k⦌)
        (f.app (Opposite.op ⦋k⦌) s).val) w =
      P ((TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op ⦋k⦌) s.val) w))
    (a : SC01.NativeSmooth (M := N) (𝓡∂4) k) :
    cochainPullback f k (absoluteIntegration N k a) =
      absoluteIntegration M k (SC01.nativeSmoothPullback (𝓡∂4) (𝓡∂4) hP k a) := by
  unfold absoluteIntegration
  rw [cochainOfValues_natural]
  apply cochainOfValues_congr
  intro s
  exact (simplexIntegral_natural_of_pointwise M N P hP k s.val
    (f.app _ s).val s.property (f.app _ s).property
    (fun y hy => hpost s (affineSimplexPoint k y hy)) a).symm
end Absolute

/-- The same relative quotient square transports a proved absolute equality.
It introduces no replacement quotient or assumed de Rham isomorphism. -/
theorem relativeDesc_natural {P Q : SSetPair.{0}} (f : P ⟶ Q) (k : ℕ)
    (a : Cochain P.right k) (b : Cochain Q.right k)
    (ha : (SSet.chainComplexMap P.hom rationalCoeff).f k ≫ a = 0)
    (hb : (SSet.chainComplexMap Q.hom rationalCoeff).f k ≫ b = 0)
    (hab : a = (SSet.chainComplexMap f.right rationalCoeff).f k ≫ b) :
    relativeDesc P k a ha =
      (SSetPair.chainComplexMap f rationalCoeff).f k ≫ relativeDesc Q k b hb := by
  apply (cancel_epi ((P.chainComplexπ rationalCoeff).f k)).mp
  have hπ := congrArg (fun g => g.f k) (SSetPair.chainComplexπ_naturality rationalCoeff f)
  simp only [HomologicalComplex.comp_f] at hπ
  rw [← Category.assoc, ← hπ, Category.assoc]
  change relativeForget P k (relativeDesc P k a ha) =
    (SSet.chainComplexMap f.right rationalCoeff).f k ≫
      relativeForget Q k (relativeDesc Q k b hb)
  rw [relativeDesc_forget, relativeDesc_forget]
  exact hab

#print axioms absoluteIntegration_natural
#print axioms relativeDesc_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023LocalIntegration
