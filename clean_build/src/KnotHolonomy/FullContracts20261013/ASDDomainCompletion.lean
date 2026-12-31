import KnotHolonomy.FullContracts20261013.ASDDomains

/-! Exact canonical-completion identification output. The isometry must agree
with the literal full-jet inclusion of every original orbifold core tensor.
This file defines the obligation; it does not supply its proof. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.FullContracts20261013.ASDDomains
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
  (degree k : ℕ)

/-- Canonical core-commuting isometry from the actual completion to the actual
closed full-jet range. It is an output proposition, not an assumed equivalence. -/
def CompletionIdentificationGoal : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact ∃ e : SobolevCompletion E J atlas g μ Aref Dref degree k ≃ᵢ
      Sobolev E J atlas g μ Aref Dref degree k,
    ∀ a : OrbifoldCore E J atlas g μ Aref Dref degree k,
      e (a : SobolevCompletion E J atlas g μ Aref Dref degree k) =
        ofCore E J atlas g μ Aref Dref degree k a

end KnotHolonomy.FullContracts20261013.ASDDomains