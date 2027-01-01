import KnotHolonomy.ContractRevision20261020.NativeTensorPartialPointwiseBound

/-! Uniform local bound for an actual original scalar coordinate partial.
The two tensor norms are those of the SAME input tensor and its actual
native covariant tensor. Every coefficient constant is derived from the
given original smooth metric, reference connection, and adjoint geometry. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev CovariantWeakSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)

/-- One constant works for all actual smooth input tensors and every
coordinate index on the given compact set, before the input is chosen. -/
theorem nativeAdjointTensor_partial_uniformCompact_bound :
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ (q : ASDGeometry.Complement G) (p : ℕ) (C : Set (Model 4)), IsCompact C →
      C ⊆ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p)
        (ha : SmoothTensor (n := 4) ASDAdjoint.AdjointModel (p := p) a) (i : Fin 4)
        (index : Fin p → Fin 4) (out : Fin r) (z : Model 4), z ∈ C →
        |fderiv ℝ (tensorCoefficient (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) b (p := p) a q index out) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)| ≤
        B * (‖weightedTensor (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g b (p := p) (fun _ => 1) a
            ((extChartAt (𝓡 4) q).symm z)‖ +
          ‖weightedTensor (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g b (p := p + 1) (fun _ => 1)
            (nativeCovariantTensor (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) g A (p := p) a ha)
            ((extChartAt (𝓡 4) q).symm z)‖) := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A hA q p C hC hsub
  exact nativeTensor_partial_uniformCompact_bound ASDAdjoint.AdjointModel g b A hA
    q p C hC hsub
    (fun z hz v => NativeAdjointChartIsometry.continuousLinearEquivAt_norm E J q _ hz.2 v)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
