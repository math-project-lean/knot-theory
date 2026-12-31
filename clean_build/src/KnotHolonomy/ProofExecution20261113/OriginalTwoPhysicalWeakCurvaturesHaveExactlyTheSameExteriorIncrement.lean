import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothRealizationOfAnActualSolutionHasPointwiseAntiSelfDualCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeTraceIsTheNegativeSumOfTheTwoNormalizedRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings

open private curvature_unique from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalWeakCurvaturesHaveExactlyTheSameExteriorIncrement

universe u

section FiberCalculation

variable (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

open ASDAdjoint (AdjointFiber)
open ASDAdjoint.AdjointFiber (toEnd)

/-- Recover the actual adjoint element from the defining action on every vector. -/
private theorem recover_curvature
    (F H D x y : AdjointFiber V)
    (h : ∀ s : V, toEnd V F s =
      toEnd V H s + toEnd V D s + toEnd V x (toEnd V y s) - toEnd V y (toEnd V x s)) :
    F = H + D + originalAdjointCommutator V x y := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  change toEnd V F s = toEnd V H s + toEnd V D s +
    toEnd V (originalAdjointCommutator V x y) s
  rw [h s, original_adjoint_commutator_toEnd_apply, add_sub_assoc]

/-- Both mixed terms use the same ordering of the supplied bracket tensor. -/
private theorem expand_increment (t : ℝ) (x y p r : AdjointFiber V) :
    originalAdjointCommutator V (x + t • p) (y + t • r) =
      originalAdjointCommutator V x y +
        t • originalAdjointCommutator V x r -
        t • originalAdjointCommutator V y p +
        t • t • originalAdjointCommutator V p r := by
  let B := originalAdjointCommutator V
  have swap (a b : AdjointFiber V) : B a b = -B b a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    change toEnd V (originalAdjointCommutator V a b) z =
      -toEnd V (originalAdjointCommutator V b a) z
    rw [original_adjoint_commutator_toEnd_apply, original_adjoint_commutator_toEnd_apply,
      neg_sub]
  have right (a b c : AdjointFiber V) :
      B a (b + t • c) = B a b + t • B a c := by
    let L := originalAdjointCommutatorLinear V a
    change L (b + t • c) = L b + t • L c
    rw [map_add, map_smul]
  have left (z : AdjointFiber V) : B (x + t • p) z = B x z + t • B p z := by
    rw [swap (x + t • p) z, right, swap z x, swap z p, smul_neg]
    abel
  change B (x + t • p) (y + t • r) =
    B x y + t • B x r - t • B y p + t • t • B p r
  rw [left, right, right, swap p y, smul_add, smul_neg]
  abel

/-- Subtract before alternating. The second supplied row has already absorbed
twice the weight, so its multiplier is exactly half the weight. -/
private theorem subtract_curvatures (t : ℝ)
    (F₀ F₁ H x y p r s₀ s₁ z₀ z₁ c c' d d' : AdjointFiber V)
    (h₀ : F₀ = H + (s₀ - z₀) + originalAdjointCommutator V x y)
    (h₁ : F₁ = H + (s₁ - z₁) + originalAdjointCommutator V (x + t • p) (y + t • r))
    (hc : c = originalAdjointCommutator V x r)
    (hc' : c' = originalAdjointCommutator V y p)
    (hd : d - d' = (2 * t) • originalAdjointCommutator V p r) :
    F₁ - F₀ = (s₁ - s₀ + t • c + (t / 2) • d) -
      (z₁ - z₀ + t • c' + (t / 2) • d') := by
  have hquad : t • t • originalAdjointCommutator V p r =
      (t / 2) • d - (t / 2) • d' := by
    rw [← smul_sub, hd, smul_smul, smul_smul, show t / 2 * (2 * t) = t * t by ring]
  rw [h₁, h₀, expand_increment V, hquad, hc, hc']
  abel

end FiberCalculation

theorem two_physical_weak_curvatures_have_exactly_the_same_exterior_increment :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let φ := S.weight;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Form := ASDClosedGraph.TwoForm E;
    ∀ (u₀ u₁ a b : Tensor 1) (du₀ du₁ c d : Tensor 2) (H₀ H₁ F₀ F₁ : Form),
      ASDClosedGraph.CurvatureRepresents E Aref H₀ →
      ASDClosedGraph.CurvatureRepresents E Aref H₁ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₀ du₀ H₀ F₀ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₁ du₁ H₁ F₁ →
      (∀ᵐ q ∂μ, u₀ q = a q ∧ u₁ q = a q + φ q • b q) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        c q ![v,w] = originalAdjointCommutator (E.Fiber q)
          (a q ![v]) (b q ![w])) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        d q ![v,w] - d q ![w,v] = (2 * φ q) •
          originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
      let U : Tensor 2 := fun q =>
        du₁ q - du₀ q + φ q • c q + (φ q / 2) • d q;
      ∀ᵐ q ∂μ, F₁ q - F₀ q = antisymmetricPart (U q) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E μ Aref φ
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro Tensor Form u₀ u₁ a b du₀ du₁ c d H₀ H₁ F₀ F₁ hH₀ hH₁ h₀ h₁ hu hc hd U
  have href : H₀ = H₁ := curvature_unique E Aref H₀ H₁ hH₀ hH₁
  rw [← href] at h₁
  unfold ASDClosedGraph.WeakCurvatureIdentity at h₀ h₁
  filter_upwards [h₀, h₁, hu] with q hq₀ hq₁ hqu
  apply ContinuousAlternatingMap.ext
  intro ξ
  have hξ : ![ξ 0,ξ 1] = ξ := by
    funext i
    fin_cases i <;> rfl
  suffices hpair : ∀ v w : TangentSpace (𝓡 4) q,
      (F₁ q - F₀ q) ![v,w] = antisymmetricPart (U q) ![v,w] by
    have h := hpair (ξ 0) (ξ 1)
    rw [hξ] at h
    exact h
  intro v w
  have hbase := recover_curvature (E.Fiber q) (F₀ q ![v,w]) (H₀ q ![v,w])
    (du₀ q ![v,w] - du₀ q ![w,v]) (u₀ q ![v]) (u₀ q ![w]) (hq₀ v w)
  have hstep := recover_curvature (E.Fiber q) (F₁ q ![v,w]) (H₀ q ![v,w])
    (du₁ q ![v,w] - du₁ q ![w,v]) (u₁ q ![v]) (u₁ q ![w]) (hq₁ v w)
  rw [hqu.1] at hbase
  rw [hqu.2] at hstep
  rw [antisymmetricPart_read]
  exact subtract_curvatures (E.Fiber q) (φ q)
    (F₀ q ![v,w]) (F₁ q ![v,w]) (H₀ q ![v,w])
    (a q ![v]) (a q ![w]) (b q ![v]) (b q ![w])
    (du₀ q ![v,w]) (du₁ q ![v,w]) (du₀ q ![w,v]) (du₁ q ![w,v])
    (c q ![v,w]) (c q ![w,v]) (d q ![v,w]) (d q ![w,v])
    hbase hstep (hc q v w) (hc q w v) (hd q v w)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let φ := S.weight;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Form := ASDClosedGraph.TwoForm E;
    ∀ (u₀ u₁ a b : Tensor 1) (du₀ du₁ c d : Tensor 2) (H₀ H₁ F₀ F₁ : Form),
      ASDClosedGraph.CurvatureRepresents E Aref H₀ →
      ASDClosedGraph.CurvatureRepresents E Aref H₁ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₀ du₀ H₀ F₀ →
      ASDClosedGraph.WeakCurvatureIdentity E μ u₁ du₁ H₁ F₁ →
      (∀ᵐ q ∂μ, u₀ q = a q ∧ u₁ q = a q + φ q • b q) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        c q ![v,w] = originalAdjointCommutator (E.Fiber q)
          (a q ![v]) (b q ![w])) →
      (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
        d q ![v,w] - d q ![w,v] = (2 * φ q) •
          originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
      let U : Tensor 2 := fun q =>
        du₁ q - du₀ q + φ q • c q + (φ q / 2) • d q;
      ∀ᵐ q ∂μ, F₁ q - F₀ q = antisymmetricPart (U q) := two_physical_weak_curvatures_have_exactly_the_same_exterior_increment.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalWeakCurvaturesHaveExactlyTheSameExteriorIncrement
