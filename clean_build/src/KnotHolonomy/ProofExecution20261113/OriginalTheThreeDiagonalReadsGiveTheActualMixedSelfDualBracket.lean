import KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalWeakCurvaturesHaveExactlyTheSameExteriorIncrement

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

open private expand_increment from KnotHolonomy.ProofExecution20261113.OriginalTwoPhysicalWeakCurvaturesHaveExactlyTheSameExteriorIncrement

namespace KnotHolonomy.ProofExecution20261113.OriginalTheThreeDiagonalReadsGiveTheActualMixedSelfDualBracket

universe u

private theorem hodgeAt_add {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    ∀ (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] E),
      ASDGeometry.hodgeAt G g q (A + B) =
        ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by
  let _ := G.ambientCharts
  intro A B
  have raised (i j : Fin 4) :
      ASDGeometry.raisedCoefficient G g q (A + B) i j =
        ASDGeometry.raisedCoefficient G g q A i j + ASDGeometry.raisedCoefficient G g q B i j := by
    simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.add_apply,
      smul_add, Finset.sum_add_distrib]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
    raised, smul_add, Finset.sum_add_distrib]

private theorem half_difference {E : Type u} [AddCommGroup E] [Module ℝ E]
    (a b c : E) :
    c = a + b + ((1 / 2 : ℝ) • (c - a - b) + (1 / 2 : ℝ) • (c - a - b)) := by
  rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  abel

private theorem mixed_increment (W : Type u) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W]
    (t : ℝ) (x y p r : ASDAdjoint.AdjointFiber W) :
    let C := originalAdjointCommutator W
    (1 / 2 : ℝ) • ((2 * t) • C (x + p) (y + r) -
      (2 * t) • C x y - (2 * t) • C p r) = t • (C x r - C y p) := by
  intro C
  have e : C (x + p) (y + r) = C x y + C x r - C y p + C p r := by
    simpa only [one_smul] using expand_increment W 1 x y p r
  rw [← smul_sub, ← smul_sub, smul_smul, show (1 / 2 : ℝ) * (2 * t) = t by ring, e]
  congr 1
  abel

theorem the_three_diagonal_reads_give_the_actual_mixed_self_dual_bracket :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
      letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
      letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
      letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
      letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
      letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
      letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      ∀ q : P,
        let V := TangentSpace (𝓡 4) q
        let E := ASDAdjoint.Fiber S.bundle q
        let H := V [⋀^Fin 2]→L[ℝ] E
        let sd := fun W : H => (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
        let read := fun W : H =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
            ASDDomains.coefficientBasis (sd W).toContinuousMultilinearMap) : NativePointRows)
        ∀ (t : ℝ) (U V' : V → E) (D₁ D₂ D₃ : H),
          let C := originalAdjointCommutator (S.bundle.Fiber q)
          (∀ v w, D₁ ![v,w] = (2 * t) • C (U v) (U w)) →
          (∀ v w, D₂ ![v,w] = (2 * t) • C (V' v) (V' w)) →
          (∀ v w, D₃ ![v,w] = (2 * t) • C (U v + V' v) (U w + V' w)) →
          let F := (1 / 2 : ℝ) • (D₃ - D₁ - D₂)
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let isC := fun x y z : E => ∀ s : S.bundle.Fiber q,
            op z s = op x (op y s) - op y (op x s)
          read D₃ = read D₁ + read D₂ + (2 : ℝ) • read F ∧
          ∀ v w, ∃ u u' : E, isC (U v) (V' w) u ∧ isC (U w) (V' v) u' ∧
            F ![v,w] = t • (u - u') := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g ad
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
  intro q V E H sd read t U V' D₁ D₂ D₃ C h₁ h₂ h₃ F op isC
  have sd_add (A B : H) : sd (A + B) = sd A + sd B := by
    dsimp only [sd]
    rw [hodgeAt_add G g q A B, add_add_add_comm A B, smul_add]
  have read_add (A B : H) : read (A + B) = read A + read B := by
    have h : (sd (A + B)).toContinuousMultilinearMap =
        (sd A).toContinuousMultilinearMap + (sd B).toContinuousMultilinearMap := by
      exact congrArg (fun W : H => W.toContinuousMultilinearMap) (sd_add A B)
    dsimp only [read]
    rw [h, map_add]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · exact (zero_add _).symm
    · rfl
  constructor
  · have eq : D₃ = D₁ + D₂ + (F + F) := half_difference D₁ D₂ D₃
    exact (congrArg read eq).trans (by rw [read_add, read_add, read_add, two_smul ℝ])
  · intro v w
    refine ⟨C (U v) (V' w), C (U w) (V' v), ?_, ?_, ?_⟩
    · intro s
      exact original_adjoint_commutator_toEnd_apply (S.bundle.Fiber q) _ _ s
    · intro s
      exact original_adjoint_commutator_toEnd_apply (S.bundle.Fiber q) _ _ s
    · change (1 / 2 : ℝ) • (D₃ ![v,w] - D₁ ![v,w] - D₂ ![v,w]) = _
      rw [h₃, h₁, h₂]
      exact mixed_increment (S.bundle.Fiber q) t (U v) (U w) (V' v) (V' w)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      let ad := ASDAdjoint.AdjointModel
      letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
      letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
      letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
      letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
        fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
      letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
        fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
      letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
        fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
      letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
        fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
        fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
        fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
      ∀ q : P,
        let V := TangentSpace (𝓡 4) q
        let E := ASDAdjoint.Fiber S.bundle q
        let H := V [⋀^Fin 2]→L[ℝ] E
        let sd := fun W : H => (1 / 2 : ℝ) • (W + ASDGeometry.hodgeAt G g q W)
        let read := fun W : H =>
          (WithLp.toLp 2 (0, CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber S.bundle) (p := 2) ad g q
            ASDDomains.coefficientBasis (sd W).toContinuousMultilinearMap) : NativePointRows)
        ∀ (t : ℝ) (U V' : V → E) (D₁ D₂ D₃ : H),
          let C := originalAdjointCommutator (S.bundle.Fiber q)
          (∀ v w, D₁ ![v,w] = (2 * t) • C (U v) (U w)) →
          (∀ v w, D₂ ![v,w] = (2 * t) • C (V' v) (V' w)) →
          (∀ v w, D₃ ![v,w] = (2 * t) • C (U v + V' v) (U w + V' w)) →
          let F := (1 / 2 : ℝ) • (D₃ - D₁ - D₂)
          let op := ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q)
          let isC := fun x y z : E => ∀ s : S.bundle.Fiber q,
            op z s = op x (op y s) - op y (op x s)
          read D₃ = read D₁ + read D₂ + (2 : ℝ) • read F ∧
          ∀ v w, ∃ u u' : E, isC (U v) (V' w) u ∧ isC (U w) (V' v) u' ∧
            F ![v,w] = t • (u - u') := the_three_diagonal_reads_give_the_actual_mixed_self_dual_bracket.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheThreeDiagonalReadsGiveTheActualMixedSelfDualBracket
