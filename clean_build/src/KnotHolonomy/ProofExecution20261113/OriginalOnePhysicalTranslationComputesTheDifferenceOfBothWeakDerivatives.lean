import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalOneActualGaugeTransportsTheWeakEquationAndBothPhysicalSlots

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
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration
open OriginalOneActualGaugeTransportsTheWeakEquationAndBothPhysicalSlots

namespace KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTranslationComputesTheDifferenceOfBothWeakDerivatives

universe u

theorem one_physical_translation_computes_the_difference_of_both_weak_derivatives :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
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
  let Aref := A.val.val
  let Dref := D
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule S
  let hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩
    let m := S.order
      let Ah := X 1 m
      let φ := S.weight
      ∀ (_hm : 4 ≤ m), (∀ q : P, 0 < φ q) →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field
      let Phys0 := fun x : S.Configuration =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x
      ∀ (a : Tensor 1) (β : Ah), PhysOne 1 m β a →
      ∀ M : Ah →L[ℝ] Ah,
        (∀ x : Ah, (fun q => (M x).val 0 q) =ᵐ[μ] fun q => φ q • (x.val 0 q)) →
      ∀ (a₀ s : S.Solution) (y : S.Configuration) (z : Ah) (b : Tensor 1),
        Phys0 a₀.val a → PhysOne 1 m z b →
        Phys0 y (fun q => a q + φ q • b q) → S.Equivalent s.val y →
        let i : Fin (m+1) := ⟨1, by omega⟩;
        let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            g q ASDDomains.coefficientBasis (T q);
        let Form := ASDClosedGraph.TwoForm E;
        ∃ (u₀ u₁ : Tensor 1) (du₀ du₁ : Tensor 2) (H₀ H₁ F₀ F₁ : Form),
          ASDClosedGraph.CurvatureRepresents E Aref H₀ ∧
          ASDClosedGraph.CurvatureRepresents E Aref H₁ ∧
          ASDClosedGraph.WeakCurvatureIdentity E μ u₀ du₀ H₀ F₀ ∧
          ASDClosedGraph.WeakCurvatureIdentity E μ u₁ du₁ H₁ F₁ ∧
          (∀ᵐ q ∂μ, u₀ q = a q ∧ u₁ q = a q + φ q • b q) ∧
          (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₀ q = 0) ∧
          (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₁ q = 0) ∧
          (∀ᵐ q ∂μ, val 2 du₁ q - val 2 du₀ q = (M z).val i q) := by
  intro _K _d _ν _omega S G P E J g _A _D μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro hGeom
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
  intro _Aref _Dref Tensor _Jet _Native _X _hX _enc m Ah φ hm hφ PhysOne Phys0 a β hβ M hM
    a₀ s y z b ha₀ hb hy hEq i val _Form
  obtain ⟨loc, hSlot, _, _, _, hUnique⟩ :=
    the_physical_placement_of_every_normalized_variation_uses_the_same_original_configuration
      S hGeom hm hφ a β hβ M hM
  have hBase : a₀.val = loc 0 := by
    have hZero : PhysOne 1 m (0 : Ah) (0 : Tensor 1) := by
      change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) (0 : Tensor 1) q) =ᵐ[μ]
          (fun q => (1 : ℝ) • (0 : Lp (NativeCoordinate 1) 2 μ) q)
      filter_upwards [Lp.coeFn_zero (NativeCoordinate 1) 2 μ] with q hq
      change (0 : Lp (NativeCoordinate 1) 2 μ) q = 0 at hq
      rw [hq, one_smul]
      have hz := map_zero (CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber E) (p := 1) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis)
      simp only [CFCMetricReadout.originalTensorReadout_full_value,
        CovariantWeakSobolev.weightedTensor, one_mul] at hz ⊢
      exact hz
    apply hUnique 0 0 hZero a₀.val
    have he : (fun q => a q + φ q • (0 : Tensor 1) q) = a := by
      funext q
      let V := ContinuousMultilinearMap ℝ
        (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)
      let u : V := a q
      let c : ℝ := φ q
      have hAux {W : Type u} [AddCommGroup W] [Module ℝ W] (t : ℝ) :
          t • (0 : W) = 0 := by simp
      have hz : c • (0 : V) = (0 : V) := hAux (W := V) c
      have hu : u + (0 : V) = u := add_zero u
      exact (congrArg (fun v : V => u + v) hz).trans hu
    rw [he]
    exact ha₀
  have hMoved : y = loc z := hUnique z b hb y hy
  let j : Fin (m-1+1) := ⟨1, by omega⟩
  have hFirst (x : Ah) : (loc x).val j = (β + M x).val i := by
    rewrite [hSlot x, actual_original_jet_restriction_value]
    rfl
  have hFirst₀ : a₀.val.val j = β.val i := by
    rw [hBase, hFirst, map_zero, add_zero]
  have hFirst₁ : y.val j = β.val i + (M z).val i := by
    rewrite [hMoved, hFirst]
    rfl
  obtain ⟨h₀, hTransport⟩ :=
    one_actual_gauge_transports_the_weak_equation_and_both_physical_slots S hGeom hm a₀
  obtain ⟨u₀, du₀, H₀, F₀, _, _, hH₀, hF₀, hSD₀, hdu₀, hu₀⟩ := h₀
  obtain ⟨u₁, du₁, H₁, F₁, _, _, hH₁, hF₁, hSD₁, hdu₁, hu₁⟩ := hTransport s y hEq
  refine ⟨u₀, u₁, du₀, du₁, H₀, H₁, F₀, F₁, hH₀, hH₁, hF₀, hF₁, ?_, hSD₀, hSD₁, ?_⟩
  · exact (hu₀ a ha₀).and (hu₁ _ hy)
  · change ∀ᵐ q ∂μ, val 2 du₀ q = a₀.val.val j q at hdu₀
    change ∀ᵐ q ∂μ, val 2 du₁ q = y.val j q at hdu₁
    rw [hFirst₀] at hdu₀
    rw [hFirst₁] at hdu₁
    filter_upwards [hdu₀, hdu₁, Lp.coeFn_add (β.val i) ((M z).val i)] with q h₀q h₁q hsum
    change (β.val i + (M z).val i) q = β.val i q + (M z).val i q at hsum
    rw [h₀q, h₁q, hsum, add_sub_cancel_left]

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  S.GeometryConditions →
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
  let Aref := A.val.val
  let Dref := D
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let X : (p k : ℕ) → Submodule ℝ (Jet p k) := originalNativeSobolevSubmodule S
  let hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S;
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩
    let m := S.order
      let Ah := X 1 m
      let φ := S.weight
      ∀ (_hm : 4 ≤ m), (∀ q : P, 0 < φ q) →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field
      let Phys0 := fun x : S.Configuration =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x
      ∀ (a : Tensor 1) (β : Ah), PhysOne 1 m β a →
      ∀ M : Ah →L[ℝ] Ah,
        (∀ x : Ah, (fun q => (M x).val 0 q) =ᵐ[μ] fun q => φ q • (x.val 0 q)) →
      ∀ (a₀ s : S.Solution) (y : S.Configuration) (z : Ah) (b : Tensor 1),
        Phys0 a₀.val a → PhysOne 1 m z b →
        Phys0 y (fun q => a q + φ q • b q) → S.Equivalent s.val y →
        let i : Fin (m+1) := ⟨1, by omega⟩;
        let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            g q ASDDomains.coefficientBasis (T q);
        let Form := ASDClosedGraph.TwoForm E;
        ∃ (u₀ u₁ : Tensor 1) (du₀ du₁ : Tensor 2) (H₀ H₁ F₀ F₁ : Form),
          ASDClosedGraph.CurvatureRepresents E Aref H₀ ∧
          ASDClosedGraph.CurvatureRepresents E Aref H₁ ∧
          ASDClosedGraph.WeakCurvatureIdentity E μ u₀ du₀ H₀ F₀ ∧
          ASDClosedGraph.WeakCurvatureIdentity E μ u₁ du₁ H₁ F₁ ∧
          (∀ᵐ q ∂μ, u₀ q = a q ∧ u₁ q = a q + φ q • b q) ∧
          (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₀ q = 0) ∧
          (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F₁ q = 0) ∧
          (∀ᵐ q ∂μ, val 2 du₁ q - val 2 du₀ q = (M z).val i q) := one_physical_translation_computes_the_difference_of_both_weak_derivatives.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTranslationComputesTheDifferenceOfBothWeakDerivatives
