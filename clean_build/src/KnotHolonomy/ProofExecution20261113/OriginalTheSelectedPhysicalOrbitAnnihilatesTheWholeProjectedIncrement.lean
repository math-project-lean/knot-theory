import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalTranslationComputesTheDifferenceOfBothWeakDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalBothActualWeakSolutionsKillTheFirstIncrementAndBothBracketRows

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
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open OriginalOnePhysicalTranslationComputesTheDifferenceOfBothWeakDerivatives
open OriginalBothActualWeakSolutionsKillTheFirstIncrementAndBothBracketRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedPhysicalOrbitAnnihilatesTheWholeProjectedIncrement

universe u

theorem the_selected_physical_orbit_annihilates_the_whole_projected_increment :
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
        ∀ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (E.Fiber q)
              (a q ![v]) (b q ![w])) →
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            d q ![v,w] - d q ![w,v] = (2 * φ q) •
              originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
        let i : Fin (m+1) := ⟨1, by omega⟩;
        let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            g q ASDDomains.coefficientBasis (T q);
        let L := fun (q : P) (t : NativeCoordinate 2) =>
          (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
        ∀ᵐ q ∂μ, L q ((show NativeCoordinate 2 from (M z).val i q) + φ q • val 2 c q + (φ q / 2) • val 2 d q) = 0 := by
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
    a₀ s y z b ha₀ hb hy hEq c d hc hd i val L
  obtain ⟨u₀, u₁, du₀, du₁, H₀, H₁, F₀, F₁, hH₀, hH₁, hF₀, hF₁, hu, hSD₀, hSD₁, hdiff⟩ :=
    one_physical_translation_computes_the_difference_of_both_weak_derivatives
      S hGeom hm hφ a β hβ M hM a₀ s y z b ha₀ hb hy hEq
  have hproject : ∀ᵐ q ∂μ, L q (val 2 du₁ q - val 2 du₀ q +
      φ q • val 2 c q + (φ q / 2) • val 2 d q) = 0 :=
    both_actual_weak_solutions_kill_the_first_increment_and_both_bracket_rows
      S u₀ u₁ a b du₀ du₁ c d H₀ H₁ F₀ F₁ hH₀ hH₁ hF₀ hF₁ hu hc hd hSD₀ hSD₁
  change ∀ᵐ q ∂μ, val 2 du₁ q - val 2 du₀ q = (show NativeCoordinate 2 from (M z).val i q) at hdiff
  filter_upwards [hproject, hdiff] with q hp hq
  rw [← hq]
  exact hp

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
        ∀ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (E.Fiber q)
              (a q ![v]) (b q ![w])) →
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            d q ![v,w] - d q ![w,v] = (2 * φ q) •
              originalAdjointCommutator (E.Fiber q) (b q ![v]) (b q ![w])) →
        let i : Fin (m+1) := ⟨1, by omega⟩;
        let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            g q ASDDomains.coefficientBasis (T q);
        let L := fun (q : P) (t : NativeCoordinate 2) =>
          (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
        ∀ᵐ q ∂μ, L q ((show NativeCoordinate 2 from (M z).val i q) + φ q • val 2 c q + (φ q / 2) • val 2 d q) = 0 := the_selected_physical_orbit_annihilates_the_whole_projected_increment.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedPhysicalOrbitAnnihilatesTheWholeProjectedIncrement
