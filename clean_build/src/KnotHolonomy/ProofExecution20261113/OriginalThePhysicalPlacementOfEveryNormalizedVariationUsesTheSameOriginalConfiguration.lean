import KnotHolonomy.ProofExecution20261113.OriginalTheOneLowSolutionAndItsSameTargetLiftEveryPhysicalOrder
import KnotHolonomy.ProofExecution20261113.OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
import KnotHolonomy.ProofExecution20261113.OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative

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
open OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative
open OriginalTheOneHigherTargetReadsTheActualWeightedQuadraticTerm
open OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration

universe u

private theorem same_native_jet_from_the_unweighted_value :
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
  ∀ k : ℕ, ∀ x y : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k,
    (∀ᵐ q ∂μ, x.val 0 q = y.val 0 q) → x.val = y.val := by
  intro _K _d _ν _omega S G P _E J _g _A _D μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro hGeom k x y h
  have hRead : ∀ᵐ q ∂μ.restrict Set.univ, x.val 0 q = y.val 0 q := by
    rw [Measure.restrict_univ]
    exact h
  have hSlots :=
    (the_open_physical_value_in_its_four_true_metric_directions_determines_every_native_jet_on_that_same_set
      S hGeom Set.univ isOpen_univ).1 1 k x y hRead
  apply WithLp.ofLp_injective 2
  funext i
  change x.val i = y.val i
  apply Lp.ext
  have hi : ∀ᵐ q ∂μ.restrict Set.univ, x.val i q = y.val i q := hSlots i
  rw [Measure.restrict_univ] at hi
  exact hi

theorem the_physical_placement_of_every_normalized_variation_uses_the_same_original_configuration :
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
      ∃ loc : Ah → S.Configuration,
        (∀ x, (loc x).val =
          actualOriginalJetRestriction S 1 (m-1) m (Nat.sub_le _ _) (β + M x).val) ∧
        (∀ x b, PhysOne 1 m x b → Phys0 (loc x) (fun q => a q + φ q • b q)) ∧
        Function.Injective loc ∧
        (∀ x y, (∀ᵐ q ∂μ, (loc x).val 0 q = (loc y).val 0 q) → x = y) ∧
        (∀ x b, PhysOne 1 m x b →
          ∀ z : S.Configuration, Phys0 z (fun q => a q + φ q • b q) → z = loc x) := by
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
  intro Aref Dref Tensor _Jet _Native _X _hX enc m Ah φ _hm hφ PhysOne Phys0 a β hβ M hM
  let loc : Ah → S.Configuration := fun x =>
    ⟨actualOriginalJetRestriction S 1 (m-1) m (Nat.sub_le _ _) (β + M x).val,
      actual_original_jet_restriction_maps_sobolev_set S 1 (m-1) m (Nat.sub_le _ _)
        (β + M x).val (enc 1 m (β + M x)).property⟩
  have hSlot (x : Ah) : (loc x).val 0 = (β + M x).val 0 := by
    change actualOriginalJetRestriction S 1 (m-1) m (Nat.sub_le _ _) (β + M x).val 0 =
      (β + M x).val 0
    rw [actual_original_jet_restriction_value]
    rfl
  have hValue (x : Ah) :
      ∀ᵐ q ∂μ, (loc x).val 0 q = β.val 0 q + φ q • x.val 0 q := by
    rw [hSlot x]
    change ∀ᵐ q ∂μ, (β.val 0 + (M x).val 0) q = β.val 0 q + φ q • x.val 0 q
    filter_upwards [Lp.coeFn_add (β.val 0) ((M x).val 0), hM x] with q hsum hw
    change (β.val 0 + (M x).val 0) q = β.val 0 q + (M x).val 0 q at hsum
    exact hsum.trans (congrArg (β.val 0 q + ·) hw)
  let R (q : P) := CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) (p := 1) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis
  have hRead (k : ℕ) (v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 k)
      (T : Tensor 1) :
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k (fun _ => 1) v T ↔
        ∀ᵐ q ∂μ, R q (T q) = v.val 0 q := by
    unfold ASDDomains.PhysicalRealization
    constructor
    · intro h
      filter_upwards [h] with q hq
      simp only [R, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantWeakSobolev.weightedTensor, ASDDomains.zeroJet, one_mul, one_smul] at hq ⊢
      exact hq
    · intro h
      filter_upwards [h] with q hq
      simp only [R, CFCMetricReadout.originalTensorReadout_full_value,
        CovariantWeakSobolev.weightedTensor, ASDDomains.zeroJet, one_mul, one_smul] at hq ⊢
      exact hq
  have hPhys (x : Ah) (b : Tensor 1) (hb : PhysOne 1 m x b) :
      Phys0 (loc x) (fun q => a q + φ q • b q) := by
    apply (hRead (m-1) (loc x) (fun q => a q + φ q • b q)).2
    filter_upwards [hValue x, (hRead m (enc 1 m β) a).1 hβ,
      (hRead m (enc 1 m x) b).1 hb] with q hv ha hx
    change R q (a q + φ q • b q) = (loc x).val 0 q
    rw [map_add, map_smul, ha, hx]
    exact hv.symm
  have hRecover (x y : Ah)
      (he : ∀ᵐ q ∂μ, (loc x).val 0 q = (loc y).val 0 q) : x = y := by
    apply Subtype.ext
    apply same_native_jet_from_the_unweighted_value S hGeom m (enc 1 m x) (enc 1 m y)
    filter_upwards [hValue x, hValue y, he] with q hx hy hxy
    exact smul_right_injective _ (ne_of_gt (hφ q))
      (add_left_cancel (hx.symm.trans (hxy.trans hy)))
  refine ⟨loc, fun _ => rfl, hPhys, ?_, hRecover, ?_⟩
  · intro x y he
    apply hRecover x y
    rw [he]
    exact Filter.Eventually.of_forall fun _ => rfl
  · intro x b hb z hz
    apply Subtype.ext
    apply same_native_jet_from_the_unweighted_value S hGeom (m-1) z (loc x)
    filter_upwards [(hRead (m-1) z (fun q => a q + φ q • b q)).1 hz,
      (hRead (m-1) (loc x) (fun q => a q + φ q • b q)).1 (hPhys x b hb)] with q h1 h2
    exact h1.symm.trans h2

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
      ∃ loc : Ah → S.Configuration,
        (∀ x, (loc x).val =
          actualOriginalJetRestriction S 1 (m-1) m (Nat.sub_le _ _) (β + M x).val) ∧
        (∀ x b, PhysOne 1 m x b → Phys0 (loc x) (fun q => a q + φ q • b q)) ∧
        Function.Injective loc ∧
        (∀ x y, (∀ᵐ q ∂μ, (loc x).val 0 q = (loc y).val 0 q) → x = y) ∧
        (∀ x b, PhysOne 1 m x b →
          ∀ z : S.Configuration, Phys0 z (fun q => a q + φ q • b q) → z = loc x) := the_physical_placement_of_every_normalized_variation_uses_the_same_original_configuration.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration
