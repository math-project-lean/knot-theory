import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDOriginalWeakWitnessGivesItsUnperturbedAdmission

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

open private same_native_jet_from_the_unweighted_value from
  KnotHolonomy.ProofExecution20261113.OriginalThePhysicalPlacementOfEveryNormalizedVariationUsesTheSameOriginalConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalDifferenceChoosesActualSolutionsAndSmoothCoreRepresentatives

universe u

private theorem recover_configuration_from_field :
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
  ∀ (x y : S.Configuration) (F : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (S.order - 1)
      (fun _ => 1) x F →
    ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (S.order - 1)
      (fun _ => 1) y F → x = y := by
  intro _K _d _ν _omega S G P _E J _g _A _D μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro hGeom x y F hx hy
  apply Subtype.ext
  apply same_native_jet_from_the_unweighted_value S hGeom (S.order - 1) x y
  unfold ASDDomains.PhysicalRealization at hx hy
  filter_upwards [hx, hy] with q h₁ h₂
  simpa only [one_smul, ASDDomains.zeroJet] using h₁.symm.trans h₂

private theorem representatives_with_joint_witnesses
    {A B C : Type*} [MetricSpace A] (x : A)
    (R : A → B → C → Prop)
    (h : ∀ V ∈ 𝓝 x, ∃ z ∈ V, ∃ b c, R z b c) :
    ∃ (z : ℕ → A) (b : ℕ → B) (c : ℕ → C),
      Tendsto z atTop (𝓝 x) ∧ ∀ i, R (z i) (b i) (c i) := by
  classical
  let D : Set A := {z | ∃ b c, R z b c}
  have hx : x ∈ closure D := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨z, hz, hb⟩ := h V hV
    exact ⟨z, hz, hb⟩
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  have hall : ∀ i, ∃ b c, R (z i) b c := hz
  choose b c hc using hall
  exact ⟨z, b, c, hlim, hc⟩

theorem the_same_physical_difference_chooses_actual_solutions_and_smooth_core_representatives :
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
    let Phys := fun x : Ah =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x)
    let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
            (fun _ => 1) (enc p k v) field
    let Phys0 := fun x : S.Configuration =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    0 < ν → S.BoundaryIsFlat →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    ∀ (β : Tensor 1) (incl : Ah → S.Configuration),
    Continuous incl → Function.Injective incl →
    (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      Phys0 (incl x) (fun q => β q + φ q • b q)) →
    (∀ (s : S.Solution) (x : Ah), s.val = incl x →
    ∀ V ∈ 𝓝 x, ∃ z ∈ V, S.Equivalent s.val (incl z) ∧
      ∃ F : Tensor 1,
        let Y : Tensor 1 := fun q => S.weight q • F q
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
        PhysOne 1 m z F ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
        Phys z Y ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
          (fun _ => 1) (incl z) (fun q => β q + Y q) ∧
        ∃ core : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m,
          core.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m core = z.val) →
    ∀ (s : S.Solution) (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      Phys0 s.val (fun q => β q + φ q • b q) →
      s.val = incl x ∧
      (∀ (x' : Ah) (b' : Tensor 1), PhysOne 1 m x' b' →
        Phys0 s.val (fun q => β q + φ q • b' q) → x' = x) ∧
      ∃ (z : ℕ → Ah) (a : ℕ → S.Solution) (F : ℕ → Tensor 1)
        (core : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m),
        Tendsto z atTop (𝓝 x) ∧
        Tendsto (fun i => (a i).val) atTop (𝓝 s.val) ∧
        ∀ i, (a i).val = incl (z i) ∧ S.Equivalent s.val (a i).val ∧
          let Y : Tensor 1 := fun q => φ q • F i q
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (F i) ∧
          PhysOne 1 m (z i) (F i) ∧
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
          Phys (z i) Y ∧
          Phys0 (a i).val (fun q => β q + Y q) ∧
          (core i).val.val = F i ∧
          ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m (core i) = (z i).val := by
  classical
  intro _K _d ν _omega S G P E J g _A _D μ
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
  intro Aref Dref Tensor _Jet _Native _X _hX _enc m Ah φ Phys PhysOne Phys0
    _Tan _TanMap hn hFlat hTan β incl hCont hInj hPlace hOrbit s x b hb hs
  have recover (y : Ah) (v : Tensor 1) (hv : PhysOne 1 m y v)
      (h : Phys0 s.val (fun q => β q + φ q • v q)) : s.val = incl y :=
    recover_configuration_from_field S hGeom s.val (incl y)
      (fun q => β q + φ q • v q) h (hPlace y v hv)
  have hx := recover x b hb hs
  refine ⟨hx, ?_, ?_⟩
  · intro y v hv h
    exact hInj ((recover y v hv h).symm.trans hx)
  have hsol :=
    OriginalASDOriginalWeakWitnessGivesItsUnperturbedAdmission.the_same_original_weak_witness_supplies_the_full_unperturbed_admission
      S hn hGeom hFlat hTan ⟨s⟩
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m
  let R (y : Ah) (v : Tensor 1) (c : Core) : Prop :=
    S.Equivalent s.val (incl y) ∧
    let Y : Tensor 1 := fun q => φ q • v q
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v ∧
    PhysOne 1 m y v ∧
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
    Phys y Y ∧ Phys0 (incl y) (fun q => β q + Y q) ∧
    c.val.val = v ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m c = y.val
  have hnear : ∀ V ∈ 𝓝 x, ∃ y ∈ V, ∃ v c, R y v c := by
    intro V hV
    obtain ⟨y, hy, heq, v, hv, h1, hw, hp, h0, c, hc, hj⟩ := hOrbit s x hx V hV
    exact ⟨y, hy, v, c, heq, hv, h1, hw, hp, h0, hc, hj⟩
  obtain ⟨z, F, core, hz, hr⟩ := representatives_with_joint_witnesses x R hnear
  let a : ℕ → S.Solution := fun i =>
    ⟨incl (z i), (hsol.invariant s.val (incl (z i)) (hr i).1).mp s.property⟩
  refine ⟨z, a, F, core, hz, ?_, fun i => ⟨rfl, hr i⟩⟩
  rw [hx]
  exact (hCont.tendsto x).comp hz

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
    let Phys := fun x : Ah =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x)
    let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
            (fun _ => 1) (enc p k v) field
    let Phys0 := fun x : S.Configuration =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    0 < ν → S.BoundaryIsFlat →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    ∀ (β : Tensor 1) (incl : Ah → S.Configuration),
    Continuous incl → Function.Injective incl →
    (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      Phys0 (incl x) (fun q => β q + φ q • b q)) →
    (∀ (s : S.Solution) (x : Ah), s.val = incl x →
    ∀ V ∈ 𝓝 x, ∃ z ∈ V, S.Equivalent s.val (incl z) ∧
      ∃ F : Tensor 1,
        let Y : Tensor 1 := fun q => S.weight q • F q
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
        PhysOne 1 m z F ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
        Phys z Y ∧
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
          (fun _ => 1) (incl z) (fun q => β q + Y q) ∧
        ∃ core : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m,
          core.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m core = z.val) →
    ∀ (s : S.Solution) (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      Phys0 s.val (fun q => β q + φ q • b q) →
      s.val = incl x ∧
      (∀ (x' : Ah) (b' : Tensor 1), PhysOne 1 m x' b' →
        Phys0 s.val (fun q => β q + φ q • b' q) → x' = x) ∧
      ∃ (z : ℕ → Ah) (a : ℕ → S.Solution) (F : ℕ → Tensor 1)
        (core : ℕ → ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m),
        Tendsto z atTop (𝓝 x) ∧
        Tendsto (fun i => (a i).val) atTop (𝓝 s.val) ∧
        ∀ i, (a i).val = incl (z i) ∧ S.Equivalent s.val (a i).val ∧
          let Y : Tensor 1 := fun q => φ q • F i q
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (F i) ∧
          PhysOne 1 m (z i) (F i) ∧
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
          Phys (z i) Y ∧
          Phys0 (a i).val (fun q => β q + Y q) ∧
          (core i).val.val = F i ∧
          ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m (core i) = (z i).val := the_same_physical_difference_chooses_actual_solutions_and_smooth_core_representatives.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalDifferenceChoosesActualSolutionsAndSmoothCoreRepresentatives
