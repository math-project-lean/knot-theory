import KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders
import KnotHolonomy.ProofExecution20261113.OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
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
open private smooth_zeroth_product from KnotHolonomy.ProofExecution20261113.OriginalOneCutoffOfEachCoreHasTheSameZerothRowAtAllOrders

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugeBracketHasExactlyTheLowerSlotsOfThatCore

universe u

/-- Compute the physical representative directly from the smooth core.
The physical tensor is scaled after reading the raw jet, so no derivative
of the scaling function is involved in this identification. -/
private theorem scaled_core_realization
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (p h : ℕ) (χ : ASDGeometry.Complement G → ℝ)
    (z : ASDDomains.Sobolev E J atlas g μ A D p h)
    (a : ASDDomains.OrbifoldCore E J atlas g μ A D p h)
    (ha : z.val = ASDDomains.jetMap E J atlas g μ A D p h a) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
    ASDDomains.PhysicalRealization E J atlas g μ A D p h χ z
      (fun q => χ q • a.val.val q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let P := ASDGeometry.Complement G
  let F := ASDAdjoint.AdjointModel
  let B := ASDDomains.coefficientBasis
  let Tan := TangentSpace (𝓡 4) (M := P)
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let T := ASDAdjoint.CovariantTensor E p
  let W (Y : T) := CovariantSobolev.weightedJet F g D.val B (fun _ => 1) Y 0
  let R (Y : T) := CovariantWeakSobolev.weightedTensor F g B (fun _ => 1) Y
  let covJet (Y : T) := CovariantSobolev.jetAt F g D.val Y 0
  have hJetZero (Y : T) (q : P) (v : Fin p → Tan q) :
      covJet Y q v = Y q v := by
    change Y q (fun i => FiberBundle.extend (Model 4) (v i) q) = Y q v
    exact congrArg (Y q) (funext fun i => FiberBundle.extend_apply_self _ _)
  have hRead (Y : T) (q : P) : W Y q = R Y q := by
    apply PiLp.ext
    intro i
    simp only [W, R, CovariantSobolev.weightedJet, CovariantWeakSobolev.weightedTensor, one_mul]
    change CovariantSobolev.metricFiberCoefficient F B q
      (covJet Y q (fun j => frame q (i.1 j))) i.2 = _
    rw [hJetZero]
    rfl
  let Y : T := a.val.val
  let scaled : T := fun q => χ q • Y q
  have hCore : ⇑(z.val 0) =ᵐ[μ] W Y := by
    rw [ha]
    exact (a.val.property.2 0).coeFn_toLp
  change R scaled =ᵐ[μ] fun q => χ q • (z.val 0) q
  filter_upwards [hCore] with q hq
  calc
    R scaled q = W scaled q := (hRead scaled q).symm
    _ = χ q • W Y q := smooth_zeroth_product E J g A D p χ Y q
    _ = χ q • (z.val 0) q := congrArg (fun v => χ q • v) hq.symm

/-- Equality of physical representatives gives equality of the completed
jets. Cancellation is pointwise on a full measure set before applying
faithfulness to the two elements of the original domain. -/
private theorem same_physical_tensor
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    {ν : ℕ} {omega : ℝ}
    (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (p h : ℕ) (χ : ASDGeometry.Complement G → ℝ)
    (z : ASDDomains.Sobolev E J atlas g μ A D p h)
    (w : ASDDomains.Sobolev E J atlas g μ A D p h)
    (Y : ASDAdjoint.CovariantTensor E p)
    (hfaith : ASDDomains.ZeroJetFaithfulGoal E J atlas g μ A D p h)
    (hχ : ∀ q, 0 < χ q)
    (hz : ASDDomains.PhysicalRealization E J atlas g μ A D p h χ z Y)
    (hw : ASDDomains.PhysicalRealization E J atlas g μ A D p h χ w Y) :
    z = w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  let F := ASDAdjoint.AdjointModel
  let B := ASDDomains.coefficientBasis
  let R := CovariantWeakSobolev.weightedTensor F g B (fun _ => 1) Y
  have hleft : R =ᵐ[μ] fun q => χ q • (z.val 0) q := hz
  have hright : R =ᵐ[μ] fun q => χ q • (w.val 0) q := hw
  have hzero : z.val 0 = w.val 0 := by
    apply Lp.ext
    filter_upwards [hleft, hright] with q hq hq'
    apply smul_right_injective _ (ne_of_gt (hχ q))
    exact hq.symm.trans hq'
  have hinj : Function.Injective
      (ASDDomains.zeroJet E J atlas g μ A D p h) := hfaith
  apply hinj
  exact hzero

theorem the_physical_gauge_bracket_has_exactly_the_lower_slots_of_that_core :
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
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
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
  let ad := F
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩
    ∀ m : ℕ,
      let U := X 0 (m+1)
      let Ah := X 1 m
      let φ := S.weight
      let Phys := fun x : Ah =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x)
      (∀ q : P, 0 < φ q) →
      ∀ (cR : Tensor 0) (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah),
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 (m+1) :=
          ⟨z.1.val, by
            change z.1.val ∈ Native 0 (m+1)
            rw [← hX 0 (m+1)]
            exact z.1.property⟩
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (m+1) φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) →
      ∀ (x : Ah) (a : Core 1 m) (b : Core 1 (m+2)),
        x.val = coreJet 1 m a →
        b.val.val = (fun q => φ q • a.val.val q) →
        ∀ (z : U) (u : Core 0 (m+1)), z.val = coreJet 0 (m+1) u →
        ∀ c : Core 1 (m+1),
          (∀ (q : P) (v : Tan q), c.val.val q ![v] =
            originalAdjointCommutator (E.Fiber q) (u.val.val q 0) (b.val.val q ![v])) →
          ∀ j : Fin (m+1), ⇑((bracket (z, 0) x).val.ofLp j) =ᵐ[μ]
            CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
              (fun _ => 1) c.val.val j.val := by
  classical
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom F _W _Z Tan _FiberMap _TangentMap hFrames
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
  intro Aref Dref ad Tensor Jet Native Core coreJet X hX enc m U Ah φ Phys hφ cR bracket hbracket x a b hx hb z u hz c hc
  let uφ : Tensor 0 := fun q => φ q • u.val.val q
  have hU : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (m+1)
      φ (enc 0 (m+1) z) uφ :=
    scaled_core_realization E J S.atlas g μ Aref Dref 0 (m+1) φ (enc 0 (m+1) z) u hz
  have hA : Phys x b.val.val := by
    rw [hb]
    exact scaled_core_realization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x) a hx
  have hInput : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (m+1)
      φ (enc 0 (m+1) z) (uφ - (0 : ℝ) • cR) := by
    have heq : uφ - (0 : ℝ) • cR = uφ := by
      funext q
      exact (congrArg (fun t => uφ q - t) (zero_smul ℝ (cR q))).trans (sub_zero (uφ q))
    rw [heq]
    exact hU
  obtain ⟨Y, hY, hPoint⟩ := hbracket (z, 0) x uφ b.val.val hInput hA
  -- The background in hc already contains its weight. Only the gauge
  -- factor must be passed through the first argument of the commutator.
  have hScale (q : P) (v : Tan q) : Y q ![v] = φ q • c.val.val q ![v] := by
    rw [hPoint, hc]
    let L := originalAdjointCommutatorFamily (E.Fiber q)
    let A₀ := u.val.val q 0
    let B₀ := b.val.val q ![v]
    change L (φ q • A₀) B₀ = φ q • L A₀ B₀
    exact congrArg (fun f : ASDAdjoint.AdjointFiber (E.Fiber q) →L[ℝ]
      ASDAdjoint.AdjointFiber (E.Fiber q) => f B₀) (L.map_smul (φ q) A₀)
  have hTensor : Y = (fun q => φ q • c.val.val q) := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = ![v 0] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    calc
      Y q v = Y q ![v 0] := congrArg (Y q) hv
      _ = φ q • c.val.val q ![v 0] := hScale q (v 0)
      _ = (φ q • c.val.val q) v := congrArg (φ q • c.val.val q) hv.symm
  -- Restriction uses the very same tensor and lift, and each lower
  -- finite-norm witness comes from the corresponding higher slot.
  let low : Core 1 m :=
    ⟨⟨c.val.val, c.val.property.1, fun j => c.val.property.2 j.castSucc⟩, c.property⟩
  let w := ASDDomains.ofCore E J S.atlas g μ Aref Dref 1 m low
  have hw : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ w Y := by
    rw [hTensor]
    exact scaled_core_realization E J S.atlas g μ Aref Dref 1 m φ w low rfl
  have hAdmission : S.SobolevAdmissionOutput 1 m (fun _ => 1) :=
    OriginalASDFiniteCompactAdjointPartitionGivesSameSobolevAdmission.the_same_original_adjoint_core_equals_the_actual_maximal_weak_domain
      S hν hGeom hFrames 1 m (fun _ => 1)
  have hEq : enc 1 m (bracket (z, 0) x) = w :=
    same_physical_tensor E J S.atlas g μ Aref Dref 1 m φ
      (enc 1 m (bracket (z, 0) x)) w Y hAdmission.faithful hφ hY hw
  have hVal : (bracket (z, 0) x).val = coreJet 1 m low := congrArg Subtype.val hEq
  intro j
  rw [hVal]
  exact (low.val.property.2 j).coeFn_toLp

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
  0 < ν → S.GeometryConditions →
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let Z := Model 4
  let Tan := TangentSpace (𝓡 4) (M := P)
  let FiberMap := F →L[ℝ] F
  let TangentMap := Z →L[ℝ] Z
  (∀ a : P,
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W a).symmL ℝ q)) ∧
    @Measurable P FiberMap (borel P) (borel FiberMap)
      (fun q => ((trivializationAt F W a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt F W q).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan a).symmL ℝ q)) ∧
    @Measurable P TangentMap (borel P) (borel TangentMap)
      (fun q => ((trivializationAt Z Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Z Tan q).symmL ℝ q))) →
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
  let ad := F
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩
    ∀ m : ℕ,
      let U := X 0 (m+1)
      let Ah := X 1 m
      let φ := S.weight
      let Phys := fun x : Ah =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x)
      (∀ q : P, 0 < φ q) →
      ∀ (cR : Tensor 0) (bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah),
      (∀ (z : U × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
        let v : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 (m+1) :=
          ⟨z.1.val, by
            change z.1.val ∈ Native 0 (m+1)
            rw [← hX 0 (m+1)]
            exact z.1.property⟩
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 (m+1) φ v (x - z.2 • cR) →
        Phys a y → ∃ b' : Tensor 1, Phys (bracket z a) b' ∧
          ∀ (q : P) (v' : Tan q), b' q ![v'] =
            originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v'])) →
      ∀ (x : Ah) (a : Core 1 m) (b : Core 1 (m+2)),
        x.val = coreJet 1 m a →
        b.val.val = (fun q => φ q • a.val.val q) →
        ∀ (z : U) (u : Core 0 (m+1)), z.val = coreJet 0 (m+1) u →
        ∀ c : Core 1 (m+1),
          (∀ (q : P) (v : Tan q), c.val.val q ![v] =
            originalAdjointCommutator (E.Fiber q) (u.val.val q 0) (b.val.val q ![v])) →
          ∀ j : Fin (m+1), ⇑((bracket (z, 0) x).val.ofLp j) =ᵐ[μ]
            CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
              (fun _ => 1) c.val.val j.val := the_physical_gauge_bracket_has_exactly_the_lower_slots_of_that_core.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugeBracketHasExactlyTheLowerSlotsOfThatCore
