import KnotHolonomy.ProofExecution20261113.OriginalEveryGaugeOrbitHitsOneAllOrderScalarWithItsNegativeNativeTargets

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
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
open KnotHolonomy.ProofExecution20261113.OriginalEveryGaugeOrbitHitsOneAllOrderScalarWithItsNegativeNativeTargets

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameGaugedRepresentativeUsesOneLowScalarRowInEveryHighRightHandSide

universe u

theorem the_same_gauged_representative_uses_one_low_scalar_row_in_every_high_right_hand_side :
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
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩
    let m := S.order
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
      P → 4 ≤ m →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    let V := X 0 (S.order - 1)
    ∀ Λ : V →L[ℝ] ℝ, (∃ fJ : V, 0 < Λ fJ) →
    ∀ (incl : Ah → S.Configuration)
      (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      gauge.comp dA = Ehigh.toContinuousLinearMap →
    ∀ H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)),
      (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) →
      let act := fun p : Ah × (U × ℝ) =>
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))
        (NormedSpace.exp (H p.2) (p.1, 1)).1
      (∀ x ξ, S.Equivalent (incl x) (incl (act (x, ξ)))) →
      ∀ Yall : (k : ℕ) → Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
        (∀ k, (Yall k : Set _) = ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1)) →
      ∀ (x : Ah) (O : Set (U × ℝ)), O ∈ 𝓝 0 →
        ∃ ξ ∈ O, S.Equivalent (incl x) (incl (act (x, ξ))) ∧
          ∃ w : ∀ k : ℕ, X 0 k,
            (∀ k, (w k).val 0 = (gauge (act (x, ξ))).val.val 0) ∧
            ∃ b : ∀ k : ℕ, Yall k,
              (∀ k, (b k).val = WithLp.toLp 2 (-(w k).val, 0)) ∧
              ∀ (k : ℕ) (u : Yall k),
                let v := b k - u
                (WithLp.ofLp v.val).1 0 =
                  -(show Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ
                    from (gauge (act (x, ξ))).val.val 0) -
                  (show Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ
                    from (WithLp.ofLp u.val).1 0) ∧
                (WithLp.ofLp v.val).2 0 = -(WithLp.ofLp u.val).2 0 := by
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
  intro Aref Dref Tensor Jet Native X hX enc m U Ah φ Phys hφ cR bracket hbracket
    q₀ hm isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead
    V Λ hΛ incl Ehigh dA gauge hcomp H hH act hequiv Yall hYall x O hO
  have horbit :=
    every_gauge_orbit_hits_one_all_order_scalar_with_its_negative_native_targets
      S hν hGeom hFrames X hX hφ cR bracket hbracket q₀ hm
      isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead
      Λ hΛ incl Ehigh dA gauge hcomp H hH hequiv x
  obtain ⟨ξ, hξ, hEq, hrows⟩ := horbit.2 O hO
  let w : ∀ k : ℕ, X 0 k := fun k => Classical.choose (hrows k)
  have hw (k : ℕ) : (w k).val 0 = (gauge (act (x, ξ))).val.val 0 :=
    (Classical.choose_spec (hrows k)).1
  let b : ∀ k : ℕ, Yall k := fun k =>
    ⟨WithLp.toLp 2 (-(w k).val, 0),
      (Classical.choose_spec (hrows k)).2 (Yall k) (hYall k)⟩
  refine ⟨ξ, hξ, hEq, w, hw, b, fun _ => rfl, ?_⟩
  intro k u v
  constructor
  · exact congrArg (fun z : Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ =>
      -z - (show Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ
        from (WithLp.ofLp u.val).1 0)) (hw k)
  · change 0 - (WithLp.ofLp u.val).2 0 = -(WithLp.ofLp u.val).2 0
    exact zero_sub _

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
  let Tensor := ASDAdjoint.CovariantTensor E
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩
    let m := S.order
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
      P → 4 ≤ m →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    let V := X 0 (S.order - 1)
    ∀ Λ : V →L[ℝ] ℝ, (∃ fJ : V, 0 < Λ fJ) →
    ∀ (incl : Ah → S.Configuration)
      (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
      (dA : (U × ℝ) →L[ℝ] Ah) (gauge : Ah →L[ℝ] ↥Λ.ker),
      gauge.comp dA = Ehigh.toContinuousLinearMap →
    ∀ H : (U × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ)),
      (∀ ξ p, H ξ p = (bracket ξ p.1 - p.2 • dA ξ, 0)) →
      let act := fun p : Ah × (U × ℝ) =>
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))))
        (NormedSpace.exp (H p.2) (p.1, 1)).1
      (∀ x ξ, S.Equivalent (incl x) (incl (act (x, ξ)))) →
      ∀ Yall : (k : ℕ) → Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
        (∀ k, (Yall k : Set _) = ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1)) →
      ∀ (x : Ah) (O : Set (U × ℝ)), O ∈ 𝓝 0 →
        ∃ ξ ∈ O, S.Equivalent (incl x) (incl (act (x, ξ))) ∧
          ∃ w : ∀ k : ℕ, X 0 k,
            (∀ k, (w k).val 0 = (gauge (act (x, ξ))).val.val 0) ∧
            ∃ b : ∀ k : ℕ, Yall k,
              (∀ k, (b k).val = WithLp.toLp 2 (-(w k).val, 0)) ∧
              ∀ (k : ℕ) (u : Yall k),
                let v := b k - u
                (WithLp.ofLp v.val).1 0 =
                  -(show Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ
                    from (gauge (act (x, ξ))).val.val 0) -
                  (show Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ
                    from (WithLp.ofLp u.val).1 0) ∧
                (WithLp.ofLp v.val).2 0 = -(WithLp.ofLp u.val).2 0 := the_same_gauged_representative_uses_one_low_scalar_row_in_every_high_right_hand_side.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameGaugedRepresentativeUsesOneLowScalarRowInEveryHighRightHandSide
