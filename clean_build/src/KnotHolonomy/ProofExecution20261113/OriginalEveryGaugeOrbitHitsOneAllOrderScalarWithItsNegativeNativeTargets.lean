import KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeBracketIsCompactAtEachBackground
import KnotHolonomy.ProofExecution20261113.OriginalAnEquivalentActualRepresentativeHasTheSameScalarRowAtEveryOrder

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
open KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeBracketIsCompactAtEachBackground
open KnotHolonomy.ProofExecution20261113.OriginalAnEquivalentActualRepresentativeHasTheSameScalarRowAtEveryOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryGaugeOrbitHitsOneAllOrderScalarWithItsNegativeNativeTargets

universe u

/-- Replacing the scalar coordinate is continuous for the product topology
on the two native rows.  The two approximations need not be synchronized. -/
private theorem replace_scalar_in_closure
    {B C : Type*} [TopologicalSpace B] [TopologicalSpace C]
    (s : Set B) (t : Set (WithLp 2 (B × C)))
    (hcore : ∀ b ∈ s, ∀ y ∈ t, WithLp.toLp 2 (b, (WithLp.ofLp y).2) ∈ t)
    (x : B) (hx : x ∈ closure s)
    (v : WithLp 2 (B × C)) (hv : v ∈ closure t) :
    WithLp.toLp 2 (x, (WithLp.ofLp v).2) ∈ closure t := by
  let f : B × WithLp 2 (B × C) → WithLp 2 (B × C) :=
    fun z => WithLp.toLp 2 (z.1, (WithLp.ofLp z.2).2)
  have hf : Continuous f := by
    have hsnd : Continuous (fun z : B × WithLp 2 (B × C) =>
        (WithLp.ofLp z.2).2) :=
      continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 B C).comp continuous_snd)
    exact (WithLp.prod_continuous_toLp 2 B C).comp (continuous_fst.prodMk hsnd)
  have hmap : MapsTo f (s ×ˢ t) t := by
    intro z hz
    exact hcore z.1 hz.1 z.2 hz.2
  have hpair : (x, v) ∈ closure (s ×ˢ t) := by
    rw [closure_prod_eq]
    exact ⟨hx, hv⟩
  exact hmap.closure hf hpair

/-- The two-form and its Hodge equation are kept from the target core
witness.  No extra smooth representative is required for that component. -/
private theorem replace_native_scalar :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  ∀ (k : ℕ) (x : ASDDomains.JetSpace μ 0 k),
    x ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D 0 k →
  ∀ y : ASDLinearization.TargetSpace μ (k + 1),
    y ∈ ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1) →
    (WithLp.toLp 2 (x, (WithLp.ofLp y).2) :
      ASDLinearization.TargetSpace μ (k + 1)) ∈
        ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1) := by
  intro K d ν omega S E J g A D μ k x hx y hy
  let scalarJet := ASDDomains.jetMap E J S.atlas g μ A.val.val D 0 k
  let targetCore := ASDLinearization.TargetCoreSet E J S.atlas g μ A D (k + 1)
  refine replace_scalar_in_closure (Set.range scalarJet) targetCore ?_ x hx y hy
  rintro z ⟨b, rfl⟩ v ⟨_b₀, b₂, F, rfl, hF⟩
  exact ⟨b, b₂, F, rfl, hF⟩

/-- Use the zero of the given target submodule only after passing to
the closure.  This gives the negative scalar jet in every presentation
of that exact carrier. -/
private theorem negative_native_target :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  ∀ (k : ℕ) (W : Submodule ℝ (ASDDomains.JetSpace μ 0 k)),
    (W : Set _) = ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D 0 k →
  ∀ (w : W) (Y : Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1))),
    (Y : Set _) = ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1) →
    (WithLp.toLp 2 (-w.val, 0) : ASDLinearization.TargetSpace μ (k + 1)) ∈ Y := by
  intro K d ν omega S E J g A D μ k W hW w Y hY
  have hx : -w.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D 0 k := by
    rw [← hW]
    exact W.neg_mem w.property
  have hy : (0 : ASDLinearization.TargetSpace μ (k + 1)) ∈
      ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1) := by
    rw [← hY]
    exact Y.zero_mem
  change (WithLp.toLp 2 (-w.val, 0) : ASDLinearization.TargetSpace μ (k + 1)) ∈ (Y : Set _)
  rw [hY]
  exact replace_native_scalar S k (-w.val) hx 0 hy

theorem every_gauge_orbit_hits_one_all_order_scalar_with_its_negative_native_targets :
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
      ∀ x : Ah, IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) ∧
        ∀ O : Set (U × ℝ), O ∈ 𝓝 0 →
          ∃ ξ ∈ O, S.Equivalent (incl x) (incl (act (x, ξ))) ∧
            ∀ k : ℕ, ∃ w : X 0 k, w.val 0 = (gauge (act (x, ξ))).val.val 0 ∧
              ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
                (Y : Set _) = ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1) →
                (WithLp.toLp 2 (-w.val, 0) : ASDLinearization.TargetSpace μ (k + 1)) ∈ Y := by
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
  intro Aref Dref ad Tensor Jet Native Core coreJet X hX enc m U Ah φ Phys hφ cR bracket hbracket
    q₀ hm isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead
    V Λ hΛ incl Ehigh dA gauge hcomp H hH act hequiv x
  have hcompact : IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) :=
    the_actual_physical_gauge_bracket_is_compact_at_each_background
      S hν hGeom hFrames X hX S.order hφ cR bracket hbracket q₀ hm
      isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead x
  refine ⟨hcompact, ?_⟩
  intro O hO
  obtain ⟨ξ, hξ, hEq, hrows⟩ :=
    an_equivalent_actual_representative_has_the_same_scalar_row_at_every_order
      S hν hGeom hFrames X hX Λ hΛ incl Ehigh dA gauge hcomp bracket H hH
      hequiv x hcompact O hO
  refine ⟨ξ, hξ, hEq, ?_⟩
  intro k
  obtain ⟨w, hw⟩ := hrows k
  exact ⟨w, hw, negative_native_target S k (X 0 k) (hX 0 k) w⟩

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
      ∀ x : Ah, IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) ∧
        ∀ O : Set (U × ℝ), O ∈ 𝓝 0 →
          ∃ ξ ∈ O, S.Equivalent (incl x) (incl (act (x, ξ))) ∧
            ∀ k : ℕ, ∃ w : X 0 k, w.val 0 = (gauge (act (x, ξ))).val.val 0 ∧
              ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
                (Y : Set _) = ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1) →
                (WithLp.toLp 2 (-w.val, 0) : ASDLinearization.TargetSpace μ (k + 1)) ∈ Y := every_gauge_orbit_hits_one_all_order_scalar_with_its_negative_native_targets.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryGaugeOrbitHitsOneAllOrderScalarWithItsNegativeNativeTargets
