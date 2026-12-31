import KnotHolonomy.ProofExecution20261113.OriginalOneEquivalentGaugeAndOneLowEquationGiveTheEntireReferenceTower
import KnotHolonomy.ProofExecution20261113.OriginalTheWholeTowerIsOneActualSmoothPhysicalCoreAtEveryOrder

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
open OriginalOneEquivalentGaugeAndOneLowEquationGiveTheEntireReferenceTower
open OriginalTheWholeTowerIsOneActualSmoothPhysicalCoreAtEveryOrder

open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSingleLowEquationReturnsASmoothCoreInThatVeryOrbit

universe u

theorem the_single_low_equation_returns_a_smooth_core_in_that_very_orbit :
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
  let Tan := TangentSpace (𝓡 4) (M := P)
  ActualSourceFrameReads S →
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
      P → ∀ hm : 4 ≤ m,
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P) (rTime : Bool → P → ℝ),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
        1 < z.2.val → rTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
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
          let z := act (x, ξ)
          let r : Lp (NativeCoordinate 0) 2 S.measure := (gauge z).val.val 0
          let PhysOne := fun p k (v : X p k) (a : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) a
          let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
            CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric q ASDDomains.coefficientBasis (T q);
          let sd := fun (T : Tensor 2) (q : P) =>
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
              (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
          let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
          let hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 4) hm
          ∃ xlow : SX, xlow.val = actualOriginalJetRestriction S 1 1 m hm1 z.val ∧
          ∀ a b : Tensor 1,
            (∀ k : ℕ, m ≤ k → ∃ β : X 1 k, PhysOne 1 k β a) →
            PhysOne 1 m z b →
            ∀ c₀ d₀ : Tensor 2,
              let low := Pref xlow
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                c₀ q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
                  (a q ![v]) (b q ![w])) →
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                  d₀ q ![v,w] - d₀ q ![w,v] =
                    (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) →
              (∀ᵐ q ∂S.measure,
                (WithLp.ofLp low.val).1 0 q = -r q - val 0 (-Tr c₀) q ∧
                (WithLp.ofLp low.val).2 0 q =
                  -(val 2 (sd c₀) q + (1 / 2 : ℝ) • val 2 (sd d₀) q)) →
              ∃ F : Tensor 1,
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
                PhysOne 1 m z F ∧
                (∀ l : ℕ, m ≤ l → ∀ hl : 1 ≤ l,
                  ∃ w : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 l,
                    w.val 0 = z.val 0 ∧
                    xlow.val = actualOriginalJetRestriction S 1 1 l hl w.val ∧
                    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 l
                      (fun _ => 1) w F) ∧
                ∀ k : ℕ, ∀ y : X 1 k, y.val 0 = z.val 0 →
                  let row := fun j : ℕ =>
                    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
                      ASDDomains.coefficientBasis (fun _ => 1) F j
                  (∀ i : Fin (k + 1), (⇑(y.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
                  ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 k,
                    b.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b = y.val := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro hν hGeom Tan hFrames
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
    q₀ hm isR hRegular endRegion rTime hOpen hRegion hR SX TY hSX hTY Pref hPref
    IY targetFrame hRead
    V Λ hΛ incl Ehigh dA gauge hcomp H hH act hequiv Yall hYall x O hO
  obtain ⟨ξ, hξ, heq, hChosen⟩ :=
    one_equivalent_gauge_and_one_low_equation_give_the_entire_reference_tower
      S hν hGeom hFrames hφ cR bracket hbracket q₀ hm
      isR hRegular endRegion rTime hOpen hRegion hR SX TY hSX hTY Pref hPref
      IY targetFrame hRead Λ hΛ incl Ehigh dA gauge hcomp H hH hequiv Yall hYall x O hO
  refine ⟨ξ, hξ, heq, ?_⟩
  intro z r PhysOne val sd Tr hm1
  obtain ⟨xlow, hLow, hConclusion⟩ := hChosen
  refine ⟨xlow, hLow, ?_⟩
  intro a b ha hb c₀ d₀ low hc hd hRows
  have hTower := hConclusion a b ha hb c₀ d₀ hc hd hRows
  have hSlots : ∀ k : ℕ, m ≤ k →
      ∃ w : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 k, w.val 0 = z.val 0 := by
    intro k hmk
    obtain ⟨w, hw, _⟩ := hTower k hmk (hm1.trans hmk)
    exact ⟨w, hw⟩
  obtain ⟨F, _, hSmooth, hPhys, hCore⟩ :=
    the_whole_tower_is_one_actual_smooth_physical_core_at_every_order
      S hν hGeom hFrames q₀ m hm z hSlots
  refine ⟨F, hSmooth, hPhys m (enc 1 m z) rfl, ?_, hCore⟩
  intro l hml hl
  obtain ⟨w, hw, hRestriction⟩ := hTower l hml hl
  exact ⟨w, hw, hRestriction, hPhys l w hw⟩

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
  let Tan := TangentSpace (𝓡 4) (M := P)
  ActualSourceFrameReads S →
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
      P → ∀ hm : 4 ≤ m,
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P) (rTime : Bool → P → ℝ),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := d) e z ∉ Set.range (Completion.surfaceMap d)),
        1 < z.2.val → rTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure 1))
      (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (_hSX : (SX : Set (ASDLinearization.SourceSpace S.measure 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (_hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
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
          let z := act (x, ξ)
          let r : Lp (NativeCoordinate 0) 2 S.measure := (gauge z).val.val 0
          let PhysOne := fun p k (v : X p k) (a : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) a
          let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
            CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric q ASDDomains.coefficientBasis (T q);
          let sd := fun (T : Tensor 2) (q : P) =>
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
              (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
          let Tr := originalScalarMetricTrace S.bundle S.metricData.metric;
          let hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 4) hm
          ∃ xlow : SX, xlow.val = actualOriginalJetRestriction S 1 1 m hm1 z.val ∧
          ∀ a b : Tensor 1,
            (∀ k : ℕ, m ≤ k → ∃ β : X 1 k, PhysOne 1 k β a) →
            PhysOne 1 m z b →
            ∀ c₀ d₀ : Tensor 2,
              let low := Pref xlow
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                c₀ q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
                  (a q ![v]) (b q ![w])) →
              (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
                  d₀ q ![v,w] - d₀ q ![w,v] =
                    (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                      (b q ![v]) (b q ![w])) →
              (∀ᵐ q ∂S.measure,
                (WithLp.ofLp low.val).1 0 q = -r q - val 0 (-Tr c₀) q ∧
                (WithLp.ofLp low.val).2 0 q =
                  -(val 2 (sd c₀) q + (1 / 2 : ℝ) • val 2 (sd d₀) q)) →
              ∃ F : Tensor 1,
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
                PhysOne 1 m z F ∧
                (∀ l : ℕ, m ≤ l → ∀ hl : 1 ≤ l,
                  ∃ w : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 l,
                    w.val 0 = z.val 0 ∧
                    xlow.val = actualOriginalJetRestriction S 1 1 l hl w.val ∧
                    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 l
                      (fun _ => 1) w F) ∧
                ∀ k : ℕ, ∀ y : X 1 k, y.val 0 = z.val 0 →
                  let row := fun j : ℕ =>
                    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
                      ASDDomains.coefficientBasis (fun _ => 1) F j
                  (∀ i : Fin (k + 1), (⇑(y.val i) =ᵐ[μ] row i.val) ∧ MemLp (row i.val) 2 μ) ∧
                  ∃ b : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 k,
                    b.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 k b = y.val := the_single_low_equation_returns_a_smooth_core_in_that_very_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSingleLowEquationReturnsASmoothCoreInThatVeryOrbit
