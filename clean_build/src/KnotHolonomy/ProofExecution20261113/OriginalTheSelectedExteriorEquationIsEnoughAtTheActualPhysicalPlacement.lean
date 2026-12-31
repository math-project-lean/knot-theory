import KnotHolonomy.ProofExecution20261113.OriginalTheSingleLowEquationReturnsASmoothCoreInThatVeryOrbit
import KnotHolonomy.ProofExecution20261113.OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference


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
open OriginalTheSingleLowEquationReturnsASmoothCoreInThatVeryOrbit
open OriginalAllHigherNativeJetsHaveTheSameActualPhysicalRepresentative
open OriginalTheActualGaugeLeavesOnlyOneExteriorEquationForTheLowReference

open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSelectedExteriorEquationIsEnoughAtTheActualPhysicalPlacement

universe u

theorem the_selected_exterior_equation_is_enough_at_the_actual_physical_placement :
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
    let m := S.order;
      let U := X 0 (m+1)
      let Ah := X 1 m
      let φ := S.weight
      let Phys := fun x : Ah =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x);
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
    ∀ (loc : Ah → S.Configuration),
    ∀ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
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
      (∀ x ξ, S.Equivalent (loc x) (loc (act (x, ξ)))) →
      ∀ Yall : (k : ℕ) → Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
        (∀ k, (Yall k : Set _) = ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1)) →
      ∀ a : Tensor 1,
        (∀ k : ℕ, m ≤ k → ∃ β : X 1 k,
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k
            (fun _ => 1) (enc 1 k β) a) →
      ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint
            (ASDAdjoint.addToConnection S.bundle S.reference.val.val a)),
        let γg : X 1 m →L[ℝ] X 0 (m-1) := Λ.ker.subtypeL.comp gauge
        let Tr := originalScalarMetricTrace S.bundle S.metricData.metric
        (∀ (x : X 1 m) (v : Tensor 1)
            (hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 m S.weight (enc 1 m x) v →
          (fun q : P => (γg x).val 0 q) =ᵐ[S.measure]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
              ASDDomains.coefficientBasis (fun _ => 1)
              (fun q => (S.weight q)⁻¹ • Tr
                (AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric DA.val v hv) q) 0) →
    ∀ Yref : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Yref : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field;
    (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
        (fun _ => 1) (loc x) (fun q => a q + φ q • b q)) →
    ∃ β : X 1 m, PhysOne 1 m β a ∧
    ∃ Pm : X 1 m →L[ℝ] Yref,
    ∃ C : X 1 m →L[ℝ] X 1 m →L[ℝ] (Yall m),
    ∃ M : X 1 m →L[ℝ] X 1 m,
      let val (p : ℕ) (R : Tensor p) (q : P) : NativeCoordinate p :=
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (R q);
      let sd := fun (R : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (R z)) q).toContinuousMultilinearMap;
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight 0 (X 1 m) Yref Pm ∧
      Dense {z : X 1 m | ∃ y : Yref, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight 0} ∧
      (∀ (x y : X 1 m) (a₁ b : Tensor 1),
        PhysOne 1 m x a₁ → PhysOne 1 m y b →
        ∃ c d₂ : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a₁ q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d₂ q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d₂ q ![v,w] - d₂ q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d₂ = 0 ∧
          ∀ᵐ q ∂S.measure,
            (WithLp.ofLp (C x y).val).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y).val).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y).val).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y).val).2 0 q = val 2 (sd d₂) q) ∧
      ∀ (x : Ah) (O : Set (U × ℝ)), O ∈ 𝓝 0 →
        ∃ ξ ∈ O, S.Equivalent (loc x) (loc (act (x, ξ))) ∧
          let z := act (x, ξ)
          let hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 4) hm
          ∃ xlow : SX, xlow.val = actualOriginalJetRestriction S 1 1 m hm1 z.val ∧
          ∃ b : Tensor 1, PhysOne 1 m z b ∧
          ((show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (Pm z).val).2 0) +
            (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C β z).val).2 0) +
            (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C (M z) z).val).2 0) = 0 →
              ∃ F : Tensor 1,
                let Y : Tensor 1 := fun q => S.weight q • F q
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
                PhysOne 1 m z F ∧
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
                Phys z Y ∧
                ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
                  (fun _ => 1) (loc z) (fun q => a q + Y q) ∧
                ∃ core : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m,
                  core.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m core = z.val) := by
  intro _K _d _ν _omega S G P E J g _A _D μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro hν hGeom _Tan hFrames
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
  intro _Aref _Dref Tensor _Jet _Native _X _hX enc m _U _Ah _φ _Phys hφ cR bracket hbracket
    q₀ hm isR hRegular endRegion rTime hOpen hRegion hR SX TY hSX hTY Pref hPref
    IY targetFrame hRead
    _V Λ hΛ loc Ehigh dA gauge hcomp H hH _act hequiv Yall hYall a ha
    DA γg _Tr hGauge Yref hYref PhysOne hPlace
  obtain ⟨β, hβ⟩ := ha m le_rfl
  obtain ⟨Pm, C, M, hRealizes, hdense, hCM, hTransfer⟩ :=
    the_actual_gauge_leaves_only_one_exterior_equation_for_the_low_reference
      S hGeom q₀ isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hRead
      SX Pref hPref hm Yref hYref (Yall m) (hYall m)
  refine ⟨β, hβ, Pm, C, M, ?_⟩
  intro _val _sd
  refine ⟨hRealizes, hdense, hCM, ?_⟩
  intro x O hO
  obtain ⟨ξ, hξ, heq, hChosen⟩ :=
    the_single_low_equation_returns_a_smooth_core_in_that_very_orbit
      S hν hGeom hFrames hφ cR bracket hbracket q₀ hm
      isR hRegular endRegion rTime hOpen hRegion hR SX TY hSX hTY Pref hPref
      IY targetFrame hRead Λ hΛ loc Ehigh dA gauge hcomp H hH hequiv Yall hYall x O hO
  refine ⟨ξ, hξ, heq, ?_⟩
  intro z _hm1
  obtain ⟨xlow, hLow, hConclusion⟩ := hChosen
  obtain ⟨b, _, _, _, hPhys⟩ :=
    all_higher_native_jets_have_the_same_actual_physical_representative
      S hGeom (fun q => (hFrames q).1) (fun q => (hFrames q).2.2.2) q₀ m hm z
  have hb : PhysOne 1 m z b := hPhys m (enc 1 m z) rfl
  refine ⟨xlow, hLow, b, hb, ?_⟩
  intro hExterior
  obtain ⟨c₀, d₀, hc, hd, hRows⟩ :=
    hTransfer β γg a DA hβ hGauge z xlow hLow hExterior b hb
  obtain ⟨F, hF, hOne, _, hCore⟩ := hConclusion a b ha hb c₀ d₀ hc hd hRows
  refine ⟨F, ?_⟩
  intro Y
  have hSmooth : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y := by
    have hWeight : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hRegular.1.1
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J Y).mpr
    intro W hW Z hZ q hq
    have hLoc := ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations
      E J F).mp hF) W hW Z hZ q hq
    have hAt := hLoc.contMDiffAt (hW.mem_nhds hq)
    exact ((hWeight q).smul_section hAt).contMDiffWithinAt
  refine ⟨hF, hOne, hSmooth, ?_, hPlace z F hOne, (hCore m z rfl).2⟩
  let read := fun (T : Tensor 1) (q : P) =>
    CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) T q
  change (fun q => read F q) =ᵐ[μ] (fun q => (1 : ℝ) • z.val 0 q) at hOne
  have hY : (fun q => read Y q) =ᵐ[μ] (fun q => S.weight q • z.val 0 q) := by
    filter_upwards [hOne] with q hq
    rw [one_smul] at hq
    rw [← hq]
    apply WithLp.ofLp_injective 2
    funext index
    simp only [read, Y, CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, _root_.smul_apply,
      one_mul, CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    congr 1
    funext i
    ring
  exact hY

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
    let m := S.order;
      let U := X 0 (m+1)
      let Ah := X 1 m
      let φ := S.weight
      let Phys := fun x : Ah =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x);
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
    ∀ (loc : Ah → S.Configuration),
    ∀ (Ehigh : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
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
      (∀ x ξ, S.Equivalent (loc x) (loc (act (x, ξ)))) →
      ∀ Yall : (k : ℕ) → Submodule ℝ (ASDLinearization.TargetSpace μ (k + 1)),
        (∀ k, (Yall k : Set _) = ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1)) →
      ∀ a : Tensor 1,
        (∀ k : ℕ, m ≤ k → ∃ β : X 1 k,
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k
            (fun _ => 1) (enc 1 k β) a) →
      ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint
            (ASDAdjoint.addToConnection S.bundle S.reference.val.val a)),
        let γg : X 1 m →L[ℝ] X 0 (m-1) := Λ.ker.subtypeL.comp gauge
        let Tr := originalScalarMetricTrace S.bundle S.metricData.metric
        (∀ (x : X 1 m) (v : Tensor 1)
            (hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v),
          ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 m S.weight (enc 1 m x) v →
          (fun q : P => (γg x).val 0 q) =ᵐ[S.measure]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
              ASDDomains.coefficientBasis (fun _ => 1)
              (fun q => (S.weight q)⁻¹ • Tr
                (AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric DA.val v hv) q) 0) →
    ∀ Yref : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
      (Yref : Set (ASDLinearization.TargetSpace S.measure m)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m →
      let PhysOne := fun p k (v : X p k) (field : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
              (fun _ => 1) (enc p k v) field;
    (∀ (x : Ah) (b : Tensor 1), PhysOne 1 m x b →
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
        (fun _ => 1) (loc x) (fun q => a q + φ q • b q)) →
    ∃ β : X 1 m, PhysOne 1 m β a ∧
    ∃ Pm : X 1 m →L[ℝ] Yref,
    ∃ C : X 1 m →L[ℝ] X 1 m →L[ℝ] (Yall m),
    ∃ M : X 1 m →L[ℝ] X 1 m,
      let val (p : ℕ) (R : Tensor p) (q : P) : NativeCoordinate p :=
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (R q);
      let sd := fun (R : Tensor 2) (q : P) =>
        (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
          (fun z => antisymmetricPart (R z)) q).toContinuousMultilinearMap;
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m S.weight 0 (X 1 m) Yref Pm ∧
      Dense {z : X 1 m | ∃ y : Yref, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m S.weight 0} ∧
      (∀ (x y : X 1 m) (a₁ b : Tensor 1),
        PhysOne 1 m x a₁ → PhysOne 1 m y b →
        ∃ c d₂ : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (S.bundle.Fiber q)
              (a₁ q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d₂ q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d₂ q ![v,w] - d₂ q ![w,v] =
                (2 * S.weight q) • originalAdjointCommutator (S.bundle.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d₂ = 0 ∧
          ∀ᵐ q ∂S.measure,
            (WithLp.ofLp (C x y).val).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y).val).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y).val).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y).val).2 0 q = val 2 (sd d₂) q) ∧
      ∀ (x : Ah) (O : Set (U × ℝ)), O ∈ 𝓝 0 →
        ∃ ξ ∈ O, S.Equivalent (loc x) (loc (act (x, ξ))) ∧
          let z := act (x, ξ)
          let hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 4) hm
          ∃ xlow : SX, xlow.val = actualOriginalJetRestriction S 1 1 m hm1 z.val ∧
          ∃ b : Tensor 1, PhysOne 1 m z b ∧
          ((show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (Pm z).val).2 0) +
            (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C β z).val).2 0) +
            (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C (M z) z).val).2 0) = 0 →
              ∃ F : Tensor 1,
                let Y : Tensor 1 := fun q => S.weight q • F q
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel F ∧
                PhysOne 1 m z F ∧
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Y ∧
                Phys z Y ∧
                ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
                  (fun _ => 1) (loc z) (fun q => a q + Y q) ∧
                ∃ core : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m,
                  core.val.val = F ∧ ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m core = z.val) := the_selected_exterior_equation_is_enough_at_the_actual_physical_placement.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSelectedExteriorEquationIsEnoughAtTheActualPhysicalPlacement
