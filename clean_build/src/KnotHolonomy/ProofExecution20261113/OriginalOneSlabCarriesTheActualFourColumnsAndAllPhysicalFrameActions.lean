import KnotHolonomy.ProofExecution20261113.OriginalZeroShiftColumnsOnTheActualSlab
import KnotHolonomy.ProofExecution20261113.OriginalOneUnshiftedFrameActsOnEveryPhysicalSample

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalOneEndAndAffineFrameGivesTheActualTwoConnectionLaws
open OriginalOneAffineTensorReadingIsTheVerySameEndColumn
open OriginalEveryPhysicalPerturbationUsesThisSameFrameAndColumn
open OriginalTheSameNativeReferenceReadsEverySectionInOnePhysicalFrame
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
open OriginalEveryShiftedEndColumnHasItsActualRankOneValue
open scoped ENNReal
open OriginalFullWeakCurvatureDeterminesOnePhysicalWindowAtEveryBasePoint (SameFullPhysicalInput)
local notation "E4" => AffineSpace4
open KnotHolonomy.ProofExecution20261113.OriginalZeroShiftColumnsOnTheActualSlab
open KnotHolonomy.ProofExecution20261113.OriginalOneUnshiftedFrameActsOnEveryPhysicalSample

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSlabCarriesTheActualFourColumnsAndAllPhysicalFrameActions

universe u

theorem one_slab_carries_the_actual_four_columns_and_all_physical_frame_actions :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    ∀ hG : S.GeometryConditions, 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen U ∧ ContinuousOn θ U ∧
        (∀ p ∈ U, (θ p).1 = actualCompletedHeight disk p.val) ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let I := 𝓘(ℝ, F)
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let χ₀ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
        let dχ : NativeP S → Model 4 →L[ℝ] F :=
          fun q => mfderiv (𝓡 4) I χ₀ q
        let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
        let I₀ := 𝓘(ℝ, Model 4)
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S x Fraw hG i R sgn g A D₀ →
        ∀ (L Pscale : E4 ≃L[ℝ] E4) (t : ℝ),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          let α := actualAffineCoordinateEquiv c₀ Pscale
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
        let P := NativeP S
        let valid := Sum.elim (fun a : P => (X a).target)
          (fun s => ASDGeometry.uniformizingSource S.completion ν (charts s).chart) i
        let proj := Sum.elim (fun (a : P) (z : E4) => ((X a).symm z).val)
          (fun s => ASDGeometry.uniformizingMap S.completion ν (charts s).chart) i
        let above := fun (z : E4) (q : P) => Sum.elim (fun a : P => (X a).symm z = q)
          (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
        (∀ z ∈ T, α z ∈ valid) →
        (∀ z ∈ T, α z ∈ D ↔ (∃ a, i = .inl a) ∨ ASDGeometry.normalProjection z ≠ 0) →
        ∀ ℓ : ℕ,
          let a := (ℓ : ℝ) - 1
          let b := (ℓ : ℝ) + 2
          (∀ z ∈ T, ∀ p : P, above (α z) p → p ∈ U ∧ actualCompletedHeight disk p.val ∈ Ioo a b) →
          S.BoundaryIsFlat → SameOriginalChartRows S x i R A →
          α '' T ⊆ Ω →
          (∀ z ∈ T, ∀ q : P, above (α z) q →
            ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
              1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
            (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
              F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
          ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
          ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∃ split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
              let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
              let U₁ := Metric.ball (0 : E4) r
              let V := U₁ \ Z
              let W₁ := U₁ ∩ α ⁻¹' D
              let W' := W ∩ (U ∩ θ ⁻¹' (Icc a b ×ˢ univ))
              let m₁ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let π₀ := θ ∘ Q
              let χ := fun z => ((π₀ z).1, σ (π₀ z).2)
              Z = {z : E4 | ASDGeometry.normalProjection z = 0} ∧
              IsOpen V ∧ IsOpen W₁ ∧ V ⊆ W₁ ∧ W₁ ⊆ U₁ ∧
              volume.restrict V = volume.restrict U₁ ∧ volume.restrict W₁ = volume.restrict U₁ ∧
              α '' W₁ ⊆ D ∧
              (∀ z ∈ U₁, ∀ p : P, proj (α z) = p.val → z ∈ W₁ ∧ Q z = p ∧ Q₀ z = p) ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict W₁) S.measure ∧
              Set.EqOn Q Q₀ W₁ ∧ MapsTo Q₀ W₁ U ∧
              (∀ z ∈ W₁, actualCompletedHeight disk (Q₀ z).val ∈ Ioo a b) ∧
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ k i, ContinuousOn (fun z => M z k i) W₁) ∧
                (∀ z ∈ W₁, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                (∀ z ∈ W₁, ∀ j,
                  dQ₀ z (eᵢ j) = t • ∑ k, P₀ k j • d (α z) (eᵢ k) ∧
                  dQ₀ z (eᵢ j) = ∑ k, M z k j • Fₖ (Q₀ z) k) ∧
                MeasurableSet W' ∧ W' ⊆ W ∧ InjOn θ W' ∧ MapsTo Q W₁ W' ∧
                Measurable π₀ ∧ ContinuousOn π₀ W₁ ∧ MapsTo π₀ W₁ (Ioo a b ×ˢ univ) ∧
                Measure.map π₀ (volume.restrict W₁) ≤ C • m₁ ∧
                Measure.map θ (S.measure.restrict W') = m₁.restrict (θ '' W') ∧
                ContDiffOn ℝ ∞ χ W₁ ∧
                (∀ x ∈ W₁, ∀ y ∈ W₁, χ x = χ y ↔ Q x = Q y) ∧
                (∀ z ∈ W₁, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χ (D' : E4 →L[ℝ] F) z) ∧
                (∀ z ∈ W₁, (M z)ᵀ * M z = t ^ 2 • G z) ∧
                (∀ z ∈ W₁, ∀ J : E4 ≃L[ℝ] F,
                  let ψ := J.symm ∘ χ
                  ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                  fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
                  ∀ i, fderiv ℝ ψ z (eᵢ i) = ∑ k, M z k i • J.symm (E k (π₀ z).2)) ∧
                let Idx := P ⊕ Completion.Surface disk
                let triv := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber Bundle₀) a
                let obs := fun i : Idx => Sum.elim
                  (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
                    (triv a).continuousLinearMapAt ℝ ((X a).symm z) (v ((X a).symm z)))
                  (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
                    if h : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart then
                      (charts s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (charts s).chart ⟨z,h⟩)) else 0) i
                let Frame := fun (i : Idx) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
                  ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
                    ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
                      A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
                let Cend := S.boundary e
                let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
                let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
                  Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
                    (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
                let Ptime := fun t : ℝ =>
                  (⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩ : Completion.PositiveTime)
                let col := fun (A : H) (y : ℝ × Y) (k : Fin 4) =>
                  φ (SU2HilbertTrace.toMatrix
                    (actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 A (y.2, Ptime y.1) k))
                let Eb := fun z k => φ (SU2HilbertTrace.toMatrix (b₀ k (θ (Q z))))
                ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                  (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → E4 → Quaternion ℝ),
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W₁ ∧
                  (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) W₁) ∧
                  (∀ z ∈ W₁, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                  (∀ z ∈ W₁, ∀ x j, fderiv ℝ (fun w => frame w x) z (eᵢ j) =
                    frame z x * C₀ j z - C₀ j z * frame z x) ∧
                  (∀ z ∈ W₁, above (α z) (Q₀ z) ∧
                    ∀ A : Bundle₀.Fiber (Q₀ z) ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) (Q₀ z) A →
                      ∀ q s, ASDReference.endCoefficient Bundle₀ e (Q₀ z)
                        (A.symm (op (ρ₄ (frame z q)) (A s))) =
                          op (ρ₄ q) (ASDReference.endCoefficient Bundle₀ e (Q₀ z) s)) ∧
                  ∀ n, ∀ᵐ z ∂volume.restrict W₁, ∀ j,
                    C₀ j z + (∑ k, M z k j • frame z (Eb z k)) = Bc j z ∧
                    C₀ j z + (∑ k, M z k j • frame z (Eb z k + col (B n) (θ (Q z)) k)) =
                      φ (matrixRead (F₀ n j z)) := by
  intro K disk ν omega S
  let _ := S.completion.ambientT2
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ : MeasurableSpace (NativeP S) := borel _
  intro Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro H Phys hG hν e c hc j dEnd U
  obtain ⟨θ, hm, hθ, hU, hcont, hheight, hcharts⟩ :=
    zero_shift_columns_on_the_actual_slab S hG hν e c hc
  refine ⟨θ, hm, hθ, hU, hcont, hheight, ?_⟩
  intro i R charts X ctr c₀ Ω W D ρ haxis hR hρ hpos hW
    Y F I σ E χ₀ dχ Fₖ I₀ eᵢ x Fraw sgn g A D₀ hraw
    L Pscale t ht ht₁ hscale α P₀ G T hT hzero hId hsmooth hpd
    η q₀ q hread heq hq hqmap
    P valid proj above hvalid haxisDomain ℓ a b hband
    hflat hrows hα hend ρ₄ φ hρ₄ hφ F₀ hF B hB
  obtain ⟨C, hC, r, hr, hrT, hrα, split, hrest⟩ :=
    hcharts i R haxis hR hρ hpos hW x Fraw sgn g A D₀ hraw
      L Pscale t ht ht₁ hscale T hT hzero hId hsmooth hpd q₀ q hread heq hq hqmap
      hvalid haxisDomain ℓ hband
  refine ⟨C, hC, r, hr, hrT, hrα, split, ?_⟩
  intro Z U₁ V W₁ W' m₁ Q Q₀ d dQ₀ π₀ χ
  obtain ⟨hsplit, hv, hw, hvw, hwu, hμv, hμw, hD, hlift, hqm, hqq, hqu, htime,
    M, hM, hnorm, hcols, hmW, hWsub, hinj, hmap, hpm, hpc, hpt, hbound, hmeas,
    hχ, hfib, hder, hmetric, hj⟩ := hrest
  refine ⟨hsplit, hv, hw, hvw, hwu, hμv, hμw, hD, hlift, hqm, hqq, hqu, htime,
    M, hM, hnorm, hcols, hmW, hWsub, hinj, hmap, hpm, hpc, hpt, hbound, hmeas,
    hχ, hfib, hder, hmetric, hj, ?_⟩
  intro Idx triv obs Frame Cend v₀ b₀ dir op Ptime col Eb
  have hνnat : 0 < ν := by exact_mod_cast hν
  have hWT : W₁ ⊆ T := hwu.trans (Metric.ball_subset_closedBall.trans hrT)
  have hentry : ∀ a j : Fin 4, (Pscale (eᵢ j)).ofLp a = t * (L (eᵢ j)).ofLp a := by
    intro a j
    exact congrArg (fun y : E4 => y.ofLp a) (hscale (eᵢ j))
  let w : E4 → Fin 4 → E4 := fun z j => dQ₀ z (eᵢ j)
  exact one_unshifted_frame_acts_on_every_physical_sample
    S hG hflat hνnat x i R A hrows T L Pscale t hT hα hentry hend ρ₄ φ hρ₄ hφ F₀ hF
    e c hc θ hθ q₀ hread W₁ hWT hw hD M hqu w hcols Q hqm hqq B hB

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x h
    ∀ hG : S.GeometryConditions, 0 < (ν : ℝ) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
      ActualUncutEndRead S e c →
      let j := fun x : NativeEndCylinder K e => (c x).val
      let dEnd := endTimeProduct K e
      let U := nativeEndRegion S.completion e
      ∃ θ : NativeP S → ℝ × EndBase K e,
        Measurable θ ∧ (∀ x, θ (j x) = dEnd x) ∧
        IsOpen U ∧ ContinuousOn θ U ∧
        (∀ p ∈ U, (θ p).1 = actualCompletedHeight disk p.val) ∧
        ∀ (i : (NativeP S) ⊕ Completion.Surface disk) (R : ℝ),
        let charts := fun s => S.atlas.charts s
        let X := fun a : (NativeP S) => extChartAt (𝓡 4) a
        let ctr := fun j : (NativeP S) ⊕ Completion.Surface disk => Sum.elim
          (fun a : (NativeP S) => X a a)
          (fun s => (charts s).chart.chart.symm (Completion.surfaceMap disk s)) j
        let c₀ := ctr i
        let Ω := Metric.ball c₀ R
        let W : Set (NativeP S) := Sum.elim
          (fun a : (NativeP S) => (X a).source ∩ ((X a) ⁻¹' Ω))
          (fun s => {p : (NativeP S) | p.val ∈ (charts s).chart.chart.target ∧
            dist ((charts s).chart.chart.symm p.val) c₀ < R}) i
        let D := Sum.elim (fun a : (NativeP S) => (X a).target)
          (fun s => ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart) i
        let ρ := Sum.elim (fun a : (NativeP S) =>
          AdjointCoordinateDensity.density S.completion S.metricData.metric a)
          (fun s => actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
            (S.metricData.normalConnections s)) i
        (∀ s, i = .inr s → ASDGeometry.normalProjection c₀ = 0) →
        0 < R →
        ContinuousOn ρ (Metric.closedBall c₀ (R / 2)) →
        (∀ x ∈ Metric.closedBall c₀ (R / 2), 0 < ρ x) →
        MeasurableSet W →
        let Y := EndBase K e
        let F := ℝ × Model 3
        let I := 𝓘(ℝ, F)
        let σ := fun y : Y =>
          stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
        let E : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let χ₀ := fun q : NativeP S => ((θ q).1, σ (θ q).2)
        let dχ : NativeP S → Model 4 →L[ℝ] F :=
          fun q => mfderiv (𝓡 4) I χ₀ q
        let Fₖ := fun q i => (dχ q).inverse (E i (θ q).2)
        let I₀ := 𝓘(ℝ, Model 4)
        let eᵢ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
        ∀ (x : ℕ → S.Configuration) (Fraw : ℕ → ASDClosedGraph.TwoForm S.bundle)
          (sgn : ℝ) (g : E4 → Matrix (Fin 4) (Fin 4) ℝ)
          (A : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel)
          (D₀ : ℕ → Fin 4 → Fin 4 → E4 → ASDAdjoint.AdjointModel),
        SameFullPhysicalInput S x Fraw hG i R sgn g A D₀ →
        ∀ (L Pscale : E4 ≃L[ℝ] E4) (t : ℝ),
          0 < t → t < 1 → (∀ z, Pscale z = t • L z) →
          let α := actualAffineCoordinateEquiv c₀ Pscale
          let P₀ := Matrix.of (fun i j : Fin 4 => (L (eᵢ j)) i)
          let G := fun z => P₀ᵀ * (g (α z) * P₀)
          ∀ T : Set E4, IsOpen T → 0 ∈ T → G 0 = 1 →
          ContDiffOn ℝ ∞ G T → (∀ z ∈ T, (G z).PosDef) →
          let η := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (ρ x))
          ∀ q₀ q : E4 → NativeP S,
            (Sum.elim (fun a : (NativeP S) => q₀ = (X a).symm)
            (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
              q₀ z.val = ASDAdjoint.coverPoint ν (charts s).chart z) i) →
            Set.EqOn q q₀ D → Measurable q → η.map q = S.measure.restrict W →
        let P := NativeP S
        let valid := Sum.elim (fun a : P => (X a).target)
          (fun s => ASDGeometry.uniformizingSource S.completion ν (charts s).chart) i
        let proj := Sum.elim (fun (a : P) (z : E4) => ((X a).symm z).val)
          (fun s => ASDGeometry.uniformizingMap S.completion ν (charts s).chart) i
        let above := fun (z : E4) (q : P) => Sum.elim (fun a : P => (X a).symm z = q)
          (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart,
            ASDAdjoint.coverPoint ν (charts s).chart ⟨z,hz⟩ = q) i
        (∀ z ∈ T, α z ∈ valid) →
        (∀ z ∈ T, α z ∈ D ↔ (∃ a, i = .inl a) ∨ ASDGeometry.normalProjection z ≠ 0) →
        ∀ ℓ : ℕ,
          let a := (ℓ : ℝ) - 1
          let b := (ℓ : ℝ) + 2
          (∀ z ∈ T, ∀ p : P, above (α z) p → p ∈ U ∧ actualCompletedHeight disk p.val ∈ Ioo a b) →
          S.BoundaryIsFlat → SameOriginalChartRows S x i R A →
          α '' T ⊆ Ω →
          (∀ z ∈ T, ∀ q : P, above (α z) q →
            ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
              1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
          ∀ (ρ₄ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
            (∀ q : Quaternion ℝ,
              ρ₄ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
              ρ₄ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
              ρ₄ q 1 0 = -star (ρ₄ q 0 1) ∧ ρ₄ q 1 1 = star (ρ₄ q 0 0)) →
            (∀ A : Matrix2, φ A =
              (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
          ∀ F₀ : ℕ → Fin 4 → E4 → ASDAdjoint.AdjointModel,
            (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
              F₀ n j z = t • ∑ k : Fin 4, (L (eᵢ j)).ofLp k • A n k (α z)) →
          ∀ B : ℕ → H, (∀ n, Phys (x n) (B n)) →
          ∃ C : ℝ≥0∞, C ≠ (⊤ : ℝ≥0∞) ∧ ∃ r : ℝ, 0 < r ∧
            Metric.closedBall 0 r ⊆ T ∧
            α '' Metric.closedBall 0 r ⊆ Metric.ball c₀ (R / 2) ∧
            ∃ split : E4 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ),
              let Z := {z : E4 | (WithLp.ofLp (split z)).2 = 0}
              let U₁ := Metric.ball (0 : E4) r
              let V := U₁ \ Z
              let W₁ := U₁ ∩ α ⁻¹' D
              let W' := W ∩ (U ∩ θ ⁻¹' (Icc a b ×ˢ univ))
              let m₁ := ((volume : Measure ℝ).restrict (Icc a b)).prod (endBaseVolume K ν e)
              let Q := q ∘ α
              let Q₀ := q₀ ∘ α
              let d := fun y => (mfderiv I₀ (𝓡 4) q₀ y).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
              let dQ₀ := fun z => (mfderiv I₀ (𝓡 4) Q₀ z).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap
              let π₀ := θ ∘ Q
              let χ := fun z => ((π₀ z).1, σ (π₀ z).2)
              Z = {z : E4 | ASDGeometry.normalProjection z = 0} ∧
              IsOpen V ∧ IsOpen W₁ ∧ V ⊆ W₁ ∧ W₁ ⊆ U₁ ∧
              volume.restrict V = volume.restrict U₁ ∧ volume.restrict W₁ = volume.restrict U₁ ∧
              α '' W₁ ⊆ D ∧
              (∀ z ∈ U₁, ∀ p : P, proj (α z) = p.val → z ∈ W₁ ∧ Q z = p ∧ Q₀ z = p) ∧
              Measure.QuasiMeasurePreserving Q (volume.restrict W₁) S.measure ∧
              Set.EqOn Q Q₀ W₁ ∧ MapsTo Q₀ W₁ U ∧
              (∀ z ∈ W₁, actualCompletedHeight disk (Q₀ z).val ∈ Ioo a b) ∧
              ∃ M : E4 → Matrix (Fin 4) (Fin 4) ℝ,
                (∀ k i, ContinuousOn (fun z => M z k i) W₁) ∧
                (∀ z ∈ W₁, ∀ j, ∑ k, (M z k j) ^ 2 ≤ (2 : ℝ) ^ 2) ∧
                (∀ z ∈ W₁, ∀ j,
                  dQ₀ z (eᵢ j) = t • ∑ k, P₀ k j • d (α z) (eᵢ k) ∧
                  dQ₀ z (eᵢ j) = ∑ k, M z k j • Fₖ (Q₀ z) k) ∧
                MeasurableSet W' ∧ W' ⊆ W ∧ InjOn θ W' ∧ MapsTo Q W₁ W' ∧
                Measurable π₀ ∧ ContinuousOn π₀ W₁ ∧ MapsTo π₀ W₁ (Ioo a b ×ˢ univ) ∧
                Measure.map π₀ (volume.restrict W₁) ≤ C • m₁ ∧
                Measure.map θ (S.measure.restrict W') = m₁.restrict (θ '' W') ∧
                ContDiffOn ℝ ∞ χ W₁ ∧
                (∀ x ∈ W₁, ∀ y ∈ W₁, χ x = χ y ↔ Q x = Q y) ∧
                (∀ z ∈ W₁, ∃ D' : E4 ≃L[ℝ] F, HasFDerivAt χ (D' : E4 →L[ℝ] F) z) ∧
                (∀ z ∈ W₁, (M z)ᵀ * M z = t ^ 2 • G z) ∧
                (∀ z ∈ W₁, ∀ J : E4 ≃L[ℝ] F,
                  let ψ := J.symm ∘ χ
                  ContDiffAt ℝ 1 ψ z ∧ (fderiv ℝ ψ z).IsInvertible ∧
                  fderiv ℝ ψ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
                  ∀ i, fderiv ℝ ψ z (eᵢ i) = ∑ k, M z k i • J.symm (E k (π₀ z).2)) ∧
                let Idx := P ⊕ Completion.Surface disk
                let triv := fun a : P => trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber Bundle₀) a
                let obs := fun i : Idx => Sum.elim
                  (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
                    (triv a).continuousLinearMapAt ℝ ((X a).symm z) (v ((X a).symm z)))
                  (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
                    if h : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) ν (charts s).chart then
                      (charts s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (charts s).chart ⟨z,h⟩)) else 0) i
                let Frame := fun (i : Idx) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
                  ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
                    ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
                      A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
                let Cend := S.boundary e
                let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
                let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
                  Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
                    (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
                let dir := fun (j : Fin 4) (f : E4 → Quaternion ℝ) z => fderiv ℝ f z (eᵢ j)
                let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
                let Ptime := fun t : ℝ =>
                  (⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩ : Completion.PositiveTime)
                let col := fun (A : H) (y : ℝ × Y) (k : Fin 4) =>
                  φ (SU2HilbertTrace.toMatrix
                    (actualEndRankOneCoefficients Bundle₀ e (ν : ℝ) 1 A (y.2, Ptime y.1) k))
                let Eb := fun z k => φ (SU2HilbertTrace.toMatrix (b₀ k (θ (Q z))))
                ∃ (Bc : Fin 4 → E4 → Quaternion ℝ)
                  (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → E4 → Quaternion ℝ),
                  (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
                  (∀ z ∈ T, ∀ j k,
                    dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
                  ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W₁ ∧
                  (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) W₁) ∧
                  (∀ z ∈ W₁, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
                  (∀ z ∈ W₁, ∀ x j, fderiv ℝ (fun w => frame w x) z (eᵢ j) =
                    frame z x * C₀ j z - C₀ j z * frame z x) ∧
                  (∀ z ∈ W₁, above (α z) (Q₀ z) ∧
                    ∀ A : Bundle₀.Fiber (Q₀ z) ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) (Q₀ z) A →
                      ∀ q s, ASDReference.endCoefficient Bundle₀ e (Q₀ z)
                        (A.symm (op (ρ₄ (frame z q)) (A s))) =
                          op (ρ₄ q) (ASDReference.endCoefficient Bundle₀ e (Q₀ z) s)) ∧
                  ∀ n, ∀ᵐ z ∂volume.restrict W₁, ∀ j,
                    C₀ j z + (∑ k, M z k j • frame z (Eb z k)) = Bc j z ∧
                    C₀ j z + (∑ k, M z k j • frame z (Eb z k + col (B n) (θ (Q z)) k)) =
                      φ (matrixRead (F₀ n j z)) := one_slab_carries_the_actual_four_columns_and_all_physical_frame_actions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSlabCarriesTheActualFourColumnsAndAllPhysicalFrameActions
