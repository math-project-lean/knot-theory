import KnotHolonomy.ProofExecution20261113.OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet
import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalPerturbationGivesTheTwoActualTransportedRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeReferenceReadsEverySectionInOnePhysicalFrame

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
open OriginalOnePhysicalPerturbationGivesTheTwoActualTransportedRows
open OriginalTheSameNativeReferenceReadsEverySectionInOnePhysicalFrame

open OriginalTheActualQuaternionReadTakesTheSameWeakJetAndItsBracketToEveryInnerOpenSet (the_actual_quaternion_read_takes_the_same_weak_jet_and_its_bracket_to_every_inner_open_set)

namespace KnotHolonomy.ProofExecution20261113.OriginalAFlatWindowKeepsTheThirdActualCostRowForEveryTensor

universe u

private theorem frame_preserves_unit
    (f : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (hmul : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 := by
  obtain ⟨q, hq⟩ := f.surjective 1
  have h := hmul 1 q
  rw [one_mul, hq, mul_one] at h
  exact h.symm

private theorem cancel_reference_row
    (f : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (a : Fin 4 → ℝ) (e v : Fin 4 → Quaternion ℝ) (c b y : Quaternion ℝ)
    (hbase : c + (∑ k, a k • f (e k)) = b)
    (hshift : c + (∑ k, a k • f (e k + v k)) = b + y) :
    (∑ k, a k • f (v k)) = y := by
  have hsplit : (∑ k, a k • f (e k + v k)) =
      (∑ k, a k • f (e k)) + ∑ k, a k • f (v k) := by
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  rw [hsplit, ← add_assoc, hbase] at hshift
  exact add_left_cancel hshift

theorem a_flat_window_keeps_the_third_actual_cost_row_for_every_tensor :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let _b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let _valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor Bundle₀ J (C s) 1 h z) i
    let above := fun (i : I) (z : X) (q : P) =>
      Sum.elim (fun a : P => (χ a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
    let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let _Frame := fun (i : I) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let center := ctr i
      let W := Metric.ball center R
      SameOriginalChartRows S x i R A →
      ∀ (T : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv center Pscale
        IsOpen T → α '' T ⊆ W →
        (∀ a j : Fin 4, (Pscale (basis j)).ofLp a = t * (L (basis j)).ofLp a) →
        (∀ z ∈ T, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (basis j)).ofLp k • A n k (α z)) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let Y := EndBase K e
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χend := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ q).2)
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    ∀ q₀ : X → P,
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ O : Set X, O ⊆ T → IsOpen O → α '' O ⊆ D →
        let Q₀ := q₀ ∘ α
        ∀ (s : ℝ) (M : X → Matrix (Fin 4) (Fin 4) ℝ),
          MapsTo Q₀ O U →
          ∀ w : X → Fin 4 → X,
            (∀ z ∈ O, ∀ j,
              w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
              w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
            let E := fun z k => φ (SU2HilbertTrace.toMatrix
              (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∃ (Bc : Fin 4 → X → Quaternion ℝ)
              (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → X → Quaternion ℝ),
              (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
              (∀ z ∈ T, ∀ j k,
                dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
              ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
              (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
              (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
              (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₀ j z - C₀ j z * frame z x) ∧
              (∀ z ∈ O, frame z 1 = 1) ∧
              (∀ z ∈ O, ∀ j (H₁ : H) (X' : Fin 4 → V),
                R' (Q₀ z) (H₁ (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
                ρ (∑ k, M z k j • frame z (φ (matrixRead (X' k)))) =
                  matrixRead (read i H₁ (α z) (fun _ => Pscale (basis j)))) ∧
              ∀ n, ∃ h : H, Phys (x n) h ∧
                (∀ᵐ z ∂volume.restrict O, ∀ j,
                  C₀ j z + (∑ k, M z k j • frame z (E z k)) = Bc j z ∧
                  ∀ X' : Fin 4 → V,
                    R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
                    C₀ j z + (∑ k, M z k j • frame z (E z k + φ (matrixRead (X' k)))) =
                      φ (matrixRead (F₀ n j z))) := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ : MeasurableSpace P := borel _
  intro Bundle₀ J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g b A₀ D₀ k V X I C χ ctr valid basis H Phys read above triv obs Frame
    hG hflat hνnat x i R A center W hrows T L Pscale t α hT hα hscale hend
    ρ φ hρ hφ F₀ hF e c hc θ hθ Y F Iend proj Fcols U χend dχend Fₖ R' Cend v₀ b₀
    q₀ hq D d O hOT hO hD Q₀ s M hMaps w hw E dir

  -- The same reference on T supplies the frame hypothesis on O, the
  -- native connection, and the physical tensor associated to each n.
  obtain ⟨hframeT, _hR, hvalid, r, _hr, hconn, rest⟩ :=
    the_same_native_reference_reads_every_section_in_one_physical_frame
      S hG hflat hνnat x i R A hrows T L Pscale t hT hα hscale hend ρ φ hρ hφ F₀ hF
  obtain ⟨hreg, hcurv, hphysical⟩ := rest
  have hν : 0 < (ν : ℝ) := by exact_mod_cast hνnat
  have hΩ : α '' O ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hα ⟨z, hOT hz, rfl⟩
  have hframeO : ∀ z ∈ O, ∀ p : P, above i (α z) p →
      ∃ A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p A := by
    intro z hz
    exact hframeT z (hOT hz)
  obtain ⟨frame, hsmooth, heval, hmul, hderiv, hcoeff⟩ :=
    one_physical_perturbation_gives_the_two_actual_transported_rows
      S hν e c hc θ hθ hG i R hvalid r hconn q₀ hq Pscale O hΩ hD hO
      M hMaps L t hscale w hw hframeO s ρ φ hρ hφ
  let Rc := fun (j : Fin 4) (z : X) =>
    ∑ k : Fin 4, (Pscale (basis j)).ofLp k • r k (α z)
  let Bc := fun j z => φ (matrixRead (Rc j z))
  let C₀ := fun j z => Bc j z - ∑ k, M z k j • frame z (E z k)
  refine ⟨Bc, frame, C₀, ?_, hcurv, hsmooth, heval, hmul, hderiv, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hreg j).2.1, fun z => ((hreg j).2.2 z).1⟩
  · intro z hz
    exact frame_preserves_unit (frame z) (hmul z hz)
  · intro z hz j H₁ X' hX
    obtain ⟨hbase, hshift⟩ := hcoeff z hz j
    let y := read i H₁ (α z) (fun _ => Pscale (basis j))
    have hrow := cancel_reference_row (frame z) (fun k => M z k j) (E z)
      (fun k => φ (matrixRead (X' k))) (C₀ j z) (Bc j z) (φ (matrixRead y))
      hbase (hshift H₁ X' hX)
    have hrecover :=
      the_actual_quaternion_read_takes_the_same_weak_jet_and_its_bracket_to_every_inner_open_set
        ρ φ hρ hφ
    exact (congrArg ρ hrow).trans ((hrecover.1 y).1)
  · intro n
    obtain ⟨h, hphys, _hraw, hae⟩ := hphysical n
    refine ⟨h, hphys, ?_⟩
    have hreadO : ∀ᵐ z ∂volume.restrict O, ∀ j,
        φ (matrixRead (F₀ n j z)) =
          Bc j z + φ (matrixRead (read i h (α z) (fun _ => Pscale (basis j)))) := by
      have hreadT : ∀ᵐ z ∂volume.restrict T, ∀ j,
          φ (matrixRead (F₀ n j z)) =
            Bc j z + φ (matrixRead (read i h (α z) (fun _ => Pscale (basis j)))) :=
        hae.mono (fun _ hz j => (hz j).2)
      exact ae_mono (Measure.restrict_mono hOT le_rfl) hreadT
    filter_upwards [ae_restrict_mem hO.measurableSet, hreadO] with z hz hvalue
    intro j
    obtain ⟨hbase, hshift⟩ := hcoeff z hz j
    refine ⟨hbase, ?_⟩
    intro X' hX
    exact (hshift h X' hX).trans (hvalue j).symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let Bundle₀ := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let _b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let _valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain Bundle₀ J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let basis := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor Bundle₀ 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization Bundle₀ J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor Bundle₀ J (C s) 1 h z) i
    let above := fun (i : I) (z : X) (q : P) =>
      Sum.elim (fun a : P => (χ a).symm z = q)
        (fun s => ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          ASDAdjoint.coverPoint ν (C s).chart ⟨z, hz⟩ = q) i
    let triv := fun a : P => trivializationAt V (ASDAdjoint.Fiber Bundle₀) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        (triv a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section Bundle₀) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let _Frame := fun (i : I) (y : Model 4) (p : P) (A : Bundle₀.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section Bundle₀) (v : Bundle₀.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (Bundle₀.Fiber p) (γ p) v)
    S.GeometryConditions → S.BoundaryIsFlat → 0 < ν →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let center := ctr i
      let W := Metric.ball center R
      SameOriginalChartRows S x i R A →
      ∀ (T : Set X) (L Pscale : X ≃L[ℝ] X) (t : ℝ),
        let α := actualAffineCoordinateEquiv center Pscale
        IsOpen T → α '' T ⊆ W →
        (∀ a j : Fin 4, (Pscale (basis j)).ofLp a = t * (L (basis j)).ofLp a) →
        (∀ z ∈ T, ∀ q : P, above i (α z) q →
          ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime),
            1 < p.2.val ∧ ASDGeometry.openEndMap (d := disk) side p = q.val) →
        ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
          (∀ q : Quaternion ℝ,
            ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
            ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
            ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
          (∀ A : Matrix2, φ A =
            (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
        ∀ F₀ : ℕ → Fin 4 → X → V,
          (∀ n, ∀ᵐ z ∂(volume.restrict T), ∀ j,
            F₀ n j z = t • ∑ k : Fin 4, (L (basis j)).ofLp k • A n k (α z)) →
    ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let Y := EndBase K e
    let F := ℝ × Model 3
    let Iend := 𝓘(ℝ, F)
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Fcols : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let U := nativeEndRegion G e
    let χend := fun q : NativeP S => ((θ q).1, σ (θ q).2)
    let dχend : NativeP S → Model 4 →L[ℝ] F :=
      fun q => mfderiv (𝓡 4) Iend χend q
    let Fₖ := fun q i => (dχend q).inverse (Fcols i (θ q).2)
    let R' := originalActualAdjointEndCoefficientLinear S.bundle e
    let Cend := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) Cend.val Cend.property.1 p.2 (v₀ p.2 j)))
    ∀ q₀ : X → P,
      Sum.elim (fun a : P => q₀ = (χ a).symm)
        (fun s => ∀ z : ASDAdjoint.OffAxisSource (G := G) ν (C s).chart,
          q₀ z.val = ASDAdjoint.coverPoint ν (C s).chart z) i →
      let D := Sum.elim (fun a : P => (χ a).target)
        (fun s => ASDAdjoint.OffAxisSource (G := G) ν (C s).chart) i
      let d := fun y => (mfderiv 𝓘(ℝ, X) (𝓡 4) q₀ y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
      ∀ O : Set X, O ⊆ T → IsOpen O → α '' O ⊆ D →
        let Q₀ := q₀ ∘ α
        ∀ (s : ℝ) (M : X → Matrix (Fin 4) (Fin 4) ℝ),
          MapsTo Q₀ O U →
          ∀ w : X → Fin 4 → X,
            (∀ z ∈ O, ∀ j,
              w z j = t • ∑ k : Fin 4, (L (basis j)).ofLp k • d (α z) (basis k) ∧
              w z j = ∑ k, M z k j • Fₖ (Q₀ z) k) →
            let E := fun z k => φ (SU2HilbertTrace.toMatrix
              (b₀ k ((θ (Q₀ z)).1 + s, (θ (Q₀ z)).2)))
            let dir := fun (j : Fin 4) (f : X → Quaternion ℝ) z => fderiv ℝ f z (basis j)
            ∃ (Bc : Fin 4 → X → Quaternion ℝ)
              (frame : X → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) (C₀ : Fin 4 → X → Quaternion ℝ),
              (∀ j, ContDiffOn ℝ ∞ (Bc j) T ∧ ∀ z, (Bc j z).re = 0) ∧
              (∀ z ∈ T, ∀ j k,
                dir j (Bc k) z - dir k (Bc j) z + Bc j z * Bc k z - Bc k z * Bc j z = 0) ∧
              ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) O ∧
              (∀ x, ContDiffOn ℝ 1 (fun z => frame z x) O) ∧
              (∀ z ∈ O, ∀ x y, frame z (x * y) = frame z x * frame z y) ∧
              (∀ z ∈ O, ∀ x j, fderiv ℝ (fun w => frame w x) z (basis j) =
                frame z x * C₀ j z - C₀ j z * frame z x) ∧
              (∀ z ∈ O, frame z 1 = 1) ∧
              (∀ z ∈ O, ∀ j (H₁ : H) (X' : Fin 4 → V),
                R' (Q₀ z) (H₁ (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
                ρ (∑ k, M z k j • frame z (φ (matrixRead (X' k)))) =
                  matrixRead (read i H₁ (α z) (fun _ => Pscale (basis j)))) ∧
              ∀ n, ∃ h : H, Phys (x n) h ∧
                (∀ᵐ z ∂volume.restrict O, ∀ j,
                  C₀ j z + (∑ k, M z k j • frame z (E z k)) = Bc j z ∧
                  ∀ X' : Fin 4 → V,
                    R' (Q₀ z) (h (Q₀ z) ![w z j]) = ∑ k, M z k j • X' k →
                    C₀ j z + (∑ k, M z k j • frame z (E z k + φ (matrixRead (X' k)))) =
                      φ (matrixRead (F₀ n j z))) := a_flat_window_keeps_the_third_actual_cost_row_for_every_tensor.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAFlatWindowKeepsTheThirdActualCostRowForEveryTensor
