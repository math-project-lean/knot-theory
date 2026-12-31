import KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows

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
open CovariantSobolev CobordismPerturbations
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped ENNReal
local notation "ℍᵣ" => Quaternion ℝ
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
open private universalMovingTest from
  KnotHolonomy.ProofExecution20261113.OriginalOnePairedTableKeepsEveryAdmissiblePhysicalChartTest
open private window_mass_bound from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedStripRetainsBothPhysicalTestsAndItsWeightedCost

universe u

private theorem fixed_cost_from_same_weight
    {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) [SFinite μ]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (ℓ : ℕ) (hℓ : a + 2 ≤ (ℓ : ℝ))
    (r : ℝ × Y → E) (E₀ : ℝ) :
    let m := ((volume : Measure ℝ).restrict (Icc a b)).prod μ
    MemLp r 2 m →
    (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂m) ≤ 25 * E₀ →
    (∫ p in {p : ℝ × Y | |p.1 - (ℓ : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂m) ≤ 25 * E₀ := by
  intro m hr hw
  let D := {p : ℝ × Y | |p.1 - (ℓ : ℝ)| ≤ 2}
  let R := hr.toLp r
  have he : (fun p => R p) =ᵐ[m] r := hr.coeFn_toLp
  have hmass : (∫ p, (1 + p.1 - a) * ‖R p‖ ^ 2 ∂m) ≤ 25 * E₀ := by
    have hae : (fun p => (1 + p.1 - a) * ‖R p‖ ^ 2) =ᵐ[m]
        (fun p => (1 + p.1 - a) * ‖r p‖ ^ 2) := by
      filter_upwards [he] with p hp
      exact congrArg (fun x : E => (1 + p.1 - a) * ‖x‖ ^ 2) hp
    exact (integral_congr_ae hae).le.trans hw
  have ht : ∀ᵐ p ∂m, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hb := window_mass_bound ht R hmass 1 ℓ (by
    intro t h
    rw [Nat.cast_one, one_pow]
    linarith only [hℓ, (abs_le.mp h).1])
  have hd : (fun p => ‖r p‖ ^ 2) =ᵐ[m.restrict D] (fun p => ‖R p‖ ^ 2) := by
    filter_upwards [ae_restrict_of_ae he] with p hp
    exact congrArg (fun x : E => ‖x‖ ^ 2) (show R p = r p from hp).symm
  refine (integral_congr_ae hd).le.trans ?_
  simpa only [Nat.cast_one, one_pow, one_mul] using hb

private theorem same_orbit_fibers
    {Γ F : Type} {P : Type u} (α : E₄ ≃ₜ E₄) (q : E₄ → P) (D W : Set E₄)
    (O : Γ → E₄ ≃ₜ E₄) (χ : E₄ → F)
    (hD : α '' W ⊆ D)
    (horbit : ∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z)
    (hfib : ∀ x ∈ W, ∀ y ∈ W, χ x = χ y ↔ q (α x) = q (α y)) :
    ∀ x ∈ W, ∀ y ∈ W, χ x = χ y ↔ ∃ δ, α.symm (O δ (α x)) = y := by
  intro x hx y hy
  rw [hfib x hx y hy, horbit (α x) (hD ⟨x,hx,rfl⟩) (α y) (hD ⟨y,hy,rfl⟩)]
  constructor
  · rintro ⟨δ, h⟩
    exact ⟨δ, by rw [h, α.symm_apply_apply]⟩
  · rintro ⟨δ, h⟩
    exact ⟨δ, by simpa only [α.apply_symm_apply] using congrArg α h⟩

/-- The local L² bound comes from the actual weighted energy at fixed
height. The parameter err of the paired table is never enlarged or bounded
by an extra hypothesis. -/
theorem one_fixed_strip_retains_both_physical_tests_and_its_weighted_cost :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (Good : ASDAdjoint.CovariantTensor S.bundle 1 → ℝ → ℝ → ℝ →
      (ℝ × EndBase K e → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop),
    universalMovingTest S e ψ Good →
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel P
    let H₁ := ASDAdjoint.CovariantTensor E 1
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let D₀ : Fin 4 → Y → (ℝ × Model 3) :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let B' := fun i p => η (b₀ i p)
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    ∀ (a : ℝ) (b err : ℕ → ℝ) (l : ℕ) (E₀ : ℝ)
      (T : ℕ → H₁) (v : ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
      (J₀ : E₄ ≃L[ℝ] F₃) (raw : ℕ → E₄ → ℍᵣ),
      let m₀ := fun n => ((volume : Measure ℝ).restrict (Icc a (b n))).prod (endBaseVolume K ν e)
      let μ := endBaseVolume K ν e
      let A' := fun n i p => B' i p + X (T n) p i
      a + 2 ≤ (l : ℝ) → (∀ n, (l : ℝ) + 2 ≤ b n) →
      (∀ n, Good (T n) a (b n) (err n) (v n)) →
      (∀ n, (∫ p, (1 + p.1 - a) * ‖(v n p).2‖ ^ 2 ∂m₀ n) ≤ 25 * E₀) →
      (∀ n p, raw n (J₀.symm (ξ p)) = (v n p).1) →
      let m₁ := ((volume : Measure ℝ).restrict (Icc ((l : ℝ) - 1) ((l : ℝ) + 2))).prod μ
      ∀ (W' : Set (NativeP S)) (q : E₄ → (NativeP S)) (ξ₀ : (NativeP S) → ℝ × Y)
        (Γ : Type) [Fintype Γ] [Group Γ]
        (b₁ : E₄) (L₀ : E₄ ≃L[ℝ] E₄)
        (D U₁ Z₀ : Set E₄) (O : Γ → E₄ ≃ₜ E₄) (t : ℝ),
        ξ₀ '' W' ⊆ Icc ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ →
        let V := U₁ \ Z₀
        volume.restrict V = volume.restrict U₁ →
        ∀ W : Set E₄, V ⊆ W → W ⊆ U₁ → IsOpen W →
        let α₁ := actualAffineCoordinateEquiv b₁ L₀
        0 < t →
        α₁ '' W ⊆ D →
        MapsTo (q ∘ α₁) W W' →
        InjOn ξ₀ W' →
        (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
        (∀ δ, MapsTo (O δ) D D) →
        (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
        let π₀ := ξ₀ ∘ q ∘ α₁
        let κ := fun δ x => α₁.symm (O δ (α₁ x))
        ∀ (W₀ : Set (NativeP S)) (Ω : Set E₄) (d₁ : E₄ → ℝ),
        let D₁ := fun z => ∑ δ, d₁ ((O δ).symm (α₁ z))
        let η₁ := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d₁ x))
        MeasurableSet W' →
        W' ⊆ W₀ →
        Measurable q →
        Measurable ξ₀ →
        (S.measure.restrict W').map ξ₀ = m₁.restrict (ξ₀ '' W') →
        AEMeasurable d₁ (volume.restrict Ω) →
        (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d₁ y) →
        η₁.map q = S.measure.restrict W₀ →
        α₁ '' W ⊆ Ω →
        IsOpen V →
        (∀ δ, MeasurePreserving (O δ) volume volume) →
        (∀ δ, (O δ) '' Ω = Ω) →
        0 < D₁ 0 →
        (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
        (∀ δ, ContinuousOn (fun z => d₁ ((O δ).symm (α₁ z))) W) →
        ∀ c₁ : ℝ≥0∞,
        let τ := volume.restrict V
        c₁ ≠ (⊤ : ℝ≥0∞) → Measurable π₀ → (volume.restrict W).map π₀ ≤ c₁ • m₁ →
        ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ),
        ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W →
        (∀ k i, ContinuousOn (M k i) W) →
        (∀ z ∈ W, ∀ i, ∑ k, (M k i z) ^ 2 ≤ (2 : ℝ) ^ 2) →
          let χ := ξ ∘ π₀
          let e₁ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          ContDiffOn ℝ ∞ χ W →
          (∀ z ∈ W, ∀ J : E₄ ≃L[ℝ] F₃,
            let ψ₁ := J.symm ∘ χ
            ContDiffAt ℝ 1 ψ₁ z ∧ (fderiv ℝ ψ₁ z).IsInvertible ∧
            fderiv ℝ ψ₁ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
            ∀ i, fderiv ℝ ψ₁ z (e₁ i) =
              ∑ k, M k i z • J.symm (D₀ k (π₀ z).2)) →
          ∀ (Ac : ℕ → Fin 4 → E₄ → ℍᵣ) (Bc C₁ : Fin 4 → E₄ → ℍᵣ),
            (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => frame z x) W) →
            (∀ z ∈ W, ∀ x y, frame z (x * y) = frame z x * frame z y) →
            (∀ z ∈ W, ∀ x i, fderiv ℝ (fun w => frame w x) z (e₁ i) =
              frame z x * C₁ i z - C₁ i z * frame z x) →
            (∀ n i, ContinuousOn (Ac n i) W) → (∀ i, ContinuousOn (Bc i) W) →
            (∀ n, ∀ᵐ z ∂volume.restrict W, ∀ i,
              C₁ i z + (∑ k, M k i z • frame z (B' k (π₀ z))) = Bc i z ∧
              C₁ i z + (∑ k, M k i z • frame z (A' n k (π₀ z))) = Ac n i z) →
            ∀ (G₁ : E₄ → Matrix (Fin 4) (Fin 4) ℝ),
            let M₀ := fun z => Matrix.of (fun k i => M k i z)
            let H₀ := fun z => (G₁ z)⁻¹
            (∀ z ∈ W, (M₀ z)ᵀ * M₀ z = t ^ 2 • G₁ z) →
            (∀ z ∈ W, (G₁ z).PosDef) →
            ContinuousOn G₁ W →
            (∀ δ, ContDiff ℝ 1 (κ δ)) →
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
            (∀ x ∈ W, ∀ y ∈ W, χ x = χ y ↔ q (α₁ x) = q (α₁ y)) →
            (∀ x ∈ W, ∃ D' : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D' : E₄ →L[ℝ] F₃) x) →
            ContinuousOn π₀ W →
            MapsTo π₀ W (Ioo ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ) →
            let Ready := fun (n : ℕ) (w : E₄ → ℍᵣ) (R : Fin 4 → E₄ → ℍᵣ) =>
              (∀ i, MemLp (R i) 2 (volume.restrict U₁)) ∧ MemLp w 2 τ ∧
              (w =ᵐ[volume.restrict U₁] fun z => frame z (raw n (J₀.symm (χ z)))) ∧
              (∑ i, (eLpNorm (R i) 2 (volume.restrict U₁)).toReal) ≤
                16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E₀) ∧
              ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                let u := fun i z => fderiv ℝ φ z (e₁ i) + Bc i z * φ z - φ z * Ac n i z
                let g₁ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
                (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪w x, u i x⟫_ℝ ∂τ) = 0) ∧
                (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0
            ∃ (w : ℕ → E₄ → ℍᵣ) (R : ℕ → Fin 4 → E₄ → ℍᵣ), ∀ n, Ready n (w n) (R n) := by
  intro K disk ν omega S e ψ Good htest G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro P
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro η Y r row X
  let _ : MeasurableSpace P := borel P
  intro H₁ σ D₀ C₀ v₀ b₀ B' ξ a b err l E₀ T v J₀ raw m₀ μ A'
    hleft hright hgood hbudget henc m₁ W' q ξ₀ Γ
    _instFin _instGroup b₁ L₀ D U₁ Z₀ O t hstrip V hμv W hvw hwu hw α₁
    ht hD hQW' hξinj hgroup hstable horbit π₀ κ W₀ Ω d₁ D₁ η₁
    hW'meas hW'sub hq hξmeas hξmap hdmeas hdnn hmap hisub hv hpres hΩ hden hDae hcontinuous
    c₁ τ hC hπmeas hπbound frame M hframe hM hbound χ e₁ hχsmooth hcolumns
    Ac Bc C₁ heval hmul hderiv hAc hBc hcoef G₁ M₀ H₀ hmetric hpd hsmooth
    hdiff hproduct hχfiber hχderiv hπcont hπtarget Ready
  let _ : SFinite μ := by dsimp [μ, endBaseVolume]; infer_instance
  have hfibers := same_orbit_fibers α₁ q D W O χ hD horbit hχfiber
  have hout : ∀ n, ∃ w R, Ready n w R := by
    intro n
    obtain ⟨_, hmem, _, hlocal⟩ := htest (T n) a (b n) (err n) (v n) (hgood n)
    have hcost₀ := fixed_cost_from_same_weight μ a (b n) l hleft (fun p => (v n p).2)
      E₀ hmem (hbudget n)
    have hwindow := hlocal l (by linarith only [hleft]) (hright n)
      W' q ξ₀ Γ b₁ L₀ D U₁ Z₀ O t hstrip hμv W hvw hwu hw
    obtain ⟨w, _, R, hobs, _, _, _, heqLp, hcost, _, _, hpair⟩ :=
      hwindow ht hD hQW' hξinj hgroup hstable horbit W₀ Ω d₁ hW'meas hW'sub hq hξmeas
        hξmap hdmeas hdnn hmap hisub hv hpres hΩ hden hDae hcontinuous c₁ hC hπmeas hπbound
        frame M hframe hM hbound hχsmooth hcolumns (Ac n) Bc C₁ heval hmul hderiv
        (hAc n) hBc (hcoef n) G₁ hmetric hpd hsmooth hdiff hproduct hfibers hχderiv hπcont hπtarget
    refine ⟨(fun z => w z), (fun i z => R i z), ?_, Lp.memLp w, ?_, ?_, ?_⟩
    · intro i
      rw [← hμv]
      exact Lp.memLp (R i)
    · rw [← hμv]
      filter_upwards [hobs] with z hz
      exact hz.trans (congrArg (frame z) (henc n (π₀ z)).symm)
    · exact heqLp.le.trans (hcost.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hcost₀)
        (mul_nonneg (by norm_num : 0 ≤ (16 : ℝ) * 2)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _))))
    · intro φ hφ hc hsupport
      obtain ⟨_, hrow, _, hdiv⟩ := hpair φ hφ hc hsupport
      exact ⟨hrow, hdiv⟩
  choose w R hr using hout
  exact ⟨w, R, hr⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (Good : ASDAdjoint.CovariantTensor S.bundle 1 → ℝ → ℝ → ℝ →
      (ℝ × EndBase K e → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)) → Prop),
    universalMovingTest S e ψ Good →
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement G
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let η := ψ.comp SU2HilbertTrace.toMatrix
    let Y := EndBase K e
    let r (t : ℝ) : Completion.PositiveTime :=
      ⟨max 1 t, zero_lt_one.trans_le (le_max_left 1 t)⟩
    let row (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :=
      actualEndRankOneCoefficients E e (ν : ℝ) 1 T (p.2, r p.1)
    let X (T : ASDAdjoint.CovariantTensor E 1) (p : ℝ × Y) :
        PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun i : Fin 4 => η (row T p i))
    letI : MeasurableSpace P := borel P
    let H₁ := ASDAdjoint.CovariantTensor E 1
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let D₀ : Fin 4 → Y → (ℝ × Model 3) :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    let C₀ := S.boundary e
    let v₀ := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C₀.val C₀.property.1 p.2 (v₀ p.2 j)))
    let B' := fun i p => η (b₀ i p)
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    ∀ (a : ℝ) (b err : ℕ → ℝ) (l : ℕ) (E₀ : ℝ)
      (T : ℕ → H₁) (v : ℕ → ℝ × Y → Quaternion ℝ × PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
      (J₀ : E₄ ≃L[ℝ] F₃) (raw : ℕ → E₄ → ℍᵣ),
      let m₀ := fun n => ((volume : Measure ℝ).restrict (Icc a (b n))).prod (endBaseVolume K ν e)
      let μ := endBaseVolume K ν e
      let A' := fun n i p => B' i p + X (T n) p i
      a + 2 ≤ (l : ℝ) → (∀ n, (l : ℝ) + 2 ≤ b n) →
      (∀ n, Good (T n) a (b n) (err n) (v n)) →
      (∀ n, (∫ p, (1 + p.1 - a) * ‖(v n p).2‖ ^ 2 ∂m₀ n) ≤ 25 * E₀) →
      (∀ n p, raw n (J₀.symm (ξ p)) = (v n p).1) →
      let m₁ := ((volume : Measure ℝ).restrict (Icc ((l : ℝ) - 1) ((l : ℝ) + 2))).prod μ
      ∀ (W' : Set (NativeP S)) (q : E₄ → (NativeP S)) (ξ₀ : (NativeP S) → ℝ × Y)
        (Γ : Type) [Fintype Γ] [Group Γ]
        (b₁ : E₄) (L₀ : E₄ ≃L[ℝ] E₄)
        (D U₁ Z₀ : Set E₄) (O : Γ → E₄ ≃ₜ E₄) (t : ℝ),
        ξ₀ '' W' ⊆ Icc ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ →
        let V := U₁ \ Z₀
        volume.restrict V = volume.restrict U₁ →
        ∀ W : Set E₄, V ⊆ W → W ⊆ U₁ → IsOpen W →
        let α₁ := actualAffineCoordinateEquiv b₁ L₀
        0 < t →
        α₁ '' W ⊆ D →
        MapsTo (q ∘ α₁) W W' →
        InjOn ξ₀ W' →
        (∀ δ γ y, O δ (O γ y) = O (δ * γ) y) →
        (∀ δ, MapsTo (O δ) D D) →
        (∀ y ∈ D, ∀ z ∈ D, q y = q z ↔ ∃ δ, O δ y = z) →
        let π₀ := ξ₀ ∘ q ∘ α₁
        let κ := fun δ x => α₁.symm (O δ (α₁ x))
        ∀ (W₀ : Set (NativeP S)) (Ω : Set E₄) (d₁ : E₄ → ℝ),
        let D₁ := fun z => ∑ δ, d₁ ((O δ).symm (α₁ z))
        let η₁ := (volume.restrict Ω).withDensity (fun x => ENNReal.ofReal (d₁ x))
        MeasurableSet W' →
        W' ⊆ W₀ →
        Measurable q →
        Measurable ξ₀ →
        (S.measure.restrict W').map ξ₀ = m₁.restrict (ξ₀ '' W') →
        AEMeasurable d₁ (volume.restrict Ω) →
        (∀ᵐ y ∂volume.restrict Ω, 0 ≤ d₁ y) →
        η₁.map q = S.measure.restrict W₀ →
        α₁ '' W ⊆ Ω →
        IsOpen V →
        (∀ δ, MeasurePreserving (O δ) volume volume) →
        (∀ δ, (O δ) '' Ω = Ω) →
        0 < D₁ 0 →
        (∀ᵐ y ∂volume.restrict Ω, y ∈ D) →
        (∀ δ, ContinuousOn (fun z => d₁ ((O δ).symm (α₁ z))) W) →
        ∀ c₁ : ℝ≥0∞,
        let τ := volume.restrict V
        c₁ ≠ (⊤ : ℝ≥0∞) → Measurable π₀ → (volume.restrict W).map π₀ ≤ c₁ • m₁ →
        ∀ (frame : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ),
        ContinuousOn (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) W →
        (∀ k i, ContinuousOn (M k i) W) →
        (∀ z ∈ W, ∀ i, ∑ k, (M k i z) ^ 2 ≤ (2 : ℝ) ^ 2) →
          let χ := ξ ∘ π₀
          let e₁ := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          ContDiffOn ℝ ∞ χ W →
          (∀ z ∈ W, ∀ J : E₄ ≃L[ℝ] F₃,
            let ψ₁ := J.symm ∘ χ
            ContDiffAt ℝ 1 ψ₁ z ∧ (fderiv ℝ ψ₁ z).IsInvertible ∧
            fderiv ℝ ψ₁ z = J.symm.toContinuousLinearMap.comp (fderiv ℝ χ z) ∧
            ∀ i, fderiv ℝ ψ₁ z (e₁ i) =
              ∑ k, M k i z • J.symm (D₀ k (π₀ z).2)) →
          ∀ (Ac : ℕ → Fin 4 → E₄ → ℍᵣ) (Bc C₁ : Fin 4 → E₄ → ℍᵣ),
            (∀ x : ℍᵣ, ContDiffOn ℝ 1 (fun z => frame z x) W) →
            (∀ z ∈ W, ∀ x y, frame z (x * y) = frame z x * frame z y) →
            (∀ z ∈ W, ∀ x i, fderiv ℝ (fun w => frame w x) z (e₁ i) =
              frame z x * C₁ i z - C₁ i z * frame z x) →
            (∀ n i, ContinuousOn (Ac n i) W) → (∀ i, ContinuousOn (Bc i) W) →
            (∀ n, ∀ᵐ z ∂volume.restrict W, ∀ i,
              C₁ i z + (∑ k, M k i z • frame z (B' k (π₀ z))) = Bc i z ∧
              C₁ i z + (∑ k, M k i z • frame z (A' n k (π₀ z))) = Ac n i z) →
            ∀ (G₁ : E₄ → Matrix (Fin 4) (Fin 4) ℝ),
            let M₀ := fun z => Matrix.of (fun k i => M k i z)
            let H₀ := fun z => (G₁ z)⁻¹
            (∀ z ∈ W, (M₀ z)ᵀ * M₀ z = t ^ 2 • G₁ z) →
            (∀ z ∈ W, (G₁ z).PosDef) →
            ContinuousOn G₁ W →
            (∀ δ, ContDiff ℝ 1 (κ δ)) →
            (∀ δ γ x, κ δ (κ γ x) = κ (δ * γ) x) →
            (∀ x ∈ W, ∀ y ∈ W, χ x = χ y ↔ q (α₁ x) = q (α₁ y)) →
            (∀ x ∈ W, ∃ D' : E₄ ≃L[ℝ] F₃, HasFDerivAt χ (D' : E₄ →L[ℝ] F₃) x) →
            ContinuousOn π₀ W →
            MapsTo π₀ W (Ioo ((l : ℝ) - 1) ((l : ℝ) + 2) ×ˢ Set.univ) →
            let Ready := fun (n : ℕ) (w : E₄ → ℍᵣ) (R : Fin 4 → E₄ → ℍᵣ) =>
              (∀ i, MemLp (R i) 2 (volume.restrict U₁)) ∧ MemLp w 2 τ ∧
              (w =ᵐ[volume.restrict U₁] fun z => frame z (raw n (J₀.symm (χ z)))) ∧
              (∑ i, (eLpNorm (R i) 2 (volume.restrict U₁)).toReal) ≤
                16 * (2 : ℝ) * c₁.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E₀) ∧
              ∀ φ : E₄ → ℍᵣ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
                let u := fun i z => fderiv ℝ φ z (e₁ i) + Bc i z * φ z - φ z * Ac n i z
                let g₁ := fun i j z => D₁ z / D₁ 0 * H₀ z j i
                (∀ i, (∫ x, ⟪R i x, φ x⟫_ℝ ∂τ) + (∫ x, ⟪w x, u i x⟫_ℝ ∂τ) = 0) ∧
                (∫ z, ∑ i, ∑ j, g₁ i j z * ⟪R i z, u j z⟫_ℝ ∂τ) = 0
            ∃ (w : ℕ → E₄ → ℍᵣ) (R : ℕ → Fin 4 → E₄ → ℍᵣ), ∀ n, Ready n (w n) (R n) := one_fixed_strip_retains_both_physical_tests_and_its_weighted_cost.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedStripRetainsBothPhysicalTestsAndItsWeightedCost
