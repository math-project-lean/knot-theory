import KnotHolonomy.ProofExecution20261113.OriginalOneChosenLiftWindowAcceptsEveryLaterStrongCorrectionInItsOwnFrame
import KnotHolonomy.ProofExecution20261113.OriginalOneLatePhysicalReferenceWorksOnTheWholeCompactBody

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 195000
set_option maxHeartbeats 1950000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter MeasureTheory Function Bundle Manifold
open scoped _root_.Topology EuclideanSpace Manifold BigOperators ContDiff InnerProductSpace Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization (StrongWithRowsAt)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts (StrongReadAt)
open scoped Bundle ENNReal NNReal
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

open private physical_projection_domains from
  KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers

open private restrict_window from
  KnotHolonomy.ProofExecution20261113.OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence
open OriginalTheAlignedWindowReadsTheSamePhysicalFiberMap
open OriginalHermitianAndDeterminantForceEveryContinuousLiftToBeSpecialUnitary

open private fixed_inverse_rows inverse_in_each_frame from
  KnotHolonomy.ProofExecution20261113.OriginalOneLatePhysicalReferenceWorksOnTheWholeCompactBody
open private tail_offset from
  KnotHolonomy.ProofExecution20261113.OriginalOneChosenLiftWindowAcceptsEveryLaterStrongCorrectionInItsOwnFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenLiftKeepsItsActualBallAndEveryFrozenDenominator

universe u

private theorem restricted_frozen_correction :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let M := Completion.Ambient disk
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (m : ℕ) (τ : ℕ → ℕ) (k : ℕ)
      (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p)
      (D₁ : Set M),
      (∀ n (p : P), p.val ∈ D₁ → H n p = (g (τ n) p).trans (g m p).symm) →
    ∀ (O U : Set X) (q : X → M) (D' : Set M)
      (Fits : ∀ (_ : X) (p : P), (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
      O ⊆ Metric.ball (0 : X) (1/8) →
      let Ω := O ∩ (U ∩ q ⁻¹' D')
      let Ω₁ := O ∩ (U ∩ q ⁻¹' (D' ∩ D₁))
      ∀ Z : X → Matrix2,
        (∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z)) →
        (∀ z ∈ Ω, Z z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
        (∀ z ∈ Ω, ∀ p : P, q z = p.val →
          ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Fits z p F →
            ∀ s, op (Z z) (F s) = F (g m p s)) →
        let B := fun (_ : ℕ) z => star (Z z)
        (∀ z ∈ Ω₁, StrongWithRowsAt 3 z B) ∧
        (∀ n, ∀ z ∈ Ω₁, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ n : ℕ, ∀ z ∈ Ω₁, ∀ (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model),
          (q z = p.val ∧ Fits z p F) → ∀ s,
            op (B n z) (F (g (τ (k + n)) p s)) = F (H (k + n) p s)) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E P X M op g m τ k H D₁ hHratio O U q D' Fits hsmall Ω Ω₁ Z hZ hsu hread B
  have hΩ : Ω₁ ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩
  have hone : Ω ⊆ Metric.ball (0 : X) 1 :=
    fun _ hz => (hsmall.trans (Metric.ball_subset_ball (by norm_num))) hz.1
  obtain ⟨hB, hBsu⟩ := fixed_inverse_rows Ω hone Z hZ hsu
  refine ⟨fun z hz => hB z (hΩ hz), fun n z hz => hBsu n z (hΩ hz), ?_⟩
  intro n z hz p F hrel s
  have hval : q z = p.val := hrel.1
  have hmem : q z ∈ D₁ := hz.2.2.2
  have hpD : p.val ∈ D₁ := hval ▸ hmem
  have hinv := inverse_in_each_frame F (g m p) (Z z) (hsu z (hΩ hz))
    (hread z (hΩ hz) p hval F hrel.2) (g (τ (k + n)) p s)
  exact hinv.trans (congrArg (fun e : E.Fiber p ≃L[ℂ] E.Fiber p => F (e s))
    (hHratio (k + n) p hpD).symm)

theorem the_chosen_window_keeps_the_normalized_ball :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (x : ℕ → S.Configuration),
    let basis₄ := S4StereographicMetric.basis
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    ∀ (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) →
    ∀ p₀ : M, Lift Φ g p₀ →
    ∃ (D : Set M) (d : ℕ), IsOpen D ∧ p₀ ∈ D ∧
      ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop → (∀ n, d ≤ τ n) →
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (O : Set X) (Y : ℕ → X → Matrix2) (b f₀ : Fin 4 → ℕ → X → Matrix2),
        let Rel := fun (z : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p F
        SameOriginalChartRows S x i R Aloc ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) ∧
        (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
        (∀ z ∈ O, ∀ j, StrongReadAt 3 z (b j)) ∧
        (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + b j n z * Y n z =
          Y n z * f₀ j n z) ∧
        (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
          f₀ j n z = matrixRead (t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z))) ∧
        (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ᵐ z ∂(volume : Measure X).restrict O,
          ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Rel z p F) ∧
        (∀ n, ∀ z ∈ O, ∀ p F, Rel z p F → ∀ s,
          op (Y n z) (F s) = F (g (τ n) p s)) ∧
        ∀ D' : Set M, IsOpen D' → D' ⊆ D →
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D')
          IsOpen Ω ∧ ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
          ∀ (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (B : ℕ → X → Matrix2),
            (∀ z ∈ Ω, StrongWithRowsAt 3 z B) →
            (∀ n, ∀ z ∈ Ω, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ n, ∀ z ∈ Ω, ∀ p F, Rel z p F → ∀ s,
              op (B n z) (F (g (τ (σ n)) p s)) = F (H n p s)) →
            ∀ y ∈ D', Lift (Φ ∘ τ ∘ σ) H y := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V I C χ op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro ctr M proj valid₀ x basis₄ Lift
    Φ g hH hDet p₀ hlift
  obtain ⟨i, R, A, L₀, t, α, U, O, d, hp, hU, hcl, hrows, hcomp,
    hO, hsmall, ht, hα, hball, Y, c, f, hf, hY, hc, heq, hfr, hread⟩ := hlift
  refine ⟨U, d, hU, hp, ?_⟩
  intro τ hτ hd
  let r := fun n => τ n - d
  obtain ⟨hr, hseq⟩ := tail_offset d τ hτ hd
  have hphysical (n : ℕ) (z : X) (hz : z ∈ O) (p : P)
      (hpz : proj i (α z) = p.val) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
      (hF : Frame i (α z) p F) (s : E.Fiber p) :
      op (Y (r n) z) (F s) = F (g (τ n) p s) :=
    (hread (r n) z hz p hpz F hF s).trans (congrArg (fun k => F (g k p s)) (hseq n))
  refine ⟨i, R, A, L₀, t, α, O, Y ∘ r, (fun j => c j ∘ r), (fun j n z => matrixRead (f (r n) j z)),
    hrows, ht, hα, hball, hO, hsmall, hcomp, fun n => hY (r n),
    (fun z hz j => reindexRead (hc z hz j) r (Or.inr hr)), (fun n => heq (r n)),
    ?_, ?_, ?_, fun n z hz p F h => hphysical n z hz p h.1 F h.2, ?_⟩
  · intro n
    filter_upwards [hf (r n)] with z hz
    intro j
    exact congrArg (fun v : V => matrixRead v) ((hz j).trans (congrArg
      (fun k => t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • A (Φ k) l (α z)) (hseq n)))
  · intro n
    have hcont : ∀ z ∈ O, ContDiffAt ℝ 1 (Y (r n)) z := by
      intro z hz
      obtain ⟨D, hD, hzD, hcd⟩ := (hY (r n) z hz).1
      exact (hcd 0).contDiffAt (hD.mem_nhds hzD)
    have hactual : ∀ᵐ z ∂(volume : Measure X).restrict O,
        ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
          ∀ s, op (Y (r n) z) (F s) = F (g (τ n) p s) := by
      filter_upwards [hfr, ae_restrict_mem hO.measurableSet] with z h hz
      obtain ⟨p, hpz, F, hF⟩ := h
      exact ⟨p, F, hphysical n z hz p hpz F hF⟩
    exact ((hermitian_and_determinant_force_every_continuous_lift_to_be_special_unitary
      S g hH hDet).2 O hO (τ n) (Y (r n)) hcont hactual).1
  · filter_upwards [hfr] with z h
    obtain ⟨p, hpz, F, hF⟩ := h
    exact ⟨p, F, hpz, hF⟩
  intro D' hD hDU Ω
  let V₀ := α ⁻¹' valid₀ i
  let q := proj i ∘ α
  obtain ⟨hu, hproj⟩ := physical_projection_domains S i
  have hv : IsOpen V₀ := hu.preimage α.continuous
  have hmaps : MapsTo α V₀ (valid₀ i) := fun _ hz => hz
  have hq : ContinuousOn q V₀ := hproj.comp α.continuous.continuousOn hmaps
  obtain ⟨hopen, hcompact, hΩ, hZ⟩ :=
    restrict_window U D' O V₀ q hU hcl hD hO hv hq hcomp
  refine ⟨hΩ, ?_⟩
  intro σ hσ H B hB hsu hactB y hy
  have hOO : Ω ⊆ O := inter_subset_left
  have hone : Ω ⊆ Metric.ball (0 : X) 1 :=
    (hOO.trans hsmall).trans (Metric.ball_subset_ball (by norm_num))
  have hflat : (volume : Measure X).restrict Ω ≤ (volume : Measure X).restrict O :=
    Measure.restrict_mono hOO le_rfl
  let ρ := r ∘ σ
  have hρ : Tendsto ρ atTop atTop := hr.comp hσ
  let Y' := Y ∘ ρ
  let c' := fun j => c j ∘ ρ
  let f' := fun j n z => matrixRead (f (ρ n) j z)
  obtain ⟨hmul, hcoeff, hrow, _, _, hact, _⟩ :=
    the_aligned_window_reads_the_same_physical_fiber_map.{u} 3 Ω hΩ hone B Y' c' f'
      hB hsu (fun n z hz => hY (ρ n) z (hOO hz))
      (fun z hz j => reindexRead (hc z (hOO hz) j) ρ (Or.inr hρ))
      (fun n z hz => heq (ρ n) z (hOO hz))
  refine ⟨i, R, A, L₀, t, α, D' ∩ U, Ω, 0, ⟨hy, hDU hy⟩, hopen, hcompact,
    hrows, hZ, hΩ, hOO.trans hsmall, ht, hα, hball,
    (fun n z => B n z * Y' n z),
    (fun j n z => (B n z * c' j n z - fderiv ℝ (B n) z (basis₄ j)) * star (B n z)),
    f ∘ ρ, ?_, hmul, hcoeff, hrow, ae_mono hflat hfr, ?_⟩
  · intro n
    filter_upwards [hf (ρ n)] with z hz
    intro j
    have hk : d + ρ n = τ (σ (0 + n)) := by
      rw [Nat.zero_add]
      exact hseq (σ n)
    exact (hz j).trans (congrArg
      (fun k => t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • A (Φ k) l (α z)) hk)
  · intro n z hz p hpz F hF s
    have hh := hact (E.Fiber p) F n z (g (τ (σ n)) p) (H n p)
      (hphysical (σ n) z (hOO hz) p hpz F hF)
      (hactB n z hz p F ⟨hpz, hF⟩) s
    exact hh.trans (congrArg (fun k => F (H k p s)) (Nat.zero_add n).symm)

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let X := Model 4
    let V := ASDAdjoint.AdjointModel
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let Tr := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : X) =>
        (Tr a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : X) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let Frame := fun (i : I) (y : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (F v) =
          F (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    letI : MeasurableSpace P := borel _
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let M := Completion.Ambient disk
    let proj := fun i : I => Sum.elim (fun a : P => fun y : X => ((χ a).symm y).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let valid₀ := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (x : ℕ → S.Configuration),
    let basis₄ := S4StereographicMetric.basis
    let Lift := fun (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M) =>
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (Uloc : Set M) (O : Set X) (Nloc : ℕ),
        let b₀ := ctr i
        let W := Metric.ball b₀ R
        let seq := fun n : ℕ => Nloc + n
        p₀ ∈ Uloc ∧ IsOpen Uloc ∧ IsCompact (closure Uloc) ∧ SameOriginalChartRows S x i R Aloc ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ Uloc →
          let Y₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Y₀ ∧ (proj i ∘ α) '' Y₀ = Z ∧ Y₀ ⊆ O) ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm b₀ + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ W ∧
        ∃ (Y : ℕ → X → Matrix2) (c : Fin 4 → ℕ → X → Matrix2) (f : ℕ → Fin 4 → X → V),
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
            f n j z = t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (seq n)) l (α z)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + c j n z * Y n z =
            Y n z * matrixRead (f n j z)) ∧
          (∀ᵐ z ∂(volume : Measure X).restrict O,
            ∃ p : P, proj i (α z) = p.val ∧ ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F) ∧
          (∀ n, ∀ z ∈ O, ∀ p : P, proj i (α z) = p.val →
            ∀ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α z) p F →
              ∀ s, op (Y n z) (F s) = F (g (seq n) p s))
    ∀ (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p v w, E.Hermitian p (g n p v) (g n p w) = E.Hermitian p v w) →
    (∀ n p v w, E.Determinant p (g n p v) (g n p w) = E.Determinant p v w) →
    ∀ p₀ : M, Lift Φ g p₀ →
    ∃ (D : Set M) (d : ℕ), IsOpen D ∧ p₀ ∈ D ∧
      ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop → (∀ n, d ≤ τ n) →
      ∃ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X) (t : ℝ) (α : X ≃ₜ X)
        (O : Set X) (Y : ℕ → X → Matrix2) (b f₀ : Fin 4 → ℕ → X → Matrix2),
        let Rel := fun (z : X) (p : P) (F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p F
        SameOriginalChartRows S x i R Aloc ∧
        0 < t ∧ (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) ∧
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R ∧
        IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1/8) ∧
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) ∧
        (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n)) ∧
        (∀ z ∈ O, ∀ j, StrongReadAt 3 z (b j)) ∧
        (∀ n, ∀ z ∈ O, ∀ j, fderiv ℝ (Y n) z (basis₄ j) + b j n z * Y n z =
          Y n z * f₀ j n z) ∧
        (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
          f₀ j n z = matrixRead (t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z))) ∧
        (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        (∀ᵐ z ∂(volume : Measure X).restrict O,
          ∃ p : P, ∃ F : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Rel z p F) ∧
        (∀ n, ∀ z ∈ O, ∀ p F, Rel z p F → ∀ s,
          op (Y n z) (F s) = F (g (τ n) p s)) ∧
        ∀ D' : Set M, IsOpen D' → D' ⊆ D →
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' D')
          IsOpen Ω ∧ ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
          ∀ (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (B : ℕ → X → Matrix2),
            (∀ z ∈ Ω, StrongWithRowsAt 3 z B) →
            (∀ n, ∀ z ∈ Ω, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ n, ∀ z ∈ Ω, ∀ p F, Rel z p F → ∀ s,
              op (B n z) (F (g (τ (σ n)) p s)) = F (H n p s)) →
            ∀ y ∈ D', Lift (Φ ∘ τ ∘ σ) H y := the_chosen_window_keeps_the_normalized_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenLiftKeepsItsActualBallAndEveryFrozenDenominator
