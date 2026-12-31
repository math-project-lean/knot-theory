import KnotHolonomy.ProofExecution20261113.OriginalOneChosenLiftWindowAcceptsEveryLaterStrongCorrectionInItsOwnFrame
import KnotHolonomy.ProofExecution20261113.OriginalEveryOpenPhysicalSeamCanUseItsOwnLatePrefixAndCompactSubwindow
import KnotHolonomy.ProofExecution20261113.OriginalTheChosenLiftKeepsItsActualBallAndEveryFrozenDenominator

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
open private tail_offset from
  KnotHolonomy.ProofExecution20261113.OriginalOneChosenLiftWindowAcceptsEveryLaterStrongCorrectionInItsOwnFrame
open OriginalOneChosenLiftWindowAcceptsEveryLaterStrongCorrectionInItsOwnFrame
open OriginalEveryOpenPhysicalSeamCanUseItsOwnLatePrefixAndCompactSubwindow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLateEndRowInEachChosenBodyFrameSufficesForTheEntireSeam

universe u

private theorem compact_inside_chosen_window
    {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    (D V : Set M) (p : M) (hV : IsOpen V) (hp : p ∈ V) (hVD : V ⊆ D)
    (O A : Set (Model 4)) (q : Model 4 → M)
    (hc : ∀ K : Set M, IsCompact K → K ⊆ D →
      IsCompact (A ∩ q ⁻¹' K) ∧ q '' (A ∩ q ⁻¹' K) = K ∧ A ∩ q ⁻¹' K ⊆ O) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ D ∧
      IsCompact (closure (O ∩ (A ∩ q ⁻¹' U))) ∧
      closure (O ∩ (A ∩ q ⁻¹' U)) ⊆ O ∩ (A ∩ q ⁻¹' V) := by
  obtain ⟨U, hU, hpU, hcl, hK⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hV
      (singleton_subset_iff.mpr hp)
  have hUD : U ⊆ D := subset_closure.trans (hcl.trans hVD)
  obtain ⟨hcomp, _, hsmall⟩ := hc (closure U) hK (hcl.trans hVD)
  have hsub : O ∩ (A ∩ q ⁻¹' U) ⊆ A ∩ q ⁻¹' closure U := by
    intro z hz
    exact ⟨hz.2.1, subset_closure hz.2.2⟩
  have hclosed := closure_minimal hsub hcomp.isClosed
  refine ⟨U, hU, hpU (mem_singleton p), hUD,
    hcomp.of_isClosed_subset isClosed_closure hclosed, ?_⟩
  intro z hz
  have hzK := hclosed hz
  exact ⟨hsmall hzK, hzK.1, hcl hzK.2⟩

theorem one_late_end_row_in_each_chosen_body_frame_suffices_for_the_entire_seam :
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
    ∀ (Φ : ℕ → ℕ) (F G₁ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p x y, E.Hermitian p (F n p x) (F n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (F n p x) (F n p y) = E.Determinant p x y) →
    (∀ n p x y, E.Hermitian p (G₁ n p x) (G₁ n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (G₁ n p x) (G₁ n p y) = E.Determinant p x y) →
    ∀ a : P → ℝ,
    ∀ C₀ : Set M, IsCompact C₀ → (∀ p ∈ C₀, Lift Φ F p) →
    (∀ p₀ ∈ C₀, ∃ D : Set M, IsOpen D ∧ p₀ ∈ D ∧ ∀ p : P, p.val ∈ D → a p = 0) →
    ∀ C : Set M, IsCompact C →
    (∀ p₀ ∈ C, Lift Φ F p₀) →
    (∀ p₀ ∈ C, ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X)
        (t : ℝ) (α : X ≃ₜ X) (O : Set X),
        SameOriginalChartRows S x i R Aloc → 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        let Rel := fun (z : X) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p A
        (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p A, Rel z p A) →
        ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ w : X → ℝ, ContDiffOn ℝ ∞ w Ω ∧ (∀ z ∈ Ω, w z ∈ Icc (0 : ℝ) 1) ∧
            (∀ z ∈ Ω, ∀ p A, Rel z p A → w z = a p) ∧
            ∃ k : ℕ, ∀ τ : ℕ → ℕ, StrictMono τ → (∀ n, k ≤ τ n) →
              ∃ (Z : ℕ → X → Matrix2) (c g : Fin 4 → ℕ → X → Matrix2),
                (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
                (∀ z ∈ Ω, ∀ j, StrongReadAt 3 z (c j)) ∧
                (∀ n, ∀ z ∈ Ω, ∀ j, fderiv ℝ (Z n) z (basis₄ j) + c j n z * Z n z =
                  Z n z * g j n z) ∧
                (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
                  g j n z = matrixRead (t • ∑ l : Fin 4,
                    (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z))) ∧
                (∀ n, ∀ z ∈ Ω, Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ n, ∀ z ∈ Ω, ∀ p A, Rel z p A → ∀ s,
                  op (Z n z) (A s) = A (G₁ (τ n) p s))) →
    ∀ d₀ : ℕ, ∀ s : ℕ → ℕ, StrictMono s →
    ∃ v : ℕ → ℕ, StrictMono v ∧ (∀ n, ∃ i, d₀ ≤ i ∧ v n = s i) ∧
    ∃ (m : ℕ) (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      (∀ n p v w, E.Hermitian p (H n p v) (H n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (H n p v) (H n p w) = E.Determinant p v w) ∧
      (∀ n p, a p = 0 → H n p = (F (v (m+n)) p).trans (F (v m) p).symm) ∧
      (∀ n p, a p = 1 → H n p = (G₁ (v (m+n)) p).trans (G₁ (v m) p).symm) ∧
      (∀ p, H 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      ∀ ρ : ℕ → ℕ, Tendsto ρ atTop atTop →
        ∀ p ∈ C₀ ∪ C, Lift (fun n => Φ (v (m + ρ n))) (H ∘ ρ) p := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P X V I charts χ op Tr obs Frame
  let _ : MeasurableSpace P := borel _
  intro ctr M proj valid₀ x basis₄ Lift
    Φ F G₁ hF₁ hF₂ hG₁ hG₂ a C₀ hC₀ hLift hnear
    C hC hbody hEnd d₀ s hs
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model 4) M
  refine every_open_physical_seam_can_use_its_own_late_prefix_and_compact_subwindow
    S x Φ F G₁ hF₁ hF₂ hG₁ hG₂ a C₀ hC₀ hLift hnear C hC ?_ d₀ s hs
  intro p₀ hp₀
  obtain ⟨D, d, hD, hpD, chooseBody⟩ :=
    OriginalTheChosenLiftKeepsItsActualBallAndEveryFrozenDenominator.the_chosen_window_keeps_the_normalized_ball
      S x Φ F hF₁ hF₂ p₀ (hbody p₀ hp₀)
  let seq := fun n : ℕ => d + n
  have hseq : StrictMono seq := fun _ _ h => Nat.add_lt_add_left h d
  obtain ⟨i, R, Aloc, L₀, t, α, O, Y, b, f₀, hrows, ht, hα, hball, hO, hsmall,
    hcompact, hY, hb, heq, hf, hsu, hframe, hact, transfer⟩ :=
    chooseBody seq hseq.tendsto_atTop (fun n => Nat.le_add_right d n)
  let Rel := fun (z : X) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
    proj i (α z) = p.val ∧ Frame i (α z) p A
  obtain ⟨V₁, hV₁, hpV, hVD, w, hw, hwI, hwa, k, late⟩ :=
    hEnd p₀ hp₀ D hD hpD i R Aloc L₀ t α O hrows ht hα hball hO hsmall hcompact hframe
  let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
  have hΩ : IsOpen Ω := (transfer V₁ hV₁ hVD).1
  have hΩO : Ω ⊆ O := inter_subset_left
  obtain ⟨U, hU, hpU, hUD, hcl, hinside⟩ :=
    compact_inside_chosen_window D V₁ p₀ hV₁ hpV hVD O
      (α ⁻¹' valid₀ i) (proj i ∘ α) hcompact
  let Ω' := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' U)
  have hΩ' : IsOpen Ω' := (transfer U hU hUD).1
  have hsub : Ω' ⊆ Ω := subset_closure.trans hinside
  refine ⟨U, hU, hpU, max k d, ?_⟩
  intro htest hmono hbound
  have hk (n : ℕ) : k ≤ htest n := (le_max_left k d).trans (hbound n)
  have hd (n : ℕ) : d ≤ htest n := (le_max_right k d).trans (hbound n)
  obtain ⟨Z, c, g, hZ, hc, heqZ, hg, hsuZ, hactZ⟩ := late htest hmono hk
  let r := fun n => htest n - d
  obtain ⟨hr, hoff⟩ := tail_offset d htest hmono.tendsto_atTop hd
  have hidx (n : ℕ) : seq (r n) = htest n := hoff n
  let raw := fun (n : ℕ) (j : Fin 4) (z : X) =>
    matrixRead (t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • Aloc (Φ (htest n)) l (α z))
  refine ⟨Ω, Ω', Y ∘ r, Z, (fun j => b j ∘ r), c, (fun j => f₀ j ∘ r),
    g, raw, w, Rel, ⟨hΩ, hΩO.trans hsmall, hcl, hinside⟩,
    ?_, ?_, ?_, ?_, ?_, hg, ⟨hΩ', hw.mono hsub, fun z hz => hwI z (hsub hz)⟩,
    ?_, ?_⟩
  · intro z hz j
    exact ⟨reindexRead (hb z (hΩO hz) j) r (Or.inr hr), hc z hz j⟩
  · intro n z hz
    exact ⟨hY (r n) z (hΩO hz), hZ n z hz⟩
  · intro n z hz
    exact ⟨hsu (r n) z (hΩO hz), hsuZ n z hz⟩
  · intro n z hz j
    exact ⟨heq (r n) z (hΩO hz) j, heqZ n z hz j⟩
  · intro n
    filter_upwards [hf (r n)] with z hz
    intro j
    exact (hz j).trans (congrArg (fun k' => matrixRead (t • ∑ l : Fin 4,
      (L₀ (basis₄ j)).ofLp l • Aloc (Φ k') l (α z))) (hidx n))
  · intro z hz p A hrel
    have hzΩ := hsub hz
    refine ⟨hwa z hzΩ p A hrel, ?_⟩
    intro n v
    refine ⟨?_, hactZ n z hzΩ p A hrel v⟩
    exact (hact (r n) z (hΩO hzΩ) p A hrel v).trans
      (congrArg (fun m => A (F m p v)) (hidx n))
  · intro σ hσ H B hB hsuB hBact y hy
    have hρ : Tendsto (r ∘ σ) atTop atTop := hr.comp hσ
    have hact' : ∀ n, ∀ z ∈ Ω', ∀ p A, Rel z p A → ∀ v,
        op (B n z) (A (F (seq ((r ∘ σ) n)) p v)) = A (H n p v) := by
      intro n z hz p A hrel v
      rw [Function.comp_apply, hidx]
      exact hBact n z hz p A hrel v
    have hseq' : Φ ∘ seq ∘ (r ∘ σ) = Φ ∘ htest ∘ σ := by
      funext n
      exact congrArg Φ (hidx (σ n))
    have hresult : Lift (Φ ∘ seq ∘ (r ∘ σ)) H y :=
      (transfer U hU hUD).2 (r ∘ σ) hρ H B hB hsuB hact' y hy
    rw [hseq'] at hresult
    exact hresult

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
    ∀ (Φ : ℕ → ℕ) (F G₁ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p x y, E.Hermitian p (F n p x) (F n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (F n p x) (F n p y) = E.Determinant p x y) →
    (∀ n p x y, E.Hermitian p (G₁ n p x) (G₁ n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (G₁ n p x) (G₁ n p y) = E.Determinant p x y) →
    ∀ a : P → ℝ,
    ∀ C₀ : Set M, IsCompact C₀ → (∀ p ∈ C₀, Lift Φ F p) →
    (∀ p₀ ∈ C₀, ∃ D : Set M, IsOpen D ∧ p₀ ∈ D ∧ ∀ p : P, p.val ∈ D → a p = 0) →
    ∀ C : Set M, IsCompact C →
    (∀ p₀ ∈ C, Lift Φ F p₀) →
    (∀ p₀ ∈ C, ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ (i : I) (R : ℝ) (Aloc : ℕ → Fin 4 → X → V) (L₀ : X ≃L[ℝ] X)
        (t : ℝ) (α : X ≃ₜ X) (O : Set X),
        SameOriginalChartRows S x i R Aloc → 0 < t →
        (∀ z, α z = L₀ (L₀.symm (ctr i) + t • z)) →
        α '' Metric.closedBall (0 : X) 1 ⊆ Metric.ball (ctr i) R →
        IsOpen O → O ⊆ Metric.ball (0 : X) (1/8) →
        (∀ Z : Set M, IsCompact Z → Z ⊆ D →
          let Z₀ := (α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' Z
          IsCompact Z₀ ∧ (proj i ∘ α) '' Z₀ = Z ∧ Z₀ ⊆ O) →
        let Rel := fun (z : X) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
          proj i (α z) = p.val ∧ Frame i (α z) p A
        (∀ᵐ z ∂(volume : Measure X).restrict O, ∃ p A, Rel z p A) →
        ∃ V₁ : Set M, IsOpen V₁ ∧ p₀ ∈ V₁ ∧ V₁ ⊆ D ∧
          let Ω := O ∩ ((α ⁻¹' valid₀ i) ∩ (proj i ∘ α) ⁻¹' V₁)
          ∃ w : X → ℝ, ContDiffOn ℝ ∞ w Ω ∧ (∀ z ∈ Ω, w z ∈ Icc (0 : ℝ) 1) ∧
            (∀ z ∈ Ω, ∀ p A, Rel z p A → w z = a p) ∧
            ∃ k : ℕ, ∀ τ : ℕ → ℕ, StrictMono τ → (∀ n, k ≤ τ n) →
              ∃ (Z : ℕ → X → Matrix2) (c g : Fin 4 → ℕ → X → Matrix2),
                (∀ n, ∀ z ∈ Ω, StrongWithRowsAt 3 z (fun _ => Z n)) ∧
                (∀ z ∈ Ω, ∀ j, StrongReadAt 3 z (c j)) ∧
                (∀ n, ∀ z ∈ Ω, ∀ j, fderiv ℝ (Z n) z (basis₄ j) + c j n z * Z n z =
                  Z n z * g j n z) ∧
                (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1/4)), ∀ j,
                  g j n z = matrixRead (t • ∑ l : Fin 4,
                    (L₀ (basis₄ j)).ofLp l • Aloc (Φ (τ n)) l (α z))) ∧
                (∀ n, ∀ z ∈ Ω, Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
                (∀ n, ∀ z ∈ Ω, ∀ p A, Rel z p A → ∀ s,
                  op (Z n z) (A s) = A (G₁ (τ n) p s))) →
    ∀ d₀ : ℕ, ∀ s : ℕ → ℕ, StrictMono s →
    ∃ v : ℕ → ℕ, StrictMono v ∧ (∀ n, ∃ i, d₀ ≤ i ∧ v n = s i) ∧
    ∃ (m : ℕ) (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      (∀ n p v w, E.Hermitian p (H n p v) (H n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (H n p v) (H n p w) = E.Determinant p v w) ∧
      (∀ n p, a p = 0 → H n p = (F (v (m+n)) p).trans (F (v m) p).symm) ∧
      (∀ n p, a p = 1 → H n p = (G₁ (v (m+n)) p).trans (G₁ (v m) p).symm) ∧
      (∀ p, H 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      ∀ ρ : ℕ → ℕ, Tendsto ρ atTop atTop →
        ∀ p ∈ C₀ ∪ C, Lift (fun n => Φ (v (m + ρ n))) (H ∘ ρ) p := one_late_end_row_in_each_chosen_body_frame_suffices_for_the_entire_seam.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneLateEndRowInEachChosenBodyFrameSufficesForTheEntireSeam
