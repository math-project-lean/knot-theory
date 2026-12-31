import KnotHolonomy.ProofExecution20261113.OriginalCountableCoreCoverHasItsCompactNormalizedOverlapFibers
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
import KnotHolonomy.ProofExecution20261113.OriginalOneReadingOnEachIndividualWindowGivesTheSameContinuousGauge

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

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence

universe u

private theorem simultaneous_tail (N : ℕ) (τ : ℕ → ℕ)
    (hτ : Tendsto τ atTop atTop) (Q : ℕ → Prop) (hQ : ∀ᶠ n in atTop, Q n) :
    ∃ (d : ℕ) (r : ℕ → ℕ), Tendsto r atTop atTop ∧
      (∀ n, N + r n = τ (d + n)) ∧ ∀ n, Q (d + n) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 ((hτ.eventually (eventually_ge_atTop N)).and hQ)
  let r := fun n : ℕ => τ (d + n) - N
  have htail (n : ℕ) : N ≤ τ (d + n) ∧ Q (d + n) :=
    hd _ (Nat.le_add_right d n)
  refine ⟨d, r, ?_, fun n => Nat.add_sub_of_le (htail n).1, fun n => (htail n).2⟩
  refine tendsto_atTop.2 fun k => ?_
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hτ.eventually (eventually_ge_atTop (k + N)))
  refine eventually_atTop.2 ⟨m, ?_⟩
  intro n hn
  have hk : k + N ≤ τ (d + n) := hm (d + n) (hn.trans (Nat.le_add_left n d))
  change k ≤ τ (d + n) - N
  omega

private theorem restrict_window {T : Type u} {X : Type}
    [TopologicalSpace T] [TopologicalSpace X]
    (U D : Set T) (O A : Set X) (q : X → T)
    (hU : IsOpen U) (hcl : IsCompact (closure U)) (hD : IsOpen D)
    (hO : IsOpen O) (hA : IsOpen A) (hq : ContinuousOn q A)
    (hcomp : ∀ Z : Set T, IsCompact Z → Z ⊆ U →
      let Y₀ := A ∩ q ⁻¹' Z
      IsCompact Y₀ ∧ q '' Y₀ = Z ∧ Y₀ ⊆ O) :
    IsOpen (D ∩ U) ∧ IsCompact (closure (D ∩ U)) ∧
      IsOpen (O ∩ (A ∩ q ⁻¹' D)) ∧
      ∀ Z : Set T, IsCompact Z → Z ⊆ D ∩ U →
        let Y₀ := A ∩ q ⁻¹' Z
        IsCompact Y₀ ∧ q '' Y₀ = Z ∧ Y₀ ⊆ O ∩ (A ∩ q ⁻¹' D) := by
  have hsub : D ∩ U ⊆ U := inter_subset_right
  refine ⟨hD.inter hU, hcl.of_isClosed_subset isClosed_closure (closure_mono hsub),
    hO.inter (hq.isOpen_inter_preimage hA hD), ?_⟩
  intro Z hK hZU
  have old := hcomp Z hK (hZU.trans hsub)
  exact ⟨old.1, old.2.1, fun _ hz => ⟨old.2.2 hz, hz.1, (hZU hz.2).1⟩⟩

theorem every_eventual_physical_lift_is_local_and_survives_the_same_subsequence :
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
    ∀ (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M),
      Lift Φ g p₀ →
      ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ g' : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ᶠ n in atTop, ∀ p : P, p.val ∈ D → g' n p = g (τ n) p) →
        Lift (Φ ∘ τ) g' p₀ := by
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
    Φ g p₀ hlift τ hτ D hD hpD g' hagree
  obtain ⟨i, R, A, L₀, t, α, U, O, N, hp, hU, hcl, hrows, hcomp,
    hO, hsmall, ht, hα, hball, Y, c, f, hf, hY, hc, heq, hfr, hread⟩ := hlift
  obtain ⟨d, r, hr, hseq, htail⟩ := simultaneous_tail N τ hτ
    (fun n => ∀ p : P, p.val ∈ D → g' n p = g (τ n) p) hagree
  let B := α ⁻¹' valid₀ i
  let q := proj i ∘ α
  let O' := O ∩ (B ∩ q ⁻¹' D)
  obtain ⟨hu, hproj⟩ := physical_projection_domains S i
  have hB : IsOpen B := hu.preimage α.continuous
  have hmaps : MapsTo α B (valid₀ i) := fun _ hz => hz
  have hq : ContinuousOn q B := hproj.comp α.continuous.continuousOn hmaps
  obtain ⟨hDU, hcompact, hopen, hZ⟩ :=
    restrict_window U D O B q hU hcl hD hO hB hq hcomp
  have hOO : O' ⊆ O := inter_subset_left
  have hflat : (volume : Measure X).restrict O' ≤ (volume : Measure X).restrict O :=
    Measure.restrict_mono hOO le_rfl
  refine ⟨i, R, A, L₀, t, α, D ∩ U, O', d, ⟨hpD, hp⟩, hDU, hcompact,
    hrows, hZ, hopen, hOO.trans hsmall, ht, hα, hball, Y ∘ r, (fun j => c j ∘ r),
    f ∘ r, ?_, (fun n z hz => hY (r n) z (hOO hz)), ?_,
    (fun n z hz => heq (r n) z (hOO hz)), ae_mono hflat hfr, ?_⟩
  · intro n
    filter_upwards [hf (r n)] with z hz
    intro j
    exact (hz j).trans (congrArg
      (fun k => t • ∑ l : Fin 4, (L₀ (basis₄ j)).ofLp l • A (Φ k) l (α z)) (hseq n))
  · intro z hz j
    exact reindexRead (hc z (hOO hz) j) r (Or.inr hr)
  · intro n z hz p hpz F hF s
    have hpd : p.val ∈ D := hpz ▸ (show proj i (α z) ∈ D from hz.2.2)
    have hmap : g (N + r n) p = g' (d + n) p :=
      (congrArg (fun k => g k p) (hseq n)).trans (htail n p hpd).symm
    exact (hread (r n) z (hOO hz) p hpz F hF s).trans
      (congrArg (fun e : E.Fiber p ≃L[ℂ] E.Fiber p => F (e s)) hmap)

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
    ∀ (Φ : ℕ → ℕ) (g : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (p₀ : M),
      Lift Φ g p₀ →
      ∀ τ : ℕ → ℕ, Tendsto τ atTop atTop →
      ∀ D : Set M, IsOpen D → p₀ ∈ D →
      ∀ g' : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
        (∀ᶠ n in atTop, ∀ p : P, p.val ∈ D → g' n p = g (τ n) p) →
        Lift (Φ ∘ τ) g' p₀ := every_eventual_physical_lift_is_local_and_survives_the_same_subsequence.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence
