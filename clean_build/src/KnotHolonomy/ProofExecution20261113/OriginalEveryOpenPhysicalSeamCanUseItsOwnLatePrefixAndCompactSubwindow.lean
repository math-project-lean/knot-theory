import KnotHolonomy.ProofExecution20261113.OriginalPointwiseLatePairsAlreadyGlueOnTheEntireCompactPhysicalSeam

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
open OriginalPointwiseLatePairsAlreadyGlueOnTheEntireCompactPhysicalSeam

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOpenPhysicalSeamCanUseItsOwnLatePrefixAndCompactSubwindow

universe u

theorem every_open_physical_seam_can_use_its_own_late_prefix_and_compact_subwindow :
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
    (∀ p₀ ∈ C, ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧ ∃ k : ℕ,
      ∀ htest : ℕ → ℕ, StrictMono htest → (∀ n, k ≤ htest n) →
        ∃ (O D : Set X) (Y Z : ℕ → X → Matrix2) (b c f g : Fin 4 → ℕ → X → Matrix2)
          (raw : ℕ → Fin 4 → X → Matrix2) (w : X → ℝ)
          (Rel : X → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
          (IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1 / 8) ∧
            IsCompact (closure D) ∧ closure D ⊆ O) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (b j) ∧ StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n) ∧
            StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ n, ∀ z ∈ O, ∀ j,
            fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) + b j n z * Y n z =
              Y n z * f j n z ∧
            fderiv ℝ (Z n) z (EuclideanSpace.single j (1 : ℝ)) + c j n z * Z n z =
              Z n z * g j n z) ∧
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
            ∀ j, f j n z = raw n j z) ∧
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
            ∀ j, g j n z = raw n j z) ∧
          (IsOpen D ∧ ContDiffOn ℝ ∞ w D ∧
            (∀ z ∈ D, w z ∈ Icc (0 : ℝ) 1)) ∧
          (∀ z ∈ D, ∀ p A, Rel z p A → w z = a p ∧
            ∀ n s, op (Y n z) (A s) = A (F (htest n) p s) ∧ op (Z n z) (A s) = A (G₁ (htest n) p s)) ∧
          (∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
            ∀ (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (B : ℕ → X → Matrix2),
            (∀ z ∈ D, StrongWithRowsAt 3 z B) →
            (∀ n, ∀ z ∈ D, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ n, ∀ z ∈ D, ∀ p A, Rel z p A → ∀ s,
              op (B n z) (A (F (htest (σ n)) p s)) = A (H n p s)) →
            ∀ y ∈ U, Lift (Φ ∘ htest ∘ σ) H y)) →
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
    C hC hlocal d₀ s hs
  obtain ⟨r, hr, htail⟩ :=
    pointwise_late_pairs_already_glue_on_the_entire_compact_physical_seam
      S x Φ F G₁ hF₁ hF₂ hG₁ hG₂ a C₀ hC₀ hLift hnear C hC (by
        intro p hp
        obtain ⟨U, hU, hmem, k, hk⟩ := hlocal p hp
        refine ⟨U, hU, hmem, k, ?_⟩
        intro htest hmono hbound
        obtain ⟨O, D, Y, Z, b, c, f, g, raw, w, Rel, hwin, hread, hfix, hu, hrow,
          hf, hg, hw, hrel, consume⟩ := hk htest hmono hbound
        have hD : D ⊆ interior (closure D) := interior_maximal subset_closure hw.1
        exact ⟨O, closure D, D, Y, Z, b, c, f, g, raw, w, Rel, hwin, hD, hread,
          hfix, hu, hrow, hf, hg, hw, hrel, consume⟩) s hs
  let τ := fun n : ℕ => d₀ + n
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_left h d₀
  obtain ⟨H, hHerm, hDet, hzero, hone, hid, N, hN⟩ := htail τ hτ
  refine ⟨s ∘ r ∘ τ, hs.comp (hr.comp hτ), ?_, N, H N, hHerm N, hDet N,
    hzero N, hone N, hid N, hN N le_rfl⟩
  intro n
  exact ⟨r (τ n), (Nat.le_add_right d₀ n).trans (hr.id_le (τ n)), rfl⟩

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
    (∀ p₀ ∈ C, ∃ U : Set M, IsOpen U ∧ p₀ ∈ U ∧ ∃ k : ℕ,
      ∀ htest : ℕ → ℕ, StrictMono htest → (∀ n, k ≤ htest n) →
        ∃ (O D : Set X) (Y Z : ℕ → X → Matrix2) (b c f g : Fin 4 → ℕ → X → Matrix2)
          (raw : ℕ → Fin 4 → X → Matrix2) (w : X → ℝ)
          (Rel : X → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
          (IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1 / 8) ∧
            IsCompact (closure D) ∧ closure D ⊆ O) ∧
          (∀ z ∈ O, ∀ j, StrongReadAt 3 z (b j) ∧ StrongReadAt 3 z (c j)) ∧
          (∀ n, ∀ z ∈ O, StrongWithRowsAt 3 z (fun _ => Y n) ∧
            StrongWithRowsAt 3 z (fun _ => Z n)) ∧
          (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
            Z n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ n, ∀ z ∈ O, ∀ j,
            fderiv ℝ (Y n) z (EuclideanSpace.single j (1 : ℝ)) + b j n z * Y n z =
              Y n z * f j n z ∧
            fderiv ℝ (Z n) z (EuclideanSpace.single j (1 : ℝ)) + c j n z * Z n z =
              Z n z * g j n z) ∧
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
            ∀ j, f j n z = raw n j z) ∧
          (∀ n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
            ∀ j, g j n z = raw n j z) ∧
          (IsOpen D ∧ ContDiffOn ℝ ∞ w D ∧
            (∀ z ∈ D, w z ∈ Icc (0 : ℝ) 1)) ∧
          (∀ z ∈ D, ∀ p A, Rel z p A → w z = a p ∧
            ∀ n s, op (Y n z) (A s) = A (F (htest n) p s) ∧ op (Z n z) (A s) = A (G₁ (htest n) p s)) ∧
          (∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
            ∀ (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (B : ℕ → X → Matrix2),
            (∀ z ∈ D, StrongWithRowsAt 3 z B) →
            (∀ n, ∀ z ∈ D, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
            (∀ n, ∀ z ∈ D, ∀ p A, Rel z p A → ∀ s,
              op (B n z) (A (F (htest (σ n)) p s)) = A (H n p s)) →
            ∀ y ∈ U, Lift (Φ ∘ htest ∘ σ) H y)) →
    ∀ d₀ : ℕ, ∀ s : ℕ → ℕ, StrictMono s →
    ∃ v : ℕ → ℕ, StrictMono v ∧ (∀ n, ∃ i, d₀ ≤ i ∧ v n = s i) ∧
    ∃ (m : ℕ) (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      (∀ n p v w, E.Hermitian p (H n p v) (H n p w) = E.Hermitian p v w) ∧
      (∀ n p v w, E.Determinant p (H n p v) (H n p w) = E.Determinant p v w) ∧
      (∀ n p, a p = 0 → H n p = (F (v (m+n)) p).trans (F (v m) p).symm) ∧
      (∀ n p, a p = 1 → H n p = (G₁ (v (m+n)) p).trans (G₁ (v m) p).symm) ∧
      (∀ p, H 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      ∀ ρ : ℕ → ℕ, Tendsto ρ atTop atTop →
        ∀ p ∈ C₀ ∪ C, Lift (fun n => Φ (v (m + ρ n))) (H ∘ ρ) p := every_open_physical_seam_can_use_its_own_late_prefix_and_compact_subwindow.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryOpenPhysicalSeamCanUseItsOwnLatePrefixAndCompactSubwindow
