import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameRatioAlsoCoversTheWholeLowerBody
import KnotHolonomy.ProofExecution20261113.OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence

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
open OriginalTheVerySameRatioAlsoCoversTheWholeLowerBody
open OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalPointwiseLatePairsAlreadyGlueOnTheEntireCompactPhysicalSeam

universe u

private theorem select_windows {T : Type u} [TopologicalSpace T] {C : Set T}
    (hc : IsCompact C) (U : C → Set T) (ho : ∀ p, IsOpen (U p))
    (hp : ∀ p : C, p.val ∈ U p) :
    ∃ (l : ℕ) (ι : Fin l → C), ∀ p ∈ C, ∃ i, p ∈ U (ι i) := by
  obtain ⟨A, hA⟩ := hc.elim_finite_subcover U ho
    (fun p h => mem_iUnion.mpr ⟨⟨p, h⟩, hp ⟨p, h⟩⟩)
  let e := (Fintype.equivFin ↥A).symm
  refine ⟨Fintype.card ↥A, fun i => (e i).val, ?_⟩
  intro p h
  obtain ⟨q, hq, hmem⟩ := mem_iUnion₂.mp (hA h)
  refine ⟨e.symm ⟨q, hq⟩, ?_⟩
  change p ∈ U (e (e.symm ⟨q, hq⟩)).val
  rw [e.apply_symm_apply]
  exact hmem

private theorem uniform_start {l : ℕ} (k : Fin l → ℕ) (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ d : ℕ, StrictMono (fun n => d + n) ∧ ∀ i n, k i ≤ s (d + n) := by
  let d := Finset.univ.sup k
  refine ⟨d, fun _ _ h => Nat.add_lt_add_left h d, ?_⟩
  intro i n
  have h : k i ≤ d := Finset.le_sup (Finset.mem_univ i)
  exact h.trans ((Nat.le_add_right d n).trans (hs.id_le (d + n)))

theorem pointwise_late_pairs_already_glue_on_the_entire_compact_physical_seam :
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
        ∃ (O K D : Set X) (Y Z : ℕ → X → Matrix2) (b c f g : Fin 4 → ℕ → X → Matrix2)
          (raw : ℕ → Fin 4 → X → Matrix2) (w : X → ℝ)
          (Rel : X → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
          (IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1 / 8) ∧
            IsCompact K ∧ K ⊆ O) ∧
          (D ⊆ interior K) ∧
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
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
    ∀ τ : ℕ → ℕ, StrictMono τ →
    let v := s ∘ r ∘ τ
    let f := fun (m n : ℕ) (p : P) => (F (v (m+n)) p).trans (F (v m) p).symm
    let h := fun (m n : ℕ) (p : P) => (G₁ (v (m+n)) p).trans (G₁ (v m) p).symm
    ∃ H : ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ m n p v w, E.Hermitian p (H m n p v) (H m n p w) = E.Hermitian p v w) ∧
      (∀ m n p v w, E.Determinant p (H m n p v) (H m n p w) = E.Determinant p v w) ∧
      (∀ m n p, a p = 0 → H m n p = f m n p) ∧
      (∀ m n p, a p = 1 → H m n p = h m n p) ∧
      (∀ m p, H m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ ρ : ℕ → ℕ, Tendsto ρ atTop atTop →
        ∀ p ∈ C₀ ∪ C, Lift (fun n => Φ (v (m + ρ n))) (H m ∘ ρ) p := by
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
    C hC hlocal s hs
  choose U hU hmem k hk using (fun p : C => hlocal p.val p.property)
  obtain ⟨l, ι, hcover⟩ := select_windows hC U hU hmem
  obtain ⟨d, hd, hbound⟩ := uniform_start (fun i => k (ι i)) s hs
  let htest := fun n => s (d + n)
  have hTestMono : StrictMono htest := hs.comp hd
  have hbody : ∀ p ∈ C₀, Lift (Φ ∘ htest) (F ∘ htest) p := by
    intro p hp
    exact every_eventual_physical_lift_is_local_and_survives_the_same_subsequence
      S x Φ F p (hLift p hp) htest hTestMono.tendsto_atTop Set.univ isOpen_univ (Set.mem_univ p)
      (F ∘ htest) (Eventually.of_forall fun _ _ _ => rfl)
  choose O K D Y Z b c f g raw w Rel hwin hD hread hfix hu hrow hf hg hw hrel consume
    using (fun i : Fin l => hk (ι i) htest hTestMono (hbound i))
  obtain ⟨r', hr', htail⟩ :=
    the_very_same_ratio_also_covers_the_whole_lower_body
      S x (Φ ∘ htest) (F ∘ htest) (G₁ ∘ htest)
      (fun n => hF₁ (htest n)) (fun n => hF₂ (htest n))
      (fun n => hG₁ (htest n)) (fun n => hG₂ (htest n))
      a C₀ hC₀ hbody hnear C hC (J₀ := Fin l)
      (fun i => U (ι i)) (fun i => hU (ι i)) hcover
      O K D Y Z b c f g hwin hD hread hfix hu hrow raw hf hg w Rel hw hrel consume
      id strictMono_id
  refine ⟨fun n => d + r' n, hd.comp hr', ?_⟩
  intro τ hτ
  exact htail τ hτ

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
        ∃ (O K D : Set X) (Y Z : ℕ → X → Matrix2) (b c f g : Fin 4 → ℕ → X → Matrix2)
          (raw : ℕ → Fin 4 → X → Matrix2) (w : X → ℝ)
          (Rel : X → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
          (IsOpen O ∧ O ⊆ Metric.ball (0 : X) (1 / 8) ∧
            IsCompact K ∧ K ⊆ O) ∧
          (D ⊆ interior K) ∧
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
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧
    ∀ τ : ℕ → ℕ, StrictMono τ →
    let v := s ∘ r ∘ τ
    let f := fun (m n : ℕ) (p : P) => (F (v (m+n)) p).trans (F (v m) p).symm
    let h := fun (m n : ℕ) (p : P) => (G₁ (v (m+n)) p).trans (G₁ (v m) p).symm
    ∃ H : ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ m n p v w, E.Hermitian p (H m n p v) (H m n p w) = E.Hermitian p v w) ∧
      (∀ m n p v w, E.Determinant p (H m n p v) (H m n p w) = E.Determinant p v w) ∧
      (∀ m n p, a p = 0 → H m n p = f m n p) ∧
      (∀ m n p, a p = 1 → H m n p = h m n p) ∧
      (∀ m p, H m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ ρ : ℕ → ℕ, Tendsto ρ atTop atTop →
        ∀ p ∈ C₀ ∪ C, Lift (fun n => Φ (v (m + ρ n))) (H m ∘ ρ) p := pointwise_late_pairs_already_glue_on_the_entire_compact_physical_seam.{u}

end KnotHolonomy.ProofExecution20261113.OriginalPointwiseLatePairsAlreadyGlueOnTheEntireCompactPhysicalSeam
