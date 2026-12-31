import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalSeamsNeedOnlyOneRawRowOnTheQuarterBall
import KnotHolonomy.ProofExecution20261113.OriginalOneFrozenIndexServesEveryPointOfTheCompactPhysicalSeam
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
open OriginalFinitePhysicalSeamsNeedOnlyOneRawRowOnTheQuarterBall
open OriginalOneFrozenIndexServesEveryPointOfTheCompactPhysicalSeam
open OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFinitePhysicalSeamGivesGlobalGaugeRatiosAndEverySelectedLift

universe u

private theorem applyFrozenWindows :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G),
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
    let X := Model 4
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ Lift : (ℕ → ℕ) → (ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) → M → Prop,
    ∀ (Φ : ℕ → ℕ) (F G₁ : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
    (∀ n p x y, E.Hermitian p (F n p x) (F n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (F n p x) (F n p y) = E.Determinant p x y) →
    (∀ n p x y, E.Hermitian p (G₁ n p x) (G₁ n p y) = E.Hermitian p x y) →
    (∀ n p x y, E.Determinant p (G₁ n p x) (G₁ n p y) = E.Determinant p x y) →
    ∀ a : P → ℝ,
    ∀ C : Set M, IsCompact C →
    ∀ {J₀ : Type} (U : J₀ → Set M),
    (∀ i, IsOpen (U i)) → (∀ p ∈ C, ∃ i, p ∈ U i) →
    ∀ (D : J₀ → Set X) (Y Z : J₀ → ℕ → X → Matrix2),
    (∀ i, D i ⊆ Metric.ball (0 : X) 1) →
    (∀ i n, ∀ z ∈ D i, StrongWithRowsAt 3 z (fun _ => Y i n)) →
    (∀ i n, ∀ z ∈ D i, Y i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∀ (w : J₀ → X → ℝ) (Rel : J₀ → X → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
    (∀ i, IsOpen (D i) ∧ ContDiffOn ℝ ∞ (w i) (D i) ∧
      (∀ z ∈ D i, w i z ∈ Icc (0 : ℝ) 1)) →
    (∀ i, ∀ z ∈ D i, ∀ p A, Rel i z p A → w i z = a p ∧
      ∀ n s, op (Y i n z) (A s) = A (F n p s) ∧ op (Z i n z) (A s) = A (G₁ n p s)) →
    (∀ i, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∀ (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (B : ℕ → X → Matrix2),
      (∀ z ∈ D i, StrongWithRowsAt 3 z B) →
      (∀ n, ∀ z ∈ D i, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ n, ∀ z ∈ D i, ∀ p A, Rel i z p A → ∀ s,
        op (B n z) (A (F (σ n) p s)) = A (H n p s)) →
      ∀ y ∈ U i, Lift (Φ ∘ σ) H y) →
    ∀ v : ℕ → ℕ, Tendsto v atTop atTop →
    let A := fun i n z => Z i n z * star (Y i n z)
    (∀ i, ∀ z ∈ D i, StrongWithRowsAt 3 z (A i ∘ v)) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ i, ∀ z ∈ D i,
      ‖A i (v m) z * star (A i (v n) z) - 1‖ < ε) →
    let f := fun (m n : ℕ) (p : P) => (F (v (m+n)) p).trans (F (v m) p).symm
    let h := fun (m n : ℕ) (p : P) => (G₁ (v (m+n)) p).trans (G₁ (v m) p).symm
    ∃ H : ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p,
      (∀ m n p v w, E.Hermitian p (H m n p v) (H m n p w) = E.Hermitian p v w) ∧
      (∀ m n p v w, E.Determinant p (H m n p v) (H m n p w) = E.Determinant p v w) ∧
      (∀ m n p, a p = 0 → H m n p = f m n p) ∧
      (∀ m n p, a p = 1 → H m n p = h m n p) ∧
      (∀ m p, H m 0 p = ContinuousLinearEquiv.refl ℂ (E.Fiber p)) ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ p ∈ C, Lift (fun n => Φ (v (m+n))) (H m) p := by
  intro Knot disk G E
  let _ := G.ambientCharts
  intro P M X op Lift Φ F G₁ hF₁ hF₂ hG₁ hG₂ a C hC J₀ U hU hcover
    D Y Z hball hfix hu w Rel hw hrel consume v hv A hstrong hunif f h
  obtain ⟨H, hHerm, hDet, hzero, hone, hid, windows⟩ :=
    one_frozen_index_serves_every_point_of_the_compact_physical_seam
      E (F ∘ v) (G₁ ∘ v) (fun n => hF₁ (v n)) (fun n => hF₂ (v n))
      (fun n => hG₁ (v n)) (fun n => hG₂ (v n)) a
  refine ⟨H, hHerm, hDet, hzero, hone, hid, ?_⟩
  let good := fun (L : ℕ → ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (m : ℕ) (y : M) =>
    Lift (fun n => Φ (v (m+n))) (L m) y
  refine windows C hC good ?_
  intro p hp
  obtain ⟨i, hi⟩ := hcover p hp
  refine ⟨U i, hU i, hi, D i, Y i ∘ v, Z i ∘ v, w i, Rel i, (hw i).1, hball i,
    fun n => hu i (v n), fun n => hfix i (v n), hstrong i, (hw i).2.1, (hw i).2.2,
    ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := hunif ε hε
    exact ⟨N, fun m hm n hn => hN n hn m hm i⟩
  · intro z hz q A₀ hA
    obtain ⟨heq, hread⟩ := hrel i z hz q A₀ hA
    exact ⟨heq, fun n => hread (v n)⟩
  · intro m Q W B hB
    have hshift : Tendsto (fun n : ℕ => m + n) atTop atTop :=
      (show StrictMono (fun n : ℕ => m + n) from fun _ _ hlt =>
        Nat.add_lt_add_left hlt m).tendsto_atTop
    exact consume i (fun n => v (m+n)) (hv.comp hshift) (H m) B hB.1 hB.2.1 hB.2.2

theorem one_finite_physical_seam_gives_global_gauge_ratios_and_every_selected_lift :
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
    ∀ C : Set M, IsCompact C →
    ∀ {J₀ : Type} [Fintype J₀] (U : J₀ → Set M),
    (∀ i, IsOpen (U i)) → (∀ p ∈ C, ∃ i, p ∈ U i) →
    ∀ (O K D : J₀ → Set X)
    (Y Z : J₀ → ℕ → X → Matrix2) (b c f g : J₀ → Fin 4 → ℕ → X → Matrix2),
    (∀ i, IsOpen (O i) ∧ O i ⊆ Metric.ball (0 : X) (1 / 8) ∧
      IsCompact (K i) ∧ K i ⊆ O i) →
    (∀ i, D i ⊆ interior (K i)) →
    (∀ i, ∀ z ∈ O i, ∀ j, StrongReadAt 3 z (b i j) ∧ StrongReadAt 3 z (c i j)) →
    (∀ i n, ∀ z ∈ O i, StrongWithRowsAt 3 z (fun _ => Y i n) ∧
      StrongWithRowsAt 3 z (fun _ => Z i n)) →
    (∀ i n, ∀ z ∈ O i, Y i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i n, ∀ z ∈ O i, ∀ j,
      fderiv ℝ (Y i n) z (EuclideanSpace.single j (1 : ℝ)) + b i j n z * Y i n z =
        Y i n z * f i j n z ∧
      fderiv ℝ (Z i n) z (EuclideanSpace.single j (1 : ℝ)) + c i j n z * Z i n z =
        Z i n z * g i j n z) →
    ∀ raw : J₀ → ℕ → Fin 4 → X → Matrix2,
    (∀ i n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
      ∀ j, f i j n z = raw i n j z) →
    (∀ i n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
      ∀ j, g i j n z = raw i n j z) →
    ∀ (w : J₀ → X → ℝ) (Rel : J₀ → X → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
    (∀ i, IsOpen (D i) ∧ ContDiffOn ℝ ∞ (w i) (D i) ∧
      (∀ z ∈ D i, w i z ∈ Icc (0 : ℝ) 1)) →
    (∀ i, ∀ z ∈ D i, ∀ p A, Rel i z p A → w i z = a p ∧
      ∀ n s, op (Y i n z) (A s) = A (F n p s) ∧ op (Z i n z) (A s) = A (G₁ n p s)) →
    (∀ i, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∀ (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (B : ℕ → X → Matrix2),
      (∀ z ∈ D i, StrongWithRowsAt 3 z B) →
      (∀ n, ∀ z ∈ D i, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ n, ∀ z ∈ D i, ∀ p A, Rel i z p A → ∀ s,
        op (B n z) (A (F (σ n) p s)) = A (H n p s)) →
      ∀ y ∈ U i, Lift (Φ ∘ σ) H y) →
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
        ∀ p ∈ C, Lift (fun n => Φ (v (m + ρ n))) (H m ∘ ρ) p := by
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
    Φ F G₁ hF₁ hF₂ hG₁ hG₂ a
    C hC J₀ inst U hU hcover O K D Y Z b c f g hwin hD hread hfix hu hrow raw hf hg
    w Rel hw hrel consume s hs
  obtain ⟨_, hselect⟩ := finite_physical_seams_need_only_one_raw_row_on_the_quarter_ball
    (I := J₀) O K D Y Z b c f g hwin hD hread hfix hu hrow raw hf hg
  obtain ⟨r, hr, htail⟩ := hselect s hs
  refine ⟨r, hr, ?_⟩
  intro τ hτ v fR hR
  have hv : Tendsto v atTop atTop := (hs.comp (hr.comp hτ)).tendsto_atTop
  obtain ⟨_, hstrong, hunif⟩ := htail τ hτ.tendsto_atTop
  have hDO : ∀ i, D i ⊆ O i :=
    fun i z hz => (hwin i).2.2.2 (interior_subset (hD i hz))
  have hball : ∀ i, D i ⊆ Metric.ball (0 : X) 1 := by
    intro i
    exact (hDO i).trans ((hwin i).2.1.trans (Metric.ball_subset_ball (by norm_num)))
  obtain ⟨H, hHerm, hDet, hzero, hone, hid, N, hN⟩ :=
    applyFrozenWindows E Lift Φ F G₁ hF₁ hF₂ hG₁ hG₂ a C hC U hU hcover D Y Z hball
      (fun i n z hz => (hfix i n z (hDO i hz)).1)
      (fun i n z hz => hu i n z (hDO i hz))
      w Rel hw hrel consume v hv hstrong (by
        intro ε hε
        obtain ⟨N, hN⟩ := hunif ε hε
        exact ⟨N, fun m hm n hn i z hz => ((hN m hm n hn i).2 z hz).2⟩)
  refine ⟨H, hHerm, hDet, hzero, hone, hid, N, ?_⟩
  intro m hm ρ hρ p hp
  exact every_eventual_physical_lift_is_local_and_survives_the_same_subsequence
    S x (fun n => Φ (v (m+n))) (H m) p (hN m hm p hp) ρ hρ
    Set.univ isOpen_univ (Set.mem_univ p) (H m ∘ ρ)
    (Eventually.of_forall fun _ _ _ => rfl)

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
    ∀ C : Set M, IsCompact C →
    ∀ {J₀ : Type} [Fintype J₀] (U : J₀ → Set M),
    (∀ i, IsOpen (U i)) → (∀ p ∈ C, ∃ i, p ∈ U i) →
    ∀ (O K D : J₀ → Set X)
    (Y Z : J₀ → ℕ → X → Matrix2) (b c f g : J₀ → Fin 4 → ℕ → X → Matrix2),
    (∀ i, IsOpen (O i) ∧ O i ⊆ Metric.ball (0 : X) (1 / 8) ∧
      IsCompact (K i) ∧ K i ⊆ O i) →
    (∀ i, D i ⊆ interior (K i)) →
    (∀ i, ∀ z ∈ O i, ∀ j, StrongReadAt 3 z (b i j) ∧ StrongReadAt 3 z (c i j)) →
    (∀ i n, ∀ z ∈ O i, StrongWithRowsAt 3 z (fun _ => Y i n) ∧
      StrongWithRowsAt 3 z (fun _ => Z i n)) →
    (∀ i n, ∀ z ∈ O i, Y i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Z i n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ i n, ∀ z ∈ O i, ∀ j,
      fderiv ℝ (Y i n) z (EuclideanSpace.single j (1 : ℝ)) + b i j n z * Y i n z =
        Y i n z * f i j n z ∧
      fderiv ℝ (Z i n) z (EuclideanSpace.single j (1 : ℝ)) + c i j n z * Z i n z =
        Z i n z * g i j n z) →
    ∀ raw : J₀ → ℕ → Fin 4 → X → Matrix2,
    (∀ i n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
      ∀ j, f i j n z = raw i n j z) →
    (∀ i n, ∀ᵐ z ∂(volume : Measure X).restrict (Metric.closedBall (0 : X) (1 / 4)),
      ∀ j, g i j n z = raw i n j z) →
    ∀ (w : J₀ → X → ℝ) (Rel : J₀ → X → (p : P) → (E.Fiber p ≃ₗᵢ[ℂ] SU2Model) → Prop),
    (∀ i, IsOpen (D i) ∧ ContDiffOn ℝ ∞ (w i) (D i) ∧
      (∀ z ∈ D i, w i z ∈ Icc (0 : ℝ) 1)) →
    (∀ i, ∀ z ∈ D i, ∀ p A, Rel i z p A → w i z = a p ∧
      ∀ n s, op (Y i n z) (A s) = A (F n p s) ∧ op (Z i n z) (A s) = A (G₁ n p s)) →
    (∀ i, ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      ∀ (H : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (B : ℕ → X → Matrix2),
      (∀ z ∈ D i, StrongWithRowsAt 3 z B) →
      (∀ n, ∀ z ∈ D i, B n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      (∀ n, ∀ z ∈ D i, ∀ p A, Rel i z p A → ∀ s,
        op (B n z) (A (F (σ n) p s)) = A (H n p s)) →
      ∀ y ∈ U i, Lift (Φ ∘ σ) H y) →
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
        ∀ p ∈ C, Lift (fun n => Φ (v (m + ρ n))) (H m ∘ ρ) p := one_finite_physical_seam_gives_global_gauge_ratios_and_every_selected_lift.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFinitePhysicalSeamGivesGlobalGaugeRatiosAndEverySelectedLift
