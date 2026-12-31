import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameTemporalSolutionPaysTheActualMixedCost

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 CovariantSobolev ASDSectors CobordismPerturbations
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndJointNorm
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open scoped _root_.Topology EuclideanSpace
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open Filter
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open MeasureTheory
open OriginalTheVerySameTemporalSolutionPaysTheActualMixedCost
open private actual_uncut_cylinder_preserves_measure from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothCoreHasItsActualUncutSpatialDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSamplePaysEveryMixedSliceAndItsSlab

universe u

private theorem slab_square_and_slices
    {Z : Type*} [MeasurableSpace Z] [TopologicalSpace Z]
    [SecondCountableTopology Z] [OpensMeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (a b : ℝ)
    (H : ℝ × Z → PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
    (f : ℝ × Z → ℝ) (cost : ℝ → ℝ)
    (hH : ContinuousOn H (Icc a b ×ˢ univ))
    (hf : Integrable f (((volume : Measure ℝ).restrict (Icc a b)).prod μ))
    (hbound : ∀ t ∈ Icc a b, ∀ y, ‖H (t, y)‖ ^ 2 ≤ 2 * f (t, y))
    (hcost : ∀ t, (∫ y, f (t, y) ∂μ) ≤ cost t) :
    MemLp H 2 (((volume : Measure ℝ).restrict (Icc a b)).prod μ) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b),
      (∫ y, ‖H (t, y)‖ ^ 2 ∂μ) ≤ 2 * cost t) := by
  let σ := (volume : Measure ℝ).restrict (Icc a b)
  have ht : ∀ᵐ t ∂σ, t ∈ Icc a b := ae_restrict_mem measurableSet_Icc
  have hp : ∀ᵐ p ∂σ.prod μ, p.1 ∈ Icc a b :=
    (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := μ)).ae ht
  have hmeas : AEStronglyMeasurable H (σ.prod μ) := by
    dsimp only [σ]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hH.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have hnorm : Continuous (fun w : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) => ‖w‖ ^ 2) :=
    continuous_id.norm.pow 2
  have hsq : Integrable (fun p => ‖H p‖ ^ 2) (σ.prod μ) := by
    refine (hf.const_mul (2 : ℝ)).mono' (hnorm.comp_aestronglyMeasurable hmeas) ?_
    filter_upwards [hp] with p hpt
    change ‖‖H p‖ ^ 2‖ ≤ 2 * f p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound p.1 hpt p.2
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hsq, ?_⟩
  filter_upwards [ht, hsq.prod_right_ae, hf.prod_right_ae] with t htab hslice hfs
  calc
    (∫ y, ‖H (t, y)‖ ^ 2 ∂μ) ≤ ∫ y, 2 * f (t, y) ∂μ :=
      integral_mono hslice (hfs.const_mul (2 : ℝ)) (hbound t htab)
    _ = 2 * ∫ y, f (t, y) ∂μ := integral_const_mul _ _
    _ ≤ 2 * cost t := mul_le_mul_of_nonneg_left (hcost t) (by norm_num)

theorem the_same_physical_sample_pays_every_mixed_slice_and_its_slab :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c e x).val = endTimeProduct K e x) →
    ∀ (α : CobordismPerturbations.ConnectionCore S)
      (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
    A.val.val = CobordismPerturbations.coreConnection S α →
    ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
    let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
    Integrable d S.measure →
    let rows := fun e (s : ℝ) =>
      ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
    let cost := fun s => rows false s + rows true s
    let μ := endBaseVolume K ν e
    let U := α.val.val
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
    ∀ a b : ℝ, 2 < a → a < b →
    ∀ h : Y → SU2, ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (h x).val) →
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      let β := fun z => actualEndRankOneCoefficients E e (ν : ℝ) 1 U (κ z)
      let L := fun (j : Fin 4) (z : F) => η (β z j)
      let φ := fun z => SU2HilbertTrace.toMatrix (β z 0)
      (∀ j : Fin 4, ContDiffOn ℝ ∞ (L j) D) ∧
      (∀ t y j, L j (t, σ y) = X U (t, y) j) ∧
      ContDiffOn ℝ ∞ φ D ∧
      (∀ z ∈ D, φ z ∈ su2) ∧
      let D' := Ioo 2 (b + 1) ×ˢ range σ
      ∃ g : F → SU2,
        let G' := fun z => ψ (g z).val
        ContDiffOn ℝ ∞ (fun z => (g z).val) D' ∧
        ContDiffOn ℝ ∞ G' D' ∧
        (∀ z, ‖G' z‖ = 1) ∧
        (∀ y, g (b, σ y) = h y) ∧
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) ∧
        let C := S.boundary e
        let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
        let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
          Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
            (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
        let B' := fun i p => η (b₀ i p)
        let D₀ : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let ξ := fun p : ℝ × Y => (p.1, σ p.2)
        let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
              G' (ξ p) * (B' j p + L j (ξ p)))
        let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
              L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
        let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod μ
        ContinuousOn R (Icc a b ×ˢ univ) ∧ ContinuousOn curv (Icc a b ×ˢ univ) ∧
        Continuous (fun y => R (b, y)) ∧
          (∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (U : Set (EuclideanSpace ℝ (Fin 4))),
            IsOpen U ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
            (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
            let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
            let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
            let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
            (∀ y ∈ U, ‖w y‖ = 1) ∧
            (∀ y ∈ U, B₁ 0 y = 0) ∧
            (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
            (∀ y ∈ U, r 0 y = 0) ∧
            let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) i j =>
              d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
            let ℓ := fun t : ℝ => t • e 0
            ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
              R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) ∧
        (∃ ρ : Quaternion ℝ →L[ℝ] Matrix2,
          (∀ q, ψ (ρ q) = q) ∧
          (∀ M ∈ su2, ρ (ψ M) = M) ∧
          (∀ k : SU2HilbertTrace.HilbertSU2,
            ρ (η k) = SU2HilbertTrace.toMatrix k ∧ ‖η k‖ = ‖k‖) ∧
          ∀ t ∈ Icc a b, ∀ y : Y,
            ‖curv (t, y)‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F₀ (c e (endTimeCylinder K e (t, y))).val‖ ^ 2 / 2)) ∧
        MemLp curv 2 m₀ ∧
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b),
          (∫ y, ‖curv (t, y)‖ ^ 2 ∂μ) ≤ 2 * cost t) := by
  intro K disk ν omega S hGeom hν e ψ hψ G E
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
  letI : MeasurableSpace P := borel P
  refine fun c hc θ hθ α A F₀ hA hF => ?_
  intro d hI rows cost μ U hU a b ha hab h hh T F I B σ Λ D
  obtain ⟨τ, hleft, hτ, hκ, hD, hL, hX, hφ, hsu, g, hg, hG, hn, hinit, ht,
      hR, hcurv, hend, hlines, ρ, hread, hlie, hcolour, hmixed⟩ :=
    the_very_same_temporal_solution_pays_the_actual_mixed_cost
      S hGeom hν e ψ hψ (c e) (hc e) θ hθ α A F₀ hA hF hU a b ha hab h hh
  refine ⟨τ, hleft, hτ, ?_⟩
  intro κ
  refine ⟨hκ, hD, ?_⟩
  intro β L φ
  refine ⟨hL, hX, hφ, hsu, ?_⟩
  intro D'
  refine ⟨g, ?_⟩
  intro G'
  refine ⟨hg, hG, hn, hinit, ht, ?_⟩
  intro C v b₀ B' D₀ ξ R curv m₀
  refine ⟨hR, hcurv, hend, hlines, ⟨ρ, hread, hlie, hcolour, hmixed⟩, ?_⟩
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite _ hν
  let q (p : ℝ × EndBase K e) : P := (c e (endTimeCylinder K e p)).val
  have hm : m₀ ≤ uncutRealTimeProduct K ν e := by
    change ((volume : Measure ℝ).restrict (Icc a b)).prod μ ≤
      ((volume : Measure ℝ).restrict (Ioi 1)).prod μ
    have ha₁ : (1 : ℝ) < a := lt_trans (by norm_num) ha
    have hsub : Icc a b ⊆ Ioi (1 : ℝ) := fun _ ht' => ha₁.trans_le ht'.1
    exact Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hMP : MeasurePreserving q (uncutRealTimeProduct K ν e)
      (S.measure.restrict (nativeEndRegion G e)) :=
    actual_uncut_cylinder_preserves_measure S e (c e) (hc e)
  have hμ : S.measure.restrict (nativeEndRegion G e) ≤ S.measure :=
    Measure.restrict_le_self
  have hd : Integrable (d ∘ q) m₀ :=
    (hMP.integrable_comp_of_integrable (hI.mono_measure hμ)).mono_measure hm
  have hnonneg (i : Bool) (s : ℝ) : 0 ≤ rows i s := by
    apply integral_nonneg
    intro y
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have hcost (t : ℝ) : (∫ y, (d ∘ q) (t, y) ∂μ) ≤ cost t := by
    change rows e t ≤ rows false t + rows true t
    cases e with
    | false => exact le_add_of_nonneg_right (hnonneg true t)
    | true => exact le_add_of_nonneg_left (hnonneg false t)
  exact slab_square_and_slices μ a b curv (d ∘ q) cost hcurv hd hmixed hcost

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions)
      (_hν : 0 < (ν : ℝ)) (e : Bool) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
      (_hψ : ∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)),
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
    ∀ c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    (∀ e, ActualUncutEndRead S e (c e)) →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c e x).val = endTimeProduct K e x) →
    ∀ (α : CobordismPerturbations.ConnectionCore S)
      (A : ASDConfiguration.SmoothSU2Connection E) (F₀ : ASDClosedGraph.TwoForm E),
    A.val.val = CobordismPerturbations.coreConnection S α →
    ASDClosedGraph.CurvatureRepresents E A.val.val F₀ →
    let d := fun q : P => ‖readOriginalFullCurvature S F₀ q‖ ^ 2 / (2 : ℝ)
    Integrable d S.measure →
    let rows := fun e (s : ℝ) =>
      ∫ y, d (c e (endTimeCylinder K e (s, y))).val ∂endBaseVolume K ν e
    let cost := fun s => rows false s + rows true s
    let μ := endBaseVolume K ν e
    let U := α.val.val
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U →
    ∀ a b : ℝ, 2 < a → a < b →
    ∀ h : Y → SU2, ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (h x).val) →
    let T := ↥Completion.PositiveTime
    let F := ℝ × Model 3
    let I := 𝓘(ℝ, F)
    let B := Y × T
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let Λ := fun p : B => (p.2.val, σ p.1)
    let D := Ioi (1 : ℝ) ×ˢ range σ
    ∃ τ : Model 3 → Y,
      LeftInverse τ σ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ (range σ) ∧
      let κ := fun z : F =>
        (τ z.2, (⟨max 1 z.1, by
          change 0 < max (1 : ℝ) z.1
          exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)⟩ : T))
      ContMDiffOn I Completion.ambientEndModel ∞ κ D ∧
      (∀ z ∈ D, Λ (κ z) = z) ∧
      let β := fun z => actualEndRankOneCoefficients E e (ν : ℝ) 1 U (κ z)
      let L := fun (j : Fin 4) (z : F) => η (β z j)
      let φ := fun z => SU2HilbertTrace.toMatrix (β z 0)
      (∀ j : Fin 4, ContDiffOn ℝ ∞ (L j) D) ∧
      (∀ t y j, L j (t, σ y) = X U (t, y) j) ∧
      ContDiffOn ℝ ∞ φ D ∧
      (∀ z ∈ D, φ z ∈ su2) ∧
      let D' := Ioo 2 (b + 1) ×ˢ range σ
      ∃ g : F → SU2,
        let G' := fun z => ψ (g z).val
        ContDiffOn ℝ ∞ (fun z => (g z).val) D' ∧
        ContDiffOn ℝ ∞ G' D' ∧
        (∀ z, ‖G' z‖ = 1) ∧
        (∀ y, g (b, σ y) = h y) ∧
        (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) ∧
        let C := S.boundary e
        let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
        let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
          Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
            (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
        let B' := fun i p => η (b₀ i p)
        let D₀ : Fin 4 → Y → F :=
          Fin.cons (fun _ => (1, 0)) (fun k y =>
            (0, mfderiv (𝓡 3) (𝓡 3) σ y
              (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
        let ξ := fun p : ℝ × Y => (p.1, σ p.2)
        let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
              G' (ξ p) * (B' j p + L j (ξ p)))
        let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
          WithLp.toLp 2 (fun j =>
            fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
              L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
        let m₀ := ((volume : Measure ℝ).restrict (Icc a b)).prod μ
        ContinuousOn R (Icc a b ×ˢ univ) ∧ ContinuousOn curv (Icc a b ×ˢ univ) ∧
        Continuous (fun y => R (b, y)) ∧
          (∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (w : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
            (U : Set (EuclideanSpace ℝ (Fin 4))),
            IsOpen U ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (A₁ j) z) ∧
            (∀ z ∈ U, ∀ j, ContDiffAt ℝ 1 (B₁ j) z) ∧
            (∀ z ∈ U, ContDiffAt ℝ 2 w z) ∧
            let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
            let d := fun (i : Fin 4) (φ : EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) => fderiv ℝ φ y (e i)
            let r := fun j y => d j w y + B₁ j y * w y - w y * A₁ j y
            (∀ y ∈ U, ‖w y‖ = 1) ∧
            (∀ y ∈ U, B₁ 0 y = 0) ∧
            (∀ y ∈ U, ∀ j, d 0 (B₁ j) y = 0) ∧
            (∀ y ∈ U, r 0 y = 0) ∧
            let cost := fun (Z : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
              (y : EuclideanSpace ℝ (Fin 4)) i j =>
              d i (Z j) y - d j (Z i) y + Z i y * Z j y - Z j y * Z i y
            let ℓ := fun t : ℝ => t • e 0
            ∀ t ∈ Icc a b, ℓ t ∈ U ∧ ∀ j : Fin 4,
              R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j) ∧
        (∃ ρ : Quaternion ℝ →L[ℝ] Matrix2,
          (∀ q, ψ (ρ q) = q) ∧
          (∀ M ∈ su2, ρ (ψ M) = M) ∧
          (∀ k : SU2HilbertTrace.HilbertSU2,
            ρ (η k) = SU2HilbertTrace.toMatrix k ∧ ‖η k‖ = ‖k‖) ∧
          ∀ t ∈ Icc a b, ∀ y : Y,
            ‖curv (t, y)‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F₀ (c e (endTimeCylinder K e (t, y))).val‖ ^ 2 / 2)) ∧
        MemLp curv 2 m₀ ∧
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc a b),
          (∫ y, ‖curv (t, y)‖ ^ 2 ∂μ) ≤ 2 * cost t) := the_same_physical_sample_pays_every_mixed_slice_and_its_slab.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalSamplePaysEveryMixedSliceAndItsSlab
