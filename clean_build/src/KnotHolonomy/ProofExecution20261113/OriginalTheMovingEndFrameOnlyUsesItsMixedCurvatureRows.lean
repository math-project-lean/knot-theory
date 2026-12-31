import KnotHolonomy.ProofExecution20261113.OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCylinderDirectionsHaveTheOneStaticBoundaryReadingAndSampleError
import KnotHolonomy.ProofExecution20261113.OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds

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
open OriginalTheUncutPhysicalChartAndItsInverseShareEveryShiftedDirection
open OriginalBothActualCylinderDirectionsHaveTheOneStaticBoundaryReadingAndSampleError
open OriginalTheSameUncutClockGivesTheActualSmoothInverseOnBothEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalTheMovingEndFrameOnlyUsesItsMixedCurvatureRows

universe u

private theorem frameMap
    (v : Fin 4 → ℝ × Model 3) :
    ∃ P : EuclideanSpace ℝ (Fin 4) →L[ℝ] (ℝ × Model 3),
      ∀ i, P (EuclideanSpace.single i (1 : ℝ)) = v i := by
  let p : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] (ℝ × Model 3) :=
    { toFun := fun z => ∑ j, z j • v j
      map_add' := by
        intro z w
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c z
        simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  refine ⟨p.toContinuousLinearMap, fun i => ?_⟩
  change ∑ j, (EuclideanSpace.single i (1 : ℝ)) j • v j = v i
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.single]
  · intro j _ hji
    simp [EuclideanSpace.single, hji]
  · simp

private theorem openLine
    (a b : ℝ) (s : Model 3) (D : Set (ℝ × Model 3)) (ho : IsOpen D)
    (hline : ∀ t ∈ Icc a b, (t, s) ∈ D)
    (v : Fin 4 → ℝ × Model 3) (hv : v 0 = (1, 0))
    (B : Fin 4 → ℝ → Quaternion ℝ) (hB : ∀ j t, B j t = B j 0) (h0 : B 0 0 = 0)
    (L : Fin 4 → ℝ × Model 3 → Quaternion ℝ) (G' : ℝ × Model 3 → Quaternion ℝ)
    (hL : ∀ j, ContDiffOn ℝ ∞ (L j) D) (hG : ContDiffOn ℝ ∞ G' D)
    (hn : ∀ z, ‖G' z‖ = 1)
    (ht : ∀ z ∈ D, fderiv ℝ G' z (1, 0) = G' z * L 0 z) :
      ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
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
          (fderiv ℝ G' (t, s) (v j) + B j t * G' (t, s) -
            G' (t, s) * (B j t + L j (t, s))) = r j (ℓ t) ∧
          (fderiv ℝ (L j) (t, s) (1, 0) - fderiv ℝ (L 0) (t, s) (v j) +
            L 0 (t, s) * (B j t + L j (t, s)) -
            (B j t + L j (t, s)) * L 0 (t, s)) = cost A₁ (ℓ t) 0 j := by
  obtain ⟨P, hp⟩ := frameMap v
  let H := EuclideanSpace ℝ (Fin 4)
  let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let f := fun z : H => (0, s) + P z
  have hf : ContDiff ℝ ∞ f := contDiff_const.add P.contDiff
  have hf' : ∀ z, HasFDerivAt f P z :=
    fun z => P.hasFDerivAt.const_add (0, s)
  have he : ∀ t : ℝ, f (t • e 0) = (t, s) := by
    intro t
    change (0, s) + P (t • EuclideanSpace.single 0 (1 : ℝ)) = (t, s)
    rw [map_smul, hp, hv]
    apply Prod.ext <;> simp
  let U := f ⁻¹' D
  let A := fun j z => B j 0 + L j (f z)
  let C := fun j (_ : H) => B j 0
  let w := G' ∘ f
  have hu : IsOpen U := ho.preimage hf.continuous
  have ha : ∀ z ∈ U, ∀ j, ContDiffAt ℝ ∞ (L j) (f z) :=
    fun _ hz j => (hL j).contDiffAt (ho.mem_nhds hz)
  have hg : ∀ z ∈ U, ContDiffAt ℝ ∞ G' (f z) :=
    fun _ hz => hG.contDiffAt (ho.mem_nhds hz)
  have hw : ∀ z ∈ U, ∀ j, fderiv ℝ w z (e j) = fderiv ℝ G' (f z) (v j) := by
    intro z hz j
    have h := ((hg z hz).differentiableAt (by simp)).hasFDerivAt.comp z (hf' z)
    change fderiv ℝ (G' ∘ f) z (e j) = _
    rw [h.fderiv, ContinuousLinearMap.comp_apply, show P (e j) = v j from hp j]
  have hd : ∀ z ∈ U, ∀ i j, fderiv ℝ (A i) z (e j) =
      fderiv ℝ (L i) (f z) (v j) := by
    intro z hz i j
    have h := ((ha z hz i).differentiableAt (by simp)).hasFDerivAt.comp z (hf' z)
    have h' : HasFDerivAt (A i) ((fderiv ℝ (L i) (f z)).comp P) z :=
      h.const_add (B i 0)
    rw [h'.fderiv, ContinuousLinearMap.comp_apply, show P (e j) = v j from hp j]
  refine ⟨A, C, w, U, hu, ?_, ?_, ?_, ?_⟩
  · intro z hz j
    have h : ContDiffAt ℝ ∞ (A j) z :=
      contDiffAt_const.add ((ha z hz j).comp z hf.contDiffAt)
    exact h.of_le (by simp)
  · intro _ _ _
    exact contDiffAt_const
  · intro z hz
    exact ((hg z hz).comp z hf.contDiffAt).of_le (by simp)
  · refine ⟨fun z _ => hn (f z), fun _ _ => h0, ?_, ?_, ?_⟩
    · intro z _ j
      change fderiv ℝ (fun _ : H => B j 0) z (e 0) = 0
      simp
    · intro z hz
      change fderiv ℝ w z (e 0) + B 0 0 * G' (f z) -
        G' (f z) * (B 0 0 + L 0 (f z)) = 0
      rw [hw z hz, hv, ht (f z) hz, h0, zero_mul, add_zero, zero_add, sub_self]
    · intro _cost _line t ht'
      let z := t • e 0
      have hz : z ∈ U := by
        change f (t • e 0) ∈ D
        rw [he]
        exact hline t ht'
      have hpoint : f z = (t, s) := he t
      refine ⟨hz, fun j => ⟨?_, ?_⟩⟩
      · change _ = fderiv ℝ w z (e j) + B j 0 * G' (f z) -
          G' (f z) * (B j 0 + L j (f z))
        rw [hw z hz, hpoint, hB j t]
      · change _ = fderiv ℝ (A j) z (e 0) - fderiv ℝ (A 0) z (e j) +
          (B 0 0 + L 0 (f z)) * (B j 0 + L j (f z)) -
          (B j 0 + L j (f z)) * (B 0 0 + L 0 (f z))
        rw [hd z hz j 0, hd z hz 0 j, hv, hpoint, hB j t, h0, zero_add]


private theorem assembleRows {Z : Type*} [TopologicalSpace Z] {s : Set Z}
    (u : Z → PiLp 2 (fun _ : Fin 4 => Quaternion ℝ))
    (h : ∀ j, ContinuousOn (fun p => u p j) s) :
    ContinuousOn u s := by
  have h' : ContinuousOn (fun p j => u p j) s := continuousOn_pi.mpr h
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => Quaternion ℝ)).comp_continuousOn h'

theorem the_moving_end_frame_only_uses_its_mixed_curvature_rows :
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
    let C := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₀ i p)
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let D₀ : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    ∀ a b : ℝ, 2 < a → a < b →
    let D' := Ioo 2 (b + 1) ×ˢ range σ
    ∀ (L : Fin 4 → F → Quaternion ℝ) (G' : F → Quaternion ℝ),
    (∀ j, ContDiffOn ℝ ∞ (L j) D') → ContDiffOn ℝ ∞ G' D' →
    (∀ z, ‖G' z‖ = 1) →
    (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) →
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
          G' (ξ p) * (B' j p + L j (ξ p)))
    let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
          L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
    ContinuousOn R (Icc a b ×ˢ univ) ∧ ContinuousOn curv (Icc a b ×ˢ univ) ∧
    Continuous (fun y => R (b, y)) ∧
      ∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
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
          R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j := by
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
  let η := ψ.comp SU2HilbertTrace.toMatrix
  let Y := EndBase K e
  let C := S.boundary e
  let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
  let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
    Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
      (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
  let B' := fun i p => η (b₀ i p)
  refine fun c hc θ hθ => ?_
  intro F σ D₀ a b ha hab D' L G' hL hG hn ht ξ R curv
  obtain ⟨_, ho, hσ, _⟩ :=
    the_same_uncut_clock_gives_the_actual_smooth_inverse_on_both_ends S e c hc θ hθ
  obtain ⟨_, _, _, hD, _⟩ :=
    the_uncut_physical_chart_and_its_inverse_share_every_shifted_direction S hν e c hc θ hθ
  obtain ⟨hcont, hzero, _⟩ :=
    both_actual_cylinder_directions_have_the_one_static_boundary_reading_and_sample_error
      S hGeom hν e ψ hψ
  have hB : ∀ i, Continuous (B' i) :=
    fun i => η.continuous.comp (hcont i).1
  have hstatic : ∀ i t y, B' i (t, y) = B' i (0, y) :=
    fun i t y => congrArg (fun w => η w) ((hcont i).2 t 0 y)
  have hD₀ : ∀ j, Continuous (D₀ j) := hD
  have hσ' : Continuous σ := hσ.continuous
  have hop : IsOpen D' := isOpen_Ioo.prod ho
  let J := Icc a b ×ˢ (univ : Set Y)
  have hξ : Continuous ξ :=
    continuous_fst.prodMk (hσ'.comp continuous_snd)
  have hline : ∀ x : Y, ∀ t ∈ Icc a b, (t, σ x) ∈ D' := by
    intro x t h
    exact ⟨⟨ha.trans_le h.1, h.2.trans_lt (lt_add_one b)⟩, x, rfl⟩
  have hmap : MapsTo ξ J D' := fun p hp => hline p.2 p.1 hp.1
  have hg : ContinuousOn (fun p => G' (ξ p)) J :=
    hG.continuousOn.comp hξ.continuousOn hmap
  have hl : ∀ j, ContinuousOn (fun p => L j (ξ p)) J :=
    fun j => (hL j).continuousOn.comp hξ.continuousOn hmap
  have hdg : ContinuousOn (fun p => fderiv ℝ G' (ξ p)) J :=
    (hG.continuousOn_fderiv_of_isOpen hop (by simp)).comp hξ.continuousOn hmap
  have hdl : ∀ j, ContinuousOn (fun p => fderiv ℝ (L j) (ξ p)) J :=
    fun j => ((hL j).continuousOn_fderiv_of_isOpen hop (by simp)).comp hξ.continuousOn hmap
  have hv : ∀ j, ContinuousOn (fun p : ℝ × Y => D₀ j p.2) J :=
    fun j => ((hD₀ j).comp continuous_snd).continuousOn
  have hsum : ∀ j, ContinuousOn (fun p => B' j p + L j (ξ p)) J :=
    fun j => (hB j).continuousOn.add (hl j)
  have hr : ContinuousOn R J := by
    apply assembleRows
    intro j
    exact ((hdg.clm_apply (hv j)).add ((hB j).continuousOn.mul hg)).sub (hg.mul (hsum j))
  have hcurv : ContinuousOn curv J := by
    apply assembleRows
    intro j
    have hfirst : ContinuousOn (fun p => fderiv ℝ (L j) (ξ p) (1, 0)) J :=
      (hdl j).clm_apply (continuousOn_const (c := ((1, 0) : F)))
    have hsecond := (hdl 0).clm_apply (hv j)
    exact ((hfirst.sub hsecond).add ((hl 0).mul (hsum j))).sub ((hsum j).mul (hl 0))
  refine ⟨hr, hcurv, ?_, ?_⟩
  · have hb : Continuous (fun y : Y => (b, y)) := continuous_const.prodMk continuous_id
    exact hr.comp_continuous hb fun _ => ⟨⟨hab.le, le_rfl⟩, mem_univ _⟩
  · intro x
    have htime : D₀ 0 x = (1, 0) := by
      simp [D₀]
    exact openLine a b (σ x) D' hop (hline x) (fun i => D₀ i x) htime
      (fun i t => B' i (t, x)) (fun i t => hstatic i t x) (hzero (0, x))
      L G' hL hG hn ht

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
    let C := S.boundary e
    let v := fun y : Y => patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y
    let b₀ : Fin 4 → ℝ × Y → SU2HilbertTrace.HilbertSU2 :=
      Fin.cons (fun _ => 0) (fun j p => SU2HilbertTrace.toActual.symm
        (GaugeGeometry.tangentFormToSU2 (𝓡 3) C.val C.property.1 p.2 (v p.2 j)))
    let B' := fun i p => η (b₀ i p)
    ∀ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e),
    ActualUncutEndRead S e c →
    ∀ θ : NativeP S → ℝ × EndBase K e,
    (∀ x, θ (c x).val = endTimeProduct K e x) →
    let F := ℝ × Model 3
    let σ := fun y : Y =>
      stereographic' 3 (ASDGeometry.endKnot (K := K) e (1 : Circle)) y.val
    let D₀ : Fin 4 → Y → F :=
      Fin.cons (fun _ => (1, 0)) (fun k y =>
        (0, mfderiv (𝓡 3) (𝓡 3) σ y
          (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y k)))
    ∀ a b : ℝ, 2 < a → a < b →
    let D' := Ioo 2 (b + 1) ×ˢ range σ
    ∀ (L : Fin 4 → F → Quaternion ℝ) (G' : F → Quaternion ℝ),
    (∀ j, ContDiffOn ℝ ∞ (L j) D') → ContDiffOn ℝ ∞ G' D' →
    (∀ z, ‖G' z‖ = 1) →
    (∀ z ∈ D', fderiv ℝ G' z (1, 0) = G' z * L 0 z) →
    let ξ := fun p : ℝ × Y => (p.1, σ p.2)
    let R (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ G' (ξ p) (D₀ j p.2) + B' j p * G' (ξ p) -
          G' (ξ p) * (B' j p + L j (ξ p)))
    let curv (p : ℝ × Y) : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ) :=
      WithLp.toLp 2 (fun j =>
        fderiv ℝ (L j) (ξ p) (1, 0) - fderiv ℝ (L 0) (ξ p) (D₀ j p.2) +
          L 0 (ξ p) * (B' j p + L j (ξ p)) - (B' j p + L j (ξ p)) * L 0 (ξ p))
    ContinuousOn R (Icc a b ×ˢ univ) ∧ ContinuousOn curv (Icc a b ×ˢ univ) ∧
    Continuous (fun y => R (b, y)) ∧
      ∀ x : Y, ∃ (A₁ B₁ : Fin 4 → EuclideanSpace ℝ (Fin 4) → Quaternion ℝ)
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
          R (t, x) j = r j (ℓ t) ∧ curv (t, x) j = cost A₁ (ℓ t) 0 j := the_moving_end_frame_only_uses_its_mixed_curvature_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheMovingEndFrameOnlyUsesItsMixedCurvatureRows
