import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
import KnotHolonomy.ProofExecution20261113.OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder
import KnotHolonomy.ProofExecution20261113.OriginalTheSelectedEndRestrictionHasExactlyThoseThreeSpatialRows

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
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open scoped EuclideanSpace
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames
open OriginalTheActualKnotPoleIsOneSmoothChartForTheWholeOpenCylinder

namespace KnotHolonomy.ProofExecution20261113.OriginalTheInverseEndGaugeCancelsAllThreeActualBoundaryDerivatives

private theorem terminalDerivative
    {K : Representative} {e : Bool}
    (σ : EndBase K e → Model 3)
    (ho : IsOpen (range σ))
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ σ)
    (b : ℝ) (hb : 2 < b)
    (g : ℝ × Model 3 → SU2)
    (hg : ContDiffOn ℝ ∞ (fun z => (g z).val)
      (Ioo 2 (b + 1) ×ˢ range σ))
    (h : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge (ASDGeometry.endKnot (K := K) e))
    (he : ∀ y, g (b, σ y) = h.val y)
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (y : EndBase K e) (v : TangentSpace (𝓡 3) y) :
    fderiv ℝ (fun z => ψ (g z).val) (b, σ y)
      ((0 : ℝ), mfderiv (𝓡 3) (𝓡 3) σ y v) =
    ψ (mvfderiv (𝓡 3) (fun x => (h.val x).val) y v) := by
  let f := fun z => (g z).val
  let j := fun x : Model 3 => (b, x)
  let s := f ∘ j
  have hopen : IsOpen (Ioo 2 (b + 1) ×ˢ range σ) :=
    isOpen_Ioo.prod ho
  have hmem : (b, σ y) ∈ Ioo 2 (b + 1) ×ˢ range σ :=
    ⟨⟨hb, lt_add_one b⟩, y, rfl⟩
  have hf : DifferentiableAt ℝ f (b, σ y) :=
    (hg.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hj : HasFDerivAt j
      ((0 : Model 3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Model 3))) (σ y) :=
    (hasFDerivAt_const (𝕜 := ℝ) b (σ y)).prodMk (hasFDerivAt_id (σ y))
  have hslice : HasFDerivAt s
      ((fderiv ℝ f (b, σ y)).comp
        ((0 : Model 3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Model 3)))) (σ y) :=
    hf.hasFDerivAt.comp (σ y) hj
  have hsσ : s ∘ σ = fun x => (h.val x).val := by
    funext x
    exact congrArg (fun a : SU2 => a.val) (he x)
  have hc := mvfderiv_comp_apply y hslice.differentiableAt.mdifferentiableAt
    (hs.mdifferentiable (by simp) y) v
  rw [hsσ, mvfderiv_eq_fderiv, hslice.fderiv] at hc
  have hp : HasFDerivAt (fun z => ψ (g z).val)
      (ψ.comp (fderiv ℝ f (b, σ y))) (b, σ y) :=
    ψ.hasFDerivAt.comp (b, σ y) hf.hasFDerivAt
  rw [hp.fderiv]
  exact congrArg ψ hc.symm

private theorem inverseActionRow
    {L : Representative} (Γ A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection L)
    (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge L) (ha : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ Γ = A)
    (y : KnotHolonomy.Family.KnotComplement.Complement L)
    (v : TangentSpace (𝓡 3) y) :
    let h := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀
    let H := (h.val y).val
    mvfderiv (𝓡 3) (fun x => (h.val x).val) y v +
      Γ.val y v * H - H * A.val y v = 0 := by
  intro h H
  have hinv : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act h A = Γ := by
    rw [← ha]
    exact KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act_inv g₀ Γ
  have hrow := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act_apply h A y v
  rw [hinv] at hrow
  have hmul : ((h.val y)⁻¹ : SU2).val * H = (1 : Matrix2) :=
    congrArg (fun z : SU2 => z.val) (inv_mul_cancel (h.val y))
  rw [hrow, sub_mul, mul_assoc _ _ H, mul_assoc _ _ H, hmul, mul_one, mul_one]
  abel

private theorem readRow
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hψ : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ))
    (B A : Matrix2) (hB : B ∈ su2) (hA : A ∈ su2)
    (H : SU2) (d : Matrix2)
    (hd : d + B * H.val - H.val * A = 0) :
    ‖ψ H.val‖ = 1 ∧
    ψ d + ψ B * ψ H.val - ψ H.val * ψ A = 0 := by
  obtain ⟨ρ, P, _, hp, hcancel, _, _, _, _, hunit, _, hD⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      B A hB hA
  have hP : P = ψ :=
    ContinuousLinearMap.ext fun M => (hp M).trans (hψ M).symm
  subst P
  refine ⟨(hunit H).2.1, ?_⟩
  have hs := congrArg ψ (hD.1 (ψ H.val) 0)
  change ψ (ρ (0 + ψ B * ψ H.val - ψ H.val * ψ A)) =
    ψ (ρ 0 + B * ρ (ψ H.val) - ρ (ψ H.val) * A) at hs
  rw [hcancel, (hunit H).1, map_zero, zero_add, zero_add] at hs
  rw [add_sub_assoc, hs, ← map_add, ← add_sub_assoc, hd, map_zero]

theorem the_inverse_end_gauge_cancels_all_three_actual_boundary_derivatives :
    ∀ {K : Representative} {disk : ImmersedDisk K}
      (_G : Completion.Geometry disk) (e : Bool)
      (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let K₀ := ASDGeometry.endKnot (K := K) e
    let Y := EndBase K e
    let F := ℝ × Model 3
    let σ := fun y : Y => stereographic' 3 (K₀ (1 : Circle)) y.val
    ∀ (Γ A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K₀) (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K₀),
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ Γ = A →
    let h := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀
    ∀ b : ℝ, 2 < b →
    ∀ g : F → SU2,
    ContDiffOn ℝ ∞ (fun z => (g z).val) (Ioo 2 (b + 1) ×ˢ range σ) →
    (∀ y, g (b, σ y) = h.val y) →
    let G' := fun z => ψ (g z).val
    ∀ (y : Y) (v : TangentSpace (𝓡 3) y),
    let u : F := ((0 : ℝ), mfderiv (𝓡 3) (𝓡 3) σ y v)
    let H := (h.val y).val
    G' (b, σ y) = ψ H ∧ ‖G' (b, σ y)‖ = 1 ∧
      fderiv ℝ G' (b, σ y) u + ψ (Γ.val y v) * G' (b, σ y) -
        G' (b, σ y) * ψ (A.val y v) = 0 := by
  intro K disk G e ψ hψ K₀ Y F σ Γ A g₀ ha h b hb g hg he G' y v u H
  have hchart :=
    the_actual_knot_pole_is_one_smooth_chart_for_the_whole_open_cylinder G e
  have hd : fderiv ℝ G' (b, σ y) u =
      ψ (mvfderiv (𝓡 3) (fun x => (h.val x).val) y v) :=
    terminalDerivative (K := K) (e := e) σ hchart.2.1 hchart.2.2.1
      b hb g hg h he ψ y v
  have hval : G' (b, σ y) = ψ H :=
    congrArg (fun z : SU2 => ψ z.val) (he y)
  refine ⟨hval, ?_⟩
  rw [hd, hval]
  exact readRow ψ hψ (Γ.val y v) (A.val y v)
    (Γ.property.1 y v) (A.property.1 y v) (h.val y) _
    (inverseActionRow Γ A g₀ ha y v)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
      (_G : Completion.Geometry disk) (e : Bool)
      (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let K₀ := ASDGeometry.endKnot (K := K) e
    let Y := EndBase K e
    let F := ℝ × Model 3
    let σ := fun y : Y => stereographic' 3 (K₀ (1 : Circle)) y.val
    ∀ (Γ A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K₀) (g₀ : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge K₀),
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.act g₀ Γ = A →
    let h := KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Gauge.inv g₀
    ∀ b : ℝ, 2 < b →
    ∀ g : F → SU2,
    ContDiffOn ℝ ∞ (fun z => (g z).val) (Ioo 2 (b + 1) ×ˢ range σ) →
    (∀ y, g (b, σ y) = h.val y) →
    let G' := fun z => ψ (g z).val
    ∀ (y : Y) (v : TangentSpace (𝓡 3) y),
    let u : F := ((0 : ℝ), mfderiv (𝓡 3) (𝓡 3) σ y v)
    let H := (h.val y).val
    G' (b, σ y) = ψ H ∧ ‖G' (b, σ y)‖ = 1 ∧
      fderiv ℝ G' (b, σ y) u + ψ (Γ.val y v) * G' (b, σ y) -
        G' (b, σ y) * ψ (A.val y v) = 0 := the_inverse_end_gauge_cancels_all_three_actual_boundary_derivatives

end KnotHolonomy.ProofExecution20261113.OriginalTheInverseEndGaugeCancelsAllThreeActualBoundaryDerivatives
