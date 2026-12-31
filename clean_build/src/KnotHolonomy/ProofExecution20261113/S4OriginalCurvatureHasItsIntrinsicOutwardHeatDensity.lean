import KnotHolonomy.ProofExecution20261113.S4IdentityHeatIndexGluing
import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisLineCurvatureOnChartOverlaps

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B768:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B574_AND_B763_IMPORTS"

open S4StereographicMetric in
private theorem sphere_map_cover (p : S4) : ∃ (c : Bool) (x : E4), sphereMap c x = p := by
  by_cases hp : (p : E5) ≠ -RoundS4CyclicGeometry.north
  · refine ⟨false, RoundS4CyclicGeometry.chartZeroOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    exact RoundS4CyclicGeometry.chartZero_leftInverse p hp
  · have hn : (p : E5) ≠ RoundS4CyclicGeometry.north := by
      intro heq
      have hnorth : -RoundS4CyclicGeometry.north ≠ RoundS4CyclicGeometry.north := by
        intro he
        have hz := congrArg (fun v : E5 => v 0) he
        norm_num [RoundS4CyclicGeometry.north, PiLp.single_apply] at hz
      exact hnorth ((not_ne_iff.mp hp).symm.trans heq)
    refine ⟨true, RoundS4CyclicGeometry.chartInfinityOPH p, ?_⟩
    rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    exact RoundS4CyclicGeometry.chartInfinity_leftInverse p hn

private theorem basis_with_nonzero_volume (p : S4StereographicMetric.S4) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p),
      S4OutwardRoundVolume.outwardRoundVolume p b ≠ 0 := by
  obtain ⟨c, x, hPoint⟩ := sphere_map_cover p
  subst p
  let b := S4OutwardNativeOrientation.chartTangentBasis c x
  refine ⟨b, ne_of_gt ?_⟩
  rw [(S4OutwardRoundVolume.outwardRoundVolume_exact _).1]
  exact (S4OutwardNativeOrientation.orientation_iff_outward_det_positive _ b).1
    (S4OutwardNativeOrientation.chart_orientation c x)

private theorem alternating_basis_value {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : AlternatingMap ℝ V ℂ (Fin 4)) (b : Module.Basis (Fin 4) ℝ V) (e : Fin 4 → V) :
    a e = (b.det e : ℂ) * a b := by
  classical
  let m : ℝ →ₗ[ℝ] ℂ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (a b)
  have hBasis : a b = (m.compAlternatingMap b.det) b := by simp [m, b.det_self]
  have hAll : a = m.compAlternatingMap b.det := by
    refine b.ext_alternating (fun i hi => ?_)
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change a (b ∘ σ) = (m.compAlternatingMap b.det) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, hBasis]
  calc
    a e = (m.compAlternatingMap b.det) e := DFunLike.congr_fun hAll e
    _ = _ := by simp [m, Complex.real_smul]

set_option linter.unusedTactic false in
theorem the_original_curvature_has_its_intrinsic_outward_heat_density :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∃ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) ∧
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) ∧
  ∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (b : Module.Basis (Fin 4) ℝ (V p)),
    b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p →
    (∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
    density p = wedge a p hp b := by
  intro E A hA hC S4 V K wedge
  let hSelf (p : S4) : p ∈ (S4LocalTwistedCharts.fundamentalChart E p).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber p
  let originalTensor := fun p : S4 =>
    S4FundamentalGaugeCurvatureTensor.fundamental_gauge_curvature_tensor_and_action
      E A hA hC p p (hSelf p)
  let F (p : S4) : V p →ₗ[ℝ] V p →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (ContinuousLinearMap.coeLM ℝ).comp (Classical.choose (originalTensor p)).toLinearMap
  have hK (p : S4) (v w : V p) : K p p (hSelf p) v w = F p v w :=
    ((S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact
      E A hA hC p p (hSelf p)).1 v w).trans
      ((Classical.choose_spec (originalTensor p)).1 v w).symm
  have hDiag (p : S4) (v : V p) : F p v v = 0 :=
    (Classical.choose_spec (originalTensor p)).2.1 v
  have hSkew (p : S4) (v w : V p) : F p v w = -F p w v := by
    have hz := hDiag p (v + w)
    simp only [map_add, LinearMap.add_apply, hDiag, zero_add, add_zero] at hz
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz)
  let hWedge := fun p : S4 =>
    S4IdentityHeatIndexGluing.round_original_wedge_trace_covariant_on_all_frames p (F p) (hSkew p)
  let wedgeForm (p : S4) : AlternatingMap ℝ (V p) ℂ (Fin 4) :=
    Classical.choose (hWedge p)
  run_tac do liftM (recordBoundary "SAME_B210_AND_B202_NATIVE_CURVATURE")
  have hChart (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (e : Fin 4 → V p) : wedgeForm p e = wedge a p hp e := by
    let ca := S4LocalTwistedCharts.fundamentalChart E p
    let cb := S4LocalTwistedCharts.fundamentalChart E a
    let mat := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    let T := mat ((cb.continuousLinearMapAt ℂ p).toLinearMap.comp (ca.symmL ℂ p).toLinearMap)
    let U := mat ((ca.continuousLinearMapAt ℂ p).toLinearMap.comp (cb.symmL ℂ p).toLinearMap)
    have hOverlap :=
      S4OriginalFixedAxisLineCurvatureOnChartOverlaps.the_original_ordered_line_curvature_agrees_on_chart_overlaps
        E A hA hC p a p (hSelf p) hp (LinearIsometryEquiv.refl ℂ (E.Fiber p))
    have hUT : U * T = 1 := hOverlap.2.1
    have hChange (v w : V p) : K a p hp v w = T * F p v w * U := by
      calc
        _ = T * K p p (hSelf p) v w * U := (hOverlap.2.2.2 v w).1
        _ = _ := by rw [hK]
    have hEval := (Classical.choose_spec (hWedge p)).2.1 T U hUT e
    simpa only [wedge, hChange] using hEval
  run_tac do liftM (recordBoundary "ACTUAL_OVERLAP_AND_GAUGE_INVARIANT_WEDGE")
  let b := fun p : S4 => Classical.choose (basis_with_nonzero_volume p)
  let density (p : S4) : ℂ :=
    wedgeForm p (b p) / (S4OutwardRoundVolume.outwardRoundVolume p (b p) : ℂ)
  have hDensity (p : S4) (e : Fin 4 → V p) :
      wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p := by
    let vol := (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap
    have hnz : (vol (b p) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Classical.choose_spec (basis_with_nonzero_volume p))
    have hVol : vol e = vol (b p) * (b p).det e := by
      simpa only [AlternatingMap.smul_apply, smul_eq_mul] using
        DFunLike.congr_fun (vol.eq_smul_basis_det (b p)) e
    change wedgeForm p e = (vol e : ℂ) * (wedgeForm p (b p) / (vol (b p) : ℂ))
    rw [alternating_basis_value (wedgeForm p) (b p) e, hVol, Complex.ofReal_mul]
    field_simp [hnz]
  refine ⟨wedgeForm, density, hChart, hDensity, ?_⟩
  intro a p hp frame hOut hOrtho
  have hVol : S4OutwardRoundVolume.outwardRoundVolume p frame = 1 := by
    change (S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap frame = 1
    rw [(S4OutwardRoundVolume.outwardRoundVolume_exact p).2 frame hOut hOrtho, frame.det_self]
  calc
    density p = wedgeForm p frame := by
      simpa only [hVol, Complex.ofReal_one, one_mul] using (hDensity p frame).symm
    _ = wedge a p hp frame := hChart a p hp frame

run_cmd recordBoundary "ACTUAL_OUTWARD_VOLUME_DENSITY"

end KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity
