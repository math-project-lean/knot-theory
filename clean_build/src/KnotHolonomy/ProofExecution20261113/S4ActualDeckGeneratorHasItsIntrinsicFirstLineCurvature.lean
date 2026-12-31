import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisLineCurvatureOnChartOverlaps
import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisBivectorAndOrderedLineDensity

noncomputable section
open Set Filter Function Bundle Manifold KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Module
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise BigOperators Bundle
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature

universe u

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B774:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_391584eed74f_B774_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem ordered_exponentials_distinct (ν ell : ℕ) (hPos : 0 < 2 * ell) (hLt : 2 * ell < ν) :
    let θ := 2 * Real.pi / (ν : ℝ)
    Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ)) ≠
      Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ)) := by
  intro θ hExp
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hExp
  have him : -(ell : ℝ) * θ = (ell : ℝ) * θ + (m : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hm
  have hn : (0 : ℝ) < ν := by exact_mod_cast hPos.trans hLt
  have hp : (0 : ℝ) < 2 * ell := by exact_mod_cast hPos
  have hq : (2 : ℝ) * ell < ν := by exact_mod_cast hLt
  have hEqπ : (2 * Real.pi) * (-(2 * (ell : ℝ) / ν)) = (2 * Real.pi) * (m : ℝ) := by
    calc
      _ = -(ell : ℝ) * θ - (ell : ℝ) * θ := by dsimp [θ]; ring
      _ = _ := by nlinarith [him]
  have heq : -(2 * (ell : ℝ) / ν) = (m : ℝ) :=
    mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hEqπ
  have hfracPos : 0 < 2 * (ell : ℝ) / ν := div_pos hp hn
  have hfracLt : 2 * (ell : ℝ) / ν < 1 := (div_lt_one hn).2 hq
  have hlow : (-1 : ℤ) < m := by
    exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by rw [← heq]; linarith)
  have hhigh : m < (0 : ℤ) := by
    exact_mod_cast (show (m : ℝ) < (0 : ℝ) by rw [← heq]; linarith)
  omega

private theorem native_projector_first_eigenline {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Basis (Fin 2) ℂ V) (D : V →ₗ[ℂ] V) (a b : ℂ) (hab : a ≠ b)
    (ha : D (e 0) = a • e 0) (hb : D (e 1) = b • e 1) :
    let P : V →ₗ[ℂ] V := (a - b)⁻¹ • D - ((a - b)⁻¹ * b) • LinearMap.id
    P.comp P = P ∧ LinearMap.range P = LinearMap.ker (D - a • LinearMap.id) ∧
      Module.finrank ℂ (LinearMap.range P) = 1 := by
  intro P
  have hFixed (v : V) (hv : D v = a • v) : P v = v := by
    change (a-b)⁻¹ • D v - ((a-b)⁻¹ * b) • v = v
    rw [hv, smul_smul, ← sub_smul, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul]
  have hP₀ : P (e 0) = e 0 := hFixed (e 0) ha
  have hP₁ : P (e 1) = 0 := by
    change (a-b)⁻¹ • D (e 1) - ((a-b)⁻¹ * b) • e 1 = 0
    rw [hb, smul_smul, sub_self]
  have hProj (v : V) : P v = e.repr v 0 • e 0 := by
    have h : e.repr v 0 • e 0 + e.repr v 1 • e 1 = v := by
      simpa only [Fin.sum_univ_two] using e.sum_repr v
    calc
      _ = P (e.repr v 0 • e 0 + e.repr v 1 • e 1) := congrArg (fun w => P w) h.symm
      _ = _ := by rw [map_add, map_smul, map_smul, hP₀, hP₁, smul_zero, add_zero]
  let L : Submodule ℂ V := Submodule.span ℂ {e 0}
  have hRange : LinearMap.range P = L := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [hProj]
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_singleton (e 0)))
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨e 0,hP₀⟩
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    change P (P v) = P v
    rw [hProj v, map_smul, hP₀]
  · apply le_antisymm
    · rw [hRange]
      apply (Submodule.span_singleton_le_iff_mem _ _).2
      rw [LinearMap.mem_ker]
      change D (e 0) - a • e 0 = 0
      rw [ha, sub_self]
    · intro v hv
      have hv' : D v = a • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      exact ⟨v,hFixed v hv'⟩
  · rw [hRange]
    exact finrank_span_singleton (K := ℂ) (e.ne_zero 0)

run_cmd recordBoundary "DISTINCT_ORIGINAL_EIGENVALUES_AND_TRUE_RANK_ONE_PROJECTOR"

set_option linter.unusedTactic false in
theorem the_actual_deck_generator_has_its_intrinsic_first_line_curvature :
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
let Axis := ↥RoundS4CyclicGeometry.axis;
let E5 := S4StereographicMetric.E5;
let V := fun p : Axis => TangentSpace (𝓡 4) (p : S4);
let M := Matrix (Fin 2) (Fin 2) ℂ;
let Adapted := fun (p : Axis) (b : Basis (Fin 4) ℝ (V p)) =>
  b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation (p : S4) ∧
  (∀ i j, S4StereographicMetric.roundInner (p : S4) (b i) (b j) = if i = j then 1 else 0) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 2) = (EuclideanSpace.single 3 (1 : ℝ) : E5) ∧
  S4OutwardNativeOrientation.ambientColumn (p : S4) (b 3) = (EuclideanSpace.single 4 (1 : ℝ) : E5);
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let θ := 2 * Real.pi / (ν : ℝ);
  let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
  let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
  ∀ (lift : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (RoundS4CyclicGeometry.sphereRotate θ p)),
    let d : (p : Axis) → E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber (p : S4) :=
      fun p => Eq.mp
        (congrArg (fun y : S4 => E.Fiber (p : S4) ≃ₗᵢ[ℂ] E.Fiber y)
          (RoundS4CyclicGeometry.axis_fixed θ (p : S4) p.property))
        (lift (p : S4));
    (∀ p : Axis, ∃ e : Basis (Fin 2) ℂ (E.Fiber (p : S4)),
      d p (e 0) = eigFirst • e 0 ∧ d p (e 1) = eigOther • e 1) →
    (∀ p : Axis, ∃ b : Basis (Fin 4) ℝ (V p), Adapted p b) →
    let proj : (p : Axis) → E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4) :=
      fun p : Axis =>
      (eigFirst - eigOther)⁻¹ • (d p).toLinearEquiv.toLinearMap -
        ((eigFirst - eigOther)⁻¹ * eigOther) • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4));
    let readDeck := fun (a : S4) (p : Axis) =>
      let e := S4LocalTwistedCharts.fundamentalChart E a;
      LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        ((e.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
          ((d p).toLinearEquiv.toLinearMap.comp (e.symmL ℂ (p : S4)).toLinearMap));
    let readProj := fun (a : S4) (p : Axis) =>
      let e := S4LocalTwistedCharts.fundamentalChart E a;
      LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        ((e.continuousLinearMapAt ℂ (p : S4)).toLinearMap.comp
          ((proj p).comp (e.symmL ℂ (p : S4)).toLinearMap));
    eigFirst ≠ eigOther ∧
    (∀ p : Axis, (proj p).comp (proj p) = proj p ∧
      LinearMap.range (proj p) = LinearMap.ker
        ((d p).toLinearEquiv.toLinearMap - eigFirst • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4))) ∧
      Module.finrank ℂ (LinearMap.range (proj p)) = 1) ∧
    (∀ (a : S4) (p : Axis), (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet →
      readProj a p = (eigFirst - eigOther)⁻¹ • (readDeck a p - eigOther • (1 : M))) ∧
    ∃ (axisBivector : (p : Axis) → ⋀[ℝ]^2 (V p)) (lineCurvature : Axis → ℂ),
      (∀ (p : Axis) (b : Basis (Fin 4) ℝ (V p)), Adapted p b →
        axisBivector p = exteriorPower.ιMulti ℝ 2 ![b 0,b 1]) ∧
      ∀ (a : S4) (p : Axis) (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
        let F := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
          E A hA hC a (p : S4) hp (axisBivector p);
        lineCurvature p = Matrix.trace (readProj a p * F) := by
  classical
  intro E A hA hC S4 Axis E5 V M Adapted ν ell hPos hLt θ eigFirst eigOther lift d hEigen
    hAdapted proj readDeck readProj
  have hDistinct : eigFirst ≠ eigOther := ordered_exponentials_distinct ν ell hPos hLt
  have hProjector (p : Axis) :
      (proj p).comp (proj p) = proj p ∧
        LinearMap.range (proj p) = LinearMap.ker ((d p).toLinearEquiv.toLinearMap -
          eigFirst • (LinearMap.id : E.Fiber (p : S4) →ₗ[ℂ] E.Fiber (p : S4))) ∧
        Module.finrank ℂ (LinearMap.range (proj p)) = 1 := by
    obtain ⟨basis, hFirst, hOther⟩ := hEigen p
    exact native_projector_first_eigenline basis (d p).toLinearEquiv.toLinearMap
      eigFirst eigOther hDistinct hFirst hOther
  have hRead (a : S4) (p : Axis)
      (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) :
      readProj a p = (eigFirst - eigOther)⁻¹ • (readDeck a p - eigOther • (1 : M)) := by
    let e := S4LocalTwistedCharts.fundamentalChart E a
    let L := (e.continuousLinearMapAt ℂ (p : S4)).toLinearMap
    let R := (e.symmL ℂ (p : S4)).toLinearMap
    let D := (d p).toLinearEquiv.toLinearMap
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    let mat := LinearMap.toMatrixAlgEquiv b
    let α := (eigFirst - eigOther)⁻¹
    have hi (v : ASDSectors.SU2Model) : L (R v) = v := e.continuousLinearMapAt_symmL hp v
    have hMap : L.comp ((proj p).comp R) =
        α • (L.comp (D.comp R) - eigOther • (1 : ASDSectors.SU2Model →ₗ[ℂ] ASDSectors.SU2Model)) := by
      apply LinearMap.ext
      intro v
      change L (α • D (R v) - (α * eigOther) • R v) = α • (L (D (R v)) - eigOther • v)
      rw [map_sub, map_smul, map_smul, hi, smul_sub, smul_smul]
    change mat (L.comp ((proj p).comp R)) = α • (mat (L.comp (D.comp R)) - eigOther • (1 : M))
    rw [hMap, map_smul, map_sub, map_smul, map_one]
  run_tac do liftM (recordBoundary "SAME_TRANSPORTED_DECK_PROJECTOR_IN_EACH_CHART")
  refine ⟨hDistinct,hProjector,hRead,?_⟩
  let basisAt (p : Axis) : Basis (Fin 4) ℝ (V p) := Classical.choose (hAdapted p)
  have hBasis (p : Axis) : Adapted p (basisAt p) := Classical.choose_spec (hAdapted p)
  let axisBivector (p : Axis) : ⋀[ℝ]^2 (V p) :=
    exteriorPower.ιMulti ℝ 2 ![basisAt p 0,basisAt p 1]
  have href (p : Axis) :
      (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E (p : S4)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber (p : S4)
  let K (p : Axis) (a : S4)
      (hp : (p : S4) ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet) : M :=
    S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors
      E A hA hC a (p : S4) hp (axisBivector p)
  let lineCurvature (p : Axis) : ℂ := Matrix.trace (readProj (p : S4) p * K p (p : S4) (href p))
  refine ⟨axisBivector,lineCurvature,?_,?_⟩
  · intro p b hb
    exact (S4OriginalFixedAxisBivectorAndOrderedLineDensity.the_original_fixed_axis_bivector_and_line_density_agree
      E A hA hC (p : S4) (p : S4) (p : S4) (href p) (href p) (d p) p.property
        (basisAt p) b (hBasis p) hb).1
  run_tac do liftM (recordBoundary "ORIGINAL_B769_COMMON_AXIS_BIVECTOR")
  intro a p hp F
  have hOverlap :=
    S4OriginalFixedAxisLineCurvatureOnChartOverlaps.the_original_ordered_line_curvature_agrees_on_chart_overlaps
      E A hA hC (p : S4) a (p : S4) (href p) hp (d p)
  have hShift :
      Matrix.trace ((readDeck a p - eigOther • (1 : M)) * K p a hp) =
        Matrix.trace ((readDeck (p : S4) p - eigOther • (1 : M)) * K p (p : S4) (href p)) :=
    (hOverlap.2.2.2 (basisAt p 0) (basisAt p 1)).2.1 eigOther
  have hScaled := congrArg (fun x : ℂ => (eigFirst - eigOther)⁻¹ • x) hShift.symm
  change Matrix.trace (readProj (p : S4) p * K p (p : S4) (href p)) =
    Matrix.trace (readProj a p * K p a hp)
  rw [hRead (p : S4) p (href p), hRead a p hp]
  simpa only [smul_mul_assoc, Matrix.trace_smul] using hScaled

run_cmd recordBoundary "ORIGINAL_CHART_INDEPENDENT_LINE_TRACE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualDeckGeneratorHasItsIntrinsicFirstLineCurvature
