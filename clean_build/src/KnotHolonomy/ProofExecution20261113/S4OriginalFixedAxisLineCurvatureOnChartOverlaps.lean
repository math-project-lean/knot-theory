import KnotHolonomy.ProofExecution20261113.S4NativeGaugeCurvatureBivector

noncomputable section
open Set Filter Bundle Manifold
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisLineCurvatureOnChartOverlaps

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B763:{stage}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0b89fd32a1c0_B763_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev S4 := S4StereographicMetric.S4
private abbrev Model := ASDSectors.SU2Model
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private theorem smooth_section_with_value
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : S4 → Type*}
    [∀ q, AddCommGroup (E q)] [∀ q, Module ℝ (E q)]
    [TopologicalSpace (TotalSpace F E)] [∀ q, TopologicalSpace (E q)]
    [∀ q, IsTopologicalAddGroup (E q)] [∀ q, ContinuousSMul ℝ (E q)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E (𝓡 4)]
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → S4))
    [MemTrivializationAtlas e] (p : S4) (hp : p ∈ e.baseSet) (z : E p) :
    ∃ σ : (q : S4) → E q,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q => TotalSpace.mk' F q (σ q)) ∧ σ p = z := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (e.open_baseSet.mem_nhds hp)
  let u₀ := e.continuousLinearMapAt ℝ p z
  let s : (q : S4) → E q := fun q => e.symmL ℝ q u₀
  have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
      (fun q => TotalSpace.mk' F q (s q)) e.baseSet := by
    intro q hq
    apply ContMDiffAt.contMDiffWithinAt
    have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q : S4 => TotalSpace.mk' F q u₀) q := by
      rw [Bundle.contMDiffAt_section]
      exact contMDiffAt_const
    exact (e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq).clm_bundle_apply hc
  refine ⟨fun q => χ q • s q, ?_, ?_⟩
  · exact χ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hχ hs
  · have hχp : χ p = 1 := χ.eventuallyEq_one.self_of_nhds
    change χ p • e.symmL ℝ p (e.continuousLinearMapAt ℝ p z) = z
    rw [hχp, one_smul, e.symmL_continuousLinearMapAt hp]

private theorem smooth_tangent_with_value
    (p : S4) (v : TangentSpace (𝓡 4) p) :
    ∃ X : S4NativeGlobalCurvature.SmoothField, X p = v := by
  let E := (TangentSpace (𝓡 4) : S4 → Type)
  let e := trivializationAt S4StereographicMetric.E4 E p
  have hp : p ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt S4StereographicMetric.E4 E p
  let _ : MemTrivializationAtlas e :=
    (inferInstance : MemTrivializationAtlas (trivializationAt S4StereographicMetric.E4 E p))
  obtain ⟨X, hX, hv⟩ := smooth_section_with_value e p hp v
  exact ⟨⟨X, hX⟩, hv⟩

run_cmd recordBoundary "TRUE_GLOBAL_SECTION_AND_TANGENT_EXTENSIONS"

private theorem read_euclidean_matrix (A : Mat2) :
    LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      (Matrix.toEuclideanLin A) = A := by
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis (Matrix.toEuclideanLin A) = A
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

private theorem shifted_trace_conjugate
    (T U Ma Mb Fa Fb : Mat2) (hTU : T * U = 1) (hUT : U * T = 1)
    (hMa : Mb = T * Ma * U) (hFa : Fb = T * Fa * U) (eig : ℂ) :
    Matrix.trace ((Mb - eig • (1 : Mat2)) * Fb) =
      Matrix.trace ((Ma - eig • (1 : Mat2)) * Fa) := by
  let Q := Ma - eig • (1 : Mat2)
  have hQ : T * Q * U = Mb - eig • (1 : Mat2) := by
    change T * (Ma - eig • (1 : Mat2)) * U = _
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hTU, hMa]
  rw [← hQ, hFa]
  have hProd : (T * Q * U) * (T * Fa * U) = T * (Q * Fa) * U := calc
    _ = (T * Q) * ((U * T) * Fa) * U := by simp only [mul_assoc]
    _ = _ := by simp only [hUT, one_mul, mul_assoc]
  rw [hProd, Matrix.trace_mul_comm, ← mul_assoc, hUT, one_mul]

private theorem shifted_trace_of_diagonal (a b : ℂ) (F : Mat2) :
    Matrix.trace ((Matrix.diagonal ![a,b] - b • (1 : Mat2)) * F) =
      (a - b) * F 0 0 := by
  have hShift : Matrix.diagonal ![a,b] - b • (1 : Mat2) = Matrix.diagonal ![a-b,0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hShift]
  simp [Matrix.trace_fin_two, Matrix.diagonal_mul]

run_cmd recordBoundary "MATRIX_TRACE_AND_ORDERED_DIAGONAL"

set_option linter.unusedTactic false in
theorem the_original_ordered_line_curvature_agrees_on_chart_overlaps :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q)
  (a b p : S4StereographicMetric.S4)
  (ha : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
  (hb : p ∈ (S4LocalTwistedCharts.fundamentalChart E b).baseSet)
  (d : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber p),
let ca := S4LocalTwistedCharts.fundamentalChart E a;
let cb := S4LocalTwistedCharts.fundamentalChart E b;
let bs := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
let mat := LinearMap.toMatrixAlgEquiv bs;
let Ma := mat ((ca.continuousLinearMapAt ℂ p).toLinearMap.comp
  (d.toLinearEquiv.toLinearMap.comp (ca.symmL ℂ p).toLinearMap));
let Mb := mat ((cb.continuousLinearMapAt ℂ p).toLinearMap.comp
  (d.toLinearEquiv.toLinearMap.comp (cb.symmL ℂ p).toLinearMap));
let T := mat ((cb.continuousLinearMapAt ℂ p).toLinearMap.comp (ca.symmL ℂ p).toLinearMap);
let U := mat ((ca.continuousLinearMapAt ℂ p).toLinearMap.comp (cb.symmL ℂ p).toLinearMap);
let Ka := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p ha;
let Kb := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC b p hb;
T * U = 1 ∧ U * T = 1 ∧ Mb = T * Ma * U ∧
∀ v w : TangentSpace (𝓡 4) p,
  let Fa := Ka (exteriorPower.ιMulti ℝ 2 ![v,w]);
  let Fb := Kb (exteriorPower.ιMulti ℝ 2 ![v,w]);
  Fb = T * Fa * U ∧
  (∀ eigOther : ℂ, Matrix.trace ((Mb - eigOther • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Fb) =
    Matrix.trace ((Ma - eigOther • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Fa)) ∧
  ∀ eigFirst eigOther : ℂ, eigFirst ≠ eigOther →
    Ma = Matrix.diagonal ![eigFirst,eigOther] → Mb = Matrix.diagonal ![eigFirst,eigOther] →
    Fb 0 0 = Fa 0 0 := by
  intro E A hA hC a b p ha hb d ca cb bs mat Ma Mb T U Ka Kb
  let ar := (ca.continuousLinearMapAt ℂ p).toLinearMap
  let br := (cb.continuousLinearMapAt ℂ p).toLinearMap
  let aS := (ca.symmL ℂ p).toLinearMap
  let bS := (cb.symmL ℂ p).toLinearMap
  let g := d.toLinearEquiv.toLinearMap
  have haL (z : E.Fiber p) : aS (ar z) = z :=
    ca.symmL_continuousLinearMapAt ha z
  have hbL (z : E.Fiber p) : bS (br z) = z :=
    cb.symmL_continuousLinearMapAt hb z
  have haR (z : Model) : ar (aS z) = z :=
    ca.continuousLinearMapAt_symmL ha z
  have hbR (z : Model) : br (bS z) = z :=
    cb.continuousLinearMapAt_symmL hb z
  have hTU : T * U = 1 := by
    change mat (br.comp aS) * mat (ar.comp bS) = 1
    rw [← map_mul, ← map_one mat]
    apply congrArg mat
    apply LinearMap.ext
    intro z
    change br (aS (ar (bS z))) = z
    rw [haL, hbR]
  have hUT : U * T = 1 := by
    change mat (ar.comp bS) * mat (br.comp aS) = 1
    rw [← map_mul, ← map_one mat]
    apply congrArg mat
    apply LinearMap.ext
    intro z
    change ar (bS (br (aS z))) = z
    rw [hbL, haR]
  have hMb : Mb = T * Ma * U := by
    change mat (br.comp (g.comp bS)) =
      mat (br.comp aS) * mat (ar.comp (g.comp aS)) * mat (ar.comp bS)
    rw [← map_mul, ← map_mul]
    apply congrArg mat
    apply LinearMap.ext
    intro z
    change br (g (bS z)) = br (aS (ar (g (aS (ar (bS z))))))
    simp only [haL]
  run_tac do liftM (recordBoundary "SAME_DECK_ACTION_AND_INVERSE_FRAME_MAPS")
  refine ⟨hTU, hUT, hMb, ?_⟩
  intro v w Fa Fb
  obtain ⟨X, hX⟩ := smooth_tangent_with_value p v
  obtain ⟨Y, hY⟩ := smooth_tangent_with_value p w
  have actA := (S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact
    E A hA hC a p ha).2.2.2
  have actB := (S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors_exact
    E A hA hC b p hb).2.2.2
  have hComp :
      Matrix.toEuclideanLin Fb = (br.comp aS) * Matrix.toEuclideanLin Fa * (ar.comp bS) := by
    apply LinearMap.ext
    intro z
    let _ : MemTrivializationAtlas cb :=
      (inferInstance : MemTrivializationAtlas (S4LocalTwistedCharts.fundamentalChart E b))
    obtain ⟨σ, hσ, hσp⟩ := smooth_section_with_value cb p hb (bS z)
    let bracket := _root_.VectorField.mlieBracket (𝓡 4) (fun q => X q) (fun q => Y q) p
    let k := A (fun q => A σ q (Y q)) p (X p) -
      A (fun q => A σ q (X q)) p (Y p) - A σ p bracket
    have hActionA := actA X Y σ hσ
    have hActionB := actB X Y σ hσ
    have hKa : Ka (exteriorPower.ιMulti ℝ 2 ![X p,Y p]) = Fa := by rw [hX, hY]
    have hKb : Kb (exteriorPower.ιMulti ℝ 2 ![X p,Y p]) = Fb := by rw [hX, hY]
    change ar k = Matrix.toEuclideanLin (Ka (exteriorPower.ιMulti ℝ 2 ![X p,Y p]))
      (ar (σ p)) at hActionA
    change br k = Matrix.toEuclideanLin (Kb (exteriorPower.ιMulti ℝ 2 ![X p,Y p]))
      (br (σ p)) at hActionB
    rw [hKa, hσp] at hActionA
    rw [hKb, hσp, hbR] at hActionB
    change Matrix.toEuclideanLin Fb z = br (aS (Matrix.toEuclideanLin Fa (ar (bS z))))
    calc
      _ = br k := hActionB.symm
      _ = br (aS (ar k)) := congrArg br (haL k).symm
      _ = _ := congrArg (fun u => br (aS u)) hActionA
  have hFb : Fb = T * Fa * U := by
    calc
      Fb = mat (Matrix.toEuclideanLin Fb) := (read_euclidean_matrix Fb).symm
      _ = mat (br.comp aS) * mat (Matrix.toEuclideanLin Fa) * mat (ar.comp bS) := by
        rw [hComp, map_mul, map_mul]
      _ = T * Fa * U := by rw [show mat (Matrix.toEuclideanLin Fa) = Fa from read_euclidean_matrix Fa]
  run_tac do liftM (recordBoundary "ONE_ORIGINAL_COMMUTATOR_IN_THE_TWO_CHARTS")
  have hTrace (eigOther : ℂ) :
      Matrix.trace ((Mb - eigOther • (1 : Mat2)) * Fb) =
        Matrix.trace ((Ma - eigOther • (1 : Mat2)) * Fa) :=
    shifted_trace_conjugate T U Ma Mb Fa Fb hTU hUT hMb hFb eigOther
  refine ⟨hFb, hTrace, ?_⟩
  intro eigFirst eigOther hne hMaDiag hMbDiag
  have h := hTrace eigOther
  simp only [hMaDiag, hMbDiag, shifted_trace_of_diagonal] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hne) h

run_cmd recordBoundary "SAME_ORDERED_EIGENLINE_COMPONENT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisLineCurvatureOnChartOverlaps
