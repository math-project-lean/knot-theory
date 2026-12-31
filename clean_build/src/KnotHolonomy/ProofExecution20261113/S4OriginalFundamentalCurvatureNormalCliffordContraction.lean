import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature
import KnotHolonomy.ProofExecution20261113.S4ActualCovariantHessianTensor
import KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4OriginalFundamentalCurvatureNormalCliffordContraction

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B707:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_856762db0364_B707_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"


private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev SpinMatrix := S4NativeClifford.M
private abbrev GaugeMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Fundamental := ASDSectors.SU2Model
private abbrev Spin := S4NativeSpinBundles.H4
private abbrev Tensor := Spin ⊗[ℂ] Fundamental
private abbrev TensorEnd := Tensor →ₗ[ℂ] Tensor

private theorem fundamental_frame_column_smooth (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (a : S4) (j : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Fundamental)) ∞
      (fun q => Bundle.TotalSpace.mk' Fundamental q
        ((S4LocalTwistedCharts.fundamentalChart E a).symmL ℂ q
          ((EuclideanSpace.basisFun (Fin 2) ℂ) j)))
      (S4LocalTwistedCharts.fundamentalChart E a).baseSet := by
  let chart := S4LocalTwistedCharts.fundamentalChart E a
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  have hf := chart.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hq
  have hc : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Fundamental)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' Fundamental x
        ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) q := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4)
      (c := (EuclideanSpace.basisFun (Fin 2) ℂ) j) (x := q))
  apply (hf.clm_bundle_apply hc).congr_of_eventuallyEq
  filter_upwards [chart.open_baseSet.mem_nhds hq] with x hx
  congr 1
  rw [chart.symmL_apply hx, chart.symmL_apply hx]

private theorem actual_matrix_action_column (M : GaugeMatrix) (i j : Fin 2) :
    (S4NativeSpinBundles.matrixActionComplex M ((EuclideanSpace.basisFun (Fin 2) ℂ) j)) i =
      M i j := by
  rw [(S4NativeSpinBundles.matrixActionCLM_values M _).1,
    S4NativeSpinBundles.matrixAction, EuclideanSpace.basisFun_apply]
  change (M *ᵥ Pi.single j (1 : ℂ)) i = _
  rw [Matrix.mulVec_single_one]
  rfl

private def ambientGammaLinear : E5 →ₗ[ℝ] SpinMatrix where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, Finset.sum_add_distrib, add_smul]
  map_smul' r x := by
    simp only [S4AmbientClifford.G, PiLp.smul_apply, Complex.ofReal_mul, Finset.smul_sum,
      ← smul_assoc, Complex.real_smul, smul_eq_mul, RingHom.id_apply]

private def ambientColumnLinear (p : S4) : Tangent p →L[ℝ] E5 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)).toContinuousLinearMap ∘L
    mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p

private def cliffordLinear (p : S4) : Tangent p →ₗ[ℝ] SpinMatrix where
  toFun := S4NativeClifford.nativeClifford p
  map_add' u v := by
    change S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p (u + v)) =
      S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p u) +
        S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p v)
    rw [map_add, map_add, mul_add]
  map_smul' r v := by
    change S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p (r • v)) =
      r • (S4AmbientClifford.G (p : E5) * ambientGammaLinear (ambientColumnLinear p v))
    rw [map_smul, map_smul, mul_smul_comm]

private def cliffordBilinear (p : S4) : Tangent p →ₗ[ℝ] Tangent p →ₗ[ℝ] SpinMatrix :=
  LinearMap.mk₂ ℝ (fun u v => cliffordLinear p u * cliffordLinear p v)
    (fun _ _ _ => by simp only [map_add, add_mul])
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc])
    (fun _ _ _ => by simp only [map_add, mul_add])
    (fun _ _ _ => by simp only [map_smul, mul_smul_comm])

private def tensorAction : SpinMatrix →ₗ[ℂ] GaugeMatrix →ₗ[ℂ] TensorEnd :=
  let spin : SpinMatrix →ₗ[ℂ] Spin →ₗ[ℂ] Spin := Matrix.toEuclideanLin.toLinearMap
  let gauge : GaugeMatrix →ₗ[ℂ] Fundamental →ₗ[ℂ] Fundamental :=
    (ContinuousLinearMap.coeLM ℂ).comp S4NativeSpinBundles.matrixActionComplex.toLinearMap
  ((TensorProduct.mapBilinear (RingHom.id ℂ) Spin Fundamental Spin Fundamental).compl₂ gauge).comp spin

private def tensorActionReal : SpinMatrix →ₗ[ℝ] GaugeMatrix →ₗ[ℝ] TensorEnd :=
  LinearMap.mk₂ ℝ (fun s g => tensorAction s g)
    (fun s t g => (tensorAction.flip g).map_add s t)
    (fun r s g => ((tensorAction.flip g).restrictScalars ℝ).map_smul r s)
    (fun s g h => (tensorAction s).map_add g h)
    (fun r s g => ((tensorAction s).restrictScalars ℝ).map_smul r g)

run_cmd recordBoundary "FUNDAMENTAL_FRAME_AND_TENSOR_ACTION_INTERFACES"

set_option linter.unusedTactic false in
theorem the_original_fundamental_curvature_and_its_clifford_contraction_use_the_same_normal_columns :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (s : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q) →
  ∀ (a p : S4), p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet →
  let W := S4NativeGlobalCurvature.SmoothField;
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  let γ := fun (X : W) (q : S4) => S4FundamentalConnectionCoordinates.fundamentalGamma E A a q (X q);
  let actualCurvature := fun (X Y : W) =>
    mvfderiv (𝓡 4) (γ Y) p (X p) - mvfderiv (𝓡 4) (γ X) p (Y p) -
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a p
      (_root_.VectorField.mlieBracket (𝓡 4) (fun q : S4 => X q) (fun q : S4 => Y q) p) +
    γ X p * γ Y p - γ Y p * γ X p;
  ∃ F : TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] M,
    (∀ X Y : W, F (X p) (Y p) = actualCurvature X Y) ∧
    (∀ v w, F v w = -(F w v)) ∧
    (∀ v, F v v = 0) ∧
    ∀ (center : S4),
    let V := (ℝ ∙ (center : E5))ᗮ;
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (N : E4 → S4),
      (∀ z : E4, (N z : E5) = Real.cos ‖z‖ • (center : E5) + Real.sinc ‖z‖ • ((e z : V) : E5)) →
    ∀ (r : ℝ), 0 < r → r < Real.pi / 2 →
    ∀ (x : E4), x ∈ Metric.ball (0 : E4) r → ∀ hp : N x = p,
    let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let DN := fderiv ℝ (fun y : E4 => (N y : E5)) x;
    let G : Matrix (Fin 4) (Fin 4) ℝ := fun i j => inner ℝ (DN (b i)) (DN (b j));
    let gi := @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv G;
    let col : Fin 4 → TangentSpace (𝓡 4) p := fun i => hp ▸ S4NativeProjectedConnection.tangentProjection (N x) (DN (b i));
    let X := fun i : Fin 5 => S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
    let c := S4NativeClifford.nativeClifford p;
    let Wamb := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model;
    let action := fun (v₁ v₂ w₁ w₂ : TangentSpace (𝓡 4) p) (z : Wamb) =>
      TensorProduct.map (Matrix.toEuclideanLin (c v₁ * c w₁))
        (S4NativeSpinBundles.matrixActionComplex (F v₂ w₂)).toLinearMap z;
    ∀ z : Wamb,
      (∑ a : Fin 5, ∑ b : Fin 5, action (X a) (X a) (X b) (X b) z) =
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (gi i k * gi j l) • action (col i) (col k) (col j) (col l) z
:= by
  classical
  intro E A hA hC a p hp W M γ actualCurvature
  let chart := S4LocalTwistedCharts.fundamentalChart E a
  obtain ⟨χ, -, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
      (chart.open_baseSet.mem_nhds hp)
  let b₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  let σ (j : Fin 2) (q : S4) : E.Fiber q := χ q • chart.symmL ℂ q (b₂ j)
  have hσ (j : Fin 2) :
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Fundamental)) ∞
        (fun q => Bundle.TotalSpace.mk' Fundamental q (σ j q)) :=
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport chart.open_baseSet hχ
      (fundamental_frame_column_smooth E a j)
  have hColumn (j : Fin 2) : chart.continuousLinearMapAt ℂ p (σ j p) = b₂ j := by
    change chart.continuousLinearMapAt ℂ p (χ p • chart.symmL ℂ p (b₂ j)) = b₂ j
    rw [χ.eq_one, one_smul, chart.continuousLinearMapAt_symmL hp]
  run_tac do liftM (recordBoundary "ACTUAL_GLOBAL_CUTOFF_FUNDAMENTAL_COLUMNS_AT_P")
  have hH (j : Fin 2) :=
    S4ActualCovariantHessianTensor.the_same_covariant_hessian_is_a_native_bilinear_tensor_with_its_curvature_skew_part
      Fundamental E.Fiber A hA (σ j) (hσ j) p
  choose Hess hHess using hH
  let H (j : Fin 2) : Tangent p →ₗ[ℝ] Tangent p →ₗ[ℝ] E.Fiber p :=
    (ContinuousLinearMap.coeLM ℝ).comp (Hess j).toLinearMap
  let alt (j : Fin 2) := H j - (H j).flip
  let C := ((chart.continuousLinearMapAt ℂ p).restrictScalars ℝ).toLinearMap
  let F : Tangent p →ₗ[ℝ] Tangent p →ₗ[ℝ] GaugeMatrix :=
    LinearMap.mk₂ ℝ (fun v w i j => C (alt j v w) i)
      (fun v v' w => by
        refine Matrix.ext (fun i j => ?_)
        change C (alt j (v+v') w) i = C (alt j v w) i + C (alt j v' w) i
        simp only [map_add, LinearMap.add_apply, PiLp.add_apply])
      (fun r v w => by
        refine Matrix.ext (fun i j => ?_)
        change C (alt j (r • v) w) i = r • C (alt j v w) i
        simp only [map_smul, LinearMap.smul_apply, PiLp.smul_apply])
      (fun v w w' => by
        refine Matrix.ext (fun i j => ?_)
        change C (alt j v (w+w')) i = C (alt j v w) i + C (alt j v w') i
        simp only [map_add, PiLp.add_apply])
      (fun r v w => by
        refine Matrix.ext (fun i j => ?_)
        change C (alt j v (r • w)) i = r • C (alt j v w) i
        simp only [map_smul, PiLp.smul_apply])
  have hF (v w : Tangent p) (i j : Fin 2) :
      F v w i j = (chart.continuousLinearMapAt ℂ p (Hess j v w - Hess j w v)) i := rfl
  have hCurvature (X Y : W) : F (X p) (Y p) = actualCurvature X Y := by
    have hX : S4NativeProjectedConnection.FieldMDiffAt X p :=
      X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hY : S4NativeProjectedConnection.FieldMDiffAt Y p :=
      Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    refine Matrix.ext (fun i j => ?_)
    rw [hF, (hHess j).2 X Y hX hY]
    have hAction :=
      S4FundamentalGaugeCoordinateCurvature.fundamental_gauge_cartan_coordinate
        E A hA hC a p hp X Y (σ j) (hσ j)
    change _ = S4NativeSpinBundles.matrixActionComplex (actualCurvature X Y)
      (chart.continuousLinearMapAt ℂ p (σ j p)) at hAction
    rw [hColumn j] at hAction
    exact (congrArg (fun s : Fundamental => s i) hAction).trans
      (actual_matrix_action_column (actualCurvature X Y) i j)
  have hSkew (v w : Tangent p) : F v w = -(F w v) := by
    refine Matrix.ext (fun i j => ?_)
    rw [Matrix.neg_apply, hF, hF, ← PiLp.neg_apply, ← map_neg, neg_sub]
  have hSelf (v : Tangent p) : F v v = 0 := by
    refine Matrix.ext (fun i j => ?_)
    simp only [hF, sub_self, map_zero, PiLp.zero_apply, Matrix.zero_apply]
  run_tac do liftM (recordBoundary "B699_AND_B195_SAME_ACTUAL_SKEW_FUNDAMENTAL_CURVATURE")
  refine ⟨F, hCurvature, hSkew, hSelf, ?_⟩
  intro center V e N hN r hr hrπ x hx hpoint
  cases hpoint
  intro b DN G gi col X c Wamb action z
  let S := cliffordBilinear (N x)
  have hTrace :=
    (S4SameNormalProjectedConnectionTrace.the_actual_normal_chart_has_the_same_projected_levi_civita_connection_and_trace.{0}
      center e N hN r hr hrπ).2.2.2.2.2 x hx
  have hOperator :
      (∑ a : Fin 5, ∑ b : Fin 5, tensorActionReal (S (X a) (X b)) (F (X a) (X b))) =
        ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
          (gi i k * gi j l) • tensorActionReal (S (col i) (col j)) (F (col k) (col l)) := by
    -- Apply the normal trace to the two variables belonging to each ambient direction.
    have hLeft (v w : Tangent (N x)) :
        (∑ a : Fin 5, tensorActionReal (S (X a) v) (F (X a) w)) =
          ∑ i : Fin 4, ∑ k : Fin 4, gi i k • tensorActionReal (S (col i) v) (F (col k) w) := by
      let T : Tangent (N x) →ₗ[ℝ] Tangent (N x) →ₗ[ℝ] TensorEnd :=
        (tensorActionReal.compl₂ (F.flip w)).comp (S.flip v)
      exact hTrace TensorEnd T
    have hRight (v w : Tangent (N x)) :
        (∑ a : Fin 5, tensorActionReal (S v (X a)) (F w (X a))) =
          ∑ j : Fin 4, ∑ l : Fin 4, gi j l • tensorActionReal (S v (col j)) (F w (col l)) := by
      let T : Tangent (N x) →ₗ[ℝ] Tangent (N x) →ₗ[ℝ] TensorEnd :=
        (tensorActionReal.compl₂ (F w)).comp (S v)
      exact hTrace TensorEnd T
    rw [Finset.sum_comm]
    simp_rw [hLeft]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.smul_sum, hRight]
    simp only [Finset.smul_sum, smul_smul]
  have hApply (v₁ v₂ w₁ w₂ : Tangent (N x)) :
      tensorActionReal (S v₁ w₁) (F v₂ w₂) z = action v₁ v₂ w₁ w₂ z := rfl
  run_tac do liftM (recordBoundary "B698_TRACE_TWICE_ON_THE_SAME_FOUR_TANGENT_SLOTS")
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, hApply] using
    congrArg (fun Q : TensorEnd => Q z) hOperator

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalFundamentalCurvatureNormalCliffordContraction
