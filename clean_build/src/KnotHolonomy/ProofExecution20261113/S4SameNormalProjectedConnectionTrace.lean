import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4SameNativeNormalMetricAndVolumeJets

noncomputable section
open Set Filter Function Manifold Module _root_.Topology KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators Pointwise Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B698:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_3f8cb5e52949_B698_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"


private abbrev ambientColumn := S4OutwardNativeOrientation.ambientColumn
private abbrev tangentProjection := S4NativeProjectedConnection.tangentProjection

private theorem inverse_gram_sum (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : G.det ≠ 0) (a : Fin 4 → ℝ) (k : Fin 4) :
    (∑ l, G⁻¹ k l * (∑ j, G l j * a j)) = a k := by
  classical
  calc
    (∑ l, G⁻¹ k l * (∑ j, G l j * a j)) =
        ∑ l, ∑ j, (G⁻¹ k l * G l j) * a j := by simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j, (G⁻¹ * G) k j * a j := by
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    _ = a k := by
      rw [Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG)]
      simp [Matrix.one_apply, ite_mul]

private theorem resolve_projection (p : S4) (f : Fin 4 → TangentSpace (𝓡 4) p)
    (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hGram : ∀ i j, G i j = inner ℝ (ambientColumn p (f i)) (ambientColumn p (f j)))
    (hG : G.det ≠ 0) (v : E5) :
    tangentProjection p v =
      ∑ k, ∑ l, (G⁻¹ k l * inner ℝ (ambientColumn p (f l)) v) • f k := by
  classical
  let C : TangentSpace (𝓡 4) p →ₗ[ℝ] E5 :=
    (S4NativeProjectedConnection.OrthogonalTangent p).subtype.comp
      (S4NativeProjectedConnection.ambientTangentEquiv p).toLinearMap
  have hC (w : TangentSpace (𝓡 4) p) : C w = ambientColumn p w :=
    congrFun (congrFun S4NativeProjectedConnection.projected_data_values.1 p) w
  have hCOrth (w : TangentSpace (𝓡 4) p) : inner ℝ (C w) (p : E5) = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (S4NativeProjectedConnection.ambientTangentEquiv p w).property
  have hProj (l : Fin 4) : inner ℝ (C (f l)) (C (tangentProjection p v)) = inner ℝ (C (f l)) v := by
    have hValue : C (tangentProjection p v) = v - inner ℝ (p : E5) v • (p : E5) :=
      (hC _).trans (S4NativeProjectedConnection.projection_values.1 p v)
    rw [hValue, inner_sub_right, real_inner_smul_right, hCOrth, mul_zero, sub_zero]
  have hInnerSum (l : Fin 4) (a : Fin 4 → ℝ) :
      inner ℝ (C (f l)) (C (∑ j, a j • f j)) = ∑ j, G l j * a j := by
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
    simp only [hC, hGram, mul_comm]
  have hLinear : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha k
    have hZero (l : Fin 4) : ∑ j, G l j * a j = 0 := by
      rw [← hInnerSum, ha, map_zero, inner_zero_right]
    rw [← inverse_gram_sum G hG a k]
    simp only [hZero, mul_zero, Finset.sum_const_zero]
  let F : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p) :=
    basisOfLinearIndependentOfCardEqFinrank' f hLinear (by
      change Fintype.card (Fin 4) = Module.finrank ℝ E4
      simp [E4])
  let a : Fin 4 → ℝ := fun i => F.repr (tangentProjection p v) i
  have hSum : (∑ i, a i • f i) = tangentProjection p v := by
    simpa only [a, F, coe_basisOfLinearIndependentOfCardEqFinrank'] using
      F.sum_repr (tangentProjection p v)
  have hCoordinates (l : Fin 4) :
      (∑ j, G l j * a j) = inner ℝ (ambientColumn p (f l)) v := by
    rw [← hInnerSum, hSum, hProj, hC]
  calc
    tangentProjection p v = ∑ k, a k • f k := hSum.symm
    _ = ∑ k, ∑ l, (G⁻¹ k l * inner ℝ (ambientColumn p (f l)) v) • f k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.sum_smul, ← inverse_gram_sum G hG a k]
      simp only [hCoordinates]

run_cmd recordBoundary "INVERSE_GRAM_RESOLVES_ACTUAL_TANGENT_PROJECTION"

private theorem trace_in_resolved_frame {W : Type u} [AddCommGroup W] [Module ℝ W]
    (p : S4) (f : Fin 4 → TangentSpace (𝓡 4) p) (w : Fin 4 → E5)
    (hw : ∀ j, tangentProjection p (w j) = f j)
    (A : Fin 4 → Fin 4 → ℝ)
    (hf : ∀ z : E5, tangentProjection p z =
      ∑ i : Fin 4, ∑ j : Fin 4, (A i j * inner ℝ (w j) z) • f i)
    (T : TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] W) :
    (∑ a : Fin 5,
      T (tangentProjection p (EuclideanSpace.single a (1 : ℝ)))
        (tangentProjection p (EuclideanSpace.single a (1 : ℝ)))) =
    ∑ i : Fin 4, ∑ j : Fin 4, A i j • T (f i) (f j) := by
  let E := EuclideanSpace.basisFun (Fin 5) ℝ
  let X : Fin 5 → TangentSpace (𝓡 4) p := fun a => tangentProjection p (E a)
  have hParseval (j : Fin 4) :
      (∑ a : Fin 5, inner ℝ (w j) (E a) • X a) = f j := by
    have hExpansion : (∑ a : Fin 5, inner ℝ (w j) (E a) • E a) = w j := by
      simpa only [real_inner_comm (w j)] using E.sum_repr' (w j)
    calc
      (∑ a : Fin 5, inner ℝ (w j) (E a) • X a) =
          tangentProjection p (∑ a : Fin 5, inner ℝ (w j) (E a) • E a) := by
        simp only [X, map_sum, map_smul]
      _ = f j := by rw [hExpansion, hw j]
  have hX (a : Fin 5) : X a = tangentProjection p (EuclideanSpace.single a (1 : ℝ)) :=
    congrArg (tangentProjection p) (EuclideanSpace.basisFun_apply (Fin 5) ℝ a)
  simp only [← hX]
  calc
    (∑ a : Fin 5, T (X a) (X a)) =
        ∑ a : Fin 5, ∑ i : Fin 4, ∑ j : Fin 4,
          A i j • (inner ℝ (w j) (E a) • T (f i) (X a)) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have ha : X a = ∑ i : Fin 4, ∑ j : Fin 4,
          (A i j * inner ℝ (w j) (E a)) • f i := hf (E a)
      calc
        T (X a) (X a) = T (∑ i : Fin 4, ∑ j : Fin 4,
            (A i j * inner ℝ (w j) (E a)) • f i) (X a) :=
          congrArg (fun z => T z (X a)) ha
        _ = _ := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mul_smul]
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
        A i j • T (f i) (∑ a : Fin 5, inner ℝ (w j) (E a) • X a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      simp only [map_sum, map_smul, Finset.smul_sum]
    _ = _ := by simp only [hParseval]

run_cmd recordBoundary "PARSEVAL_IN_SECOND_SLOT_OF_UNRESTRICTED_BILINEAR_TRACE"

private theorem symmetric_column_derivative (F : E4 → E5) (hF : ContDiff ℝ ∞ F)
    (x v w : E4) :
    fderiv ℝ (fun z => fderiv ℝ F z w) x v =
      fderiv ℝ (fun z => fderiv ℝ F z v) x w := by
  have h (z : E4) :
      fderiv ℝ (fun y => fderiv ℝ F y z) x =
        (ContinuousLinearMap.apply ℝ E5 z).comp (fderiv ℝ (fderiv ℝ F) x) :=
    ((ContinuousLinearMap.apply ℝ E5 z).hasFDerivAt.comp x
      ((hF.fderiv_right (m := 1) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [h w, h v]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) v w

run_cmd recordBoundary "SYMMETRY_OF_THE_ACTUAL_AMBIENT_SECOND_DERIVATIVE"

set_option linter.unusedTactic false in
theorem the_actual_normal_chart_has_the_same_projected_levi_civita_connection_and_trace :
    ∀ (p : S4),
    let V := (ℝ ∙ (p : E5))ᗮ;
    ∀ (e : E4 ≃ₗᵢ[ℝ] V) (N : E4 → S4),
    (∀ x : E4, (N x : E5) =
      Real.cos ‖x‖ • (p : E5) + Real.sinc ‖x‖ • ((e x : V) : E5)) →
    ∀ (r : ℝ), 0 < r → r < Real.pi / 2 →
    let B := Metric.ball (0 : E4) r;
    let b := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let D := fun x : E4 => fderiv ℝ (fun y : E4 => (N y : E5)) x;
    let G : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun x i j => inner ℝ (D x (b i)) (D x (b j));
    let g := fun (i j : Fin 4) (x : E4) => G x i j;
    let gi := fun (i j : Fin 4) (x : E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (G x)) i j;
    let d := fun (i : Fin 4) (f : E4 → ℝ) (x : E4) => fderiv ℝ f x (b i);
    let Γ := fun (k i j : Fin 4) (x : E4) => (1 / 2 : ℝ) * ∑ l : Fin 4,
      gi k l x * (d i (g j l) x + d j (g i l) x - d l (g i j) x);
    let column := fun (i : Fin 4) (x : E4) =>
      S4NativeProjectedConnection.tangentProjection (N x) (D x (b i));
    let D₂ := fun (i j : Fin 4) (x : E4) =>
      fderiv ℝ (fun z : E4 => D z (b j)) x (b i);
    let X := fun (i : Fin 5) (x : E4) =>
      S4NativeProjectedConnection.tangentProjection (N x) (EuclideanSpace.single i (1 : ℝ));
    ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N ∧
    (∀ x ∈ B, ∀ i : Fin 4, mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b i) = column i x ∧
      S4OutwardNativeOrientation.ambientColumn (N x) (column i x) = D x (b i)) ∧
    (∀ x ∈ B, ∀ v : E5,
      S4NativeProjectedConnection.tangentProjection (N x) v =
        ∑ k : Fin 4, ∑ l : Fin 4, (gi k l x * inner ℝ (D x (b l)) v) • column k x) ∧
    (∀ x ∈ B, ∀ i j : Fin 4,
      S4NativeProjectedConnection.tangentProjection (N x) (D₂ i j x) =
        ∑ k : Fin 4, Γ k i j x • column k x) ∧
    (∀ x ∈ B, ∀ i j : Fin 4, ∀ V : S4NativeProjectedConnection.NativeVectorField,
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,E5) (S4NativeProjectedConnection.ambientField V) (N x) →
      (∀ z ∈ B, V (N z) = column j z) →
      S4NativeProjectedConnection.projectedConnection V (N x) (column i x) =
        ∑ k : Fin 4, Γ k i j x • column k x) ∧
    (∀ x ∈ B, ∀ (W : Type u) [AddCommGroup W] [Module ℝ W]
        (T : TangentSpace (𝓡 4) (N x) →ₗ[ℝ] TangentSpace (𝓡 4) (N x) →ₗ[ℝ] W),
      (∑ a : Fin 5, T (X a x) (X a x)) =
        ∑ i : Fin 4, ∑ j : Fin 4, gi i j x • T (column i x) (column j x))
:= by
  intro p V e N hN r hr hrπ B b D G g gi d Γ column D₂ X
  have hMetric :=
    S4SameNativeNormalMetricAndVolumeJets.the_actual_normal_exponential_has_the_round_metric_and_volume_jets_used_by_the_heat_coefficients
      p e N hN r hr hrπ
  have hNSmooth : ContDiff ℝ ∞ (fun z : E4 => (N z : E5)) := hMetric.1
  have hDet (x : E4) (hx : x ∈ B) : (G x).det ≠ 0 := by
    have hJac := hMetric.2.2.2.1 x hx
    change (G x).det = (Real.sinc ‖x‖ ^ 3)^2 ∧ 0 < Real.sinc ‖x‖ ^ 3 ∧ _ at hJac
    rw [hJac.1]
    exact pow_ne_zero 2 hJac.2.1.ne'
  have hSmooth : ContMDiff 𝓘(ℝ,E4) (𝓡 4) ∞ N :=
    hNSmooth.contMDiff.codRestrict_sphere (fun x => (N x).property)
  have hNative (x : E4) (i : Fin 4) :
      mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b i) = column i x ∧
      ambientColumn (N x) (column i x) = D x (b i) := by
    have hCo : MDifferentiableAt (𝓡 4) 𝓘(ℝ,E5) ((↑) : S4 → E5) (N x) :=
      (contMDiff_coe_sphere (E := E5) (n := 4) (m := ∞)).mdifferentiableAt (by simp)
    have hComp :=
      mvfderiv_comp_apply (I := 𝓘(ℝ,E4)) (I' := 𝓡 4) x hCo
        (hSmooth.mdifferentiableAt (by simp)) (b i)
    rw [mvfderiv_eq_fderiv] at hComp
    change D x (b i) = ambientColumn (N x) (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b i)) at hComp
    have hCol : column i x = mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b i) := by
      change tangentProjection (N x) (D x (b i)) = _
      rw [hComp, S4NativeProjectedConnection.projection_values.2]
    exact ⟨hCol.symm, by rw [hCol, ← hComp]⟩
  run_tac do liftM (recordBoundary "B691_SMOOTH_EXP_AND_GENUINE_NATIVE_COORDINATE_COLUMNS")
  have hProjection (x : E4) (hx : x ∈ B) (v : E5) :
      tangentProjection (N x) v =
        ∑ k : Fin 4, ∑ l : Fin 4, (gi k l x * inner ℝ (D x (b l)) v) • column k x := by
    have hGram (i j : Fin 4) :
        G x i j = inner ℝ (ambientColumn (N x) (column i x)) (ambientColumn (N x) (column j x)) := by
      rw [(hNative x i).2, (hNative x j).2]
    have hColumn (i : Fin 4) :
        ambientColumn (N x) (column i x) = D x (b i) := (hNative x i).2
    simpa only [hColumn] using resolve_projection (N x) (fun i => column i x)
      (G x) hGram (hDet x hx) v
  have hDiff (j : Fin 4) (x : E4) : DifferentiableAt ℝ (fun y => D y (b j)) x := by
    exact (((hNSmooth.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by simp)) x
  have hProduct (x : E4) (i j l : Fin 4) :
      d i (g j l) x = inner ℝ (D x (b j)) (D₂ i l x) + inner ℝ (D₂ i j x) (D x (b l)) :=
    fderiv_inner_apply ℝ (hDiff j x) (hDiff l x) (b i)
  have hSymm (x : E4) (i j : Fin 4) : D₂ i j x = D₂ j i x :=
    symmetric_column_derivative (fun z => (N z : E5)) hNSmooth x (b i) (b j)
  have hHalf (x : E4) (i j l : Fin 4) :
      (d i (g j l) x + d j (g i l) x - d l (g i j) x) / 2 =
        inner ℝ (D x (b l)) (D₂ i j x) := by
    have h₁ := hProduct x i j l
    have h₂ := hProduct x j i l
    have h₃ := hProduct x l i j
    rw [hSymm x j i] at h₂
    rw [hSymm x l i, hSymm x l j] at h₃
    rw [real_inner_comm (D₂ i l x) (D x (b j)),
      real_inner_comm (D x (b l)) (D₂ i j x)] at h₁
    rw [real_inner_comm (D x (b l)) (D₂ i j x)] at h₂
    linarith
  have hGamma (x : E4) (hx : x ∈ B) (i j : Fin 4) :
      tangentProjection (N x) (D₂ i j x) =
        ∑ k : Fin 4, Γ k i j x • column k x := by
    rw [hProjection x hx]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    change (∑ l : Fin 4, gi k l x * inner ℝ (D x (b l)) (D₂ i j x)) =
      (1 / 2 : ℝ) * ∑ l : Fin 4, gi k l x *
        (d i (g j l) x + d j (g i l) x - d l (g i j) x)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← hHalf x i j l]
    ring
  run_tac do liftM (recordBoundary "KOSZUL_FORMULA_FOR_LITERAL_CHRISTOFFEL")
  refine ⟨hSmooth, (fun x _ i => hNative x i), hProjection, hGamma, ?_, ?_⟩
  · intro x hx i j Y hY hMatch
    have hGerm : (fun z => S4NativeProjectedConnection.ambientField Y (N z)) =ᶠ[𝓝 x]
        (fun z => D z (b j)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      change ambientColumn (N z) (Y (N z)) = D z (b j)
      rw [hMatch z hz]
      exact (hNative z j).2
    have hComp :=
      mvfderiv_comp_apply (I := 𝓘(ℝ,E4)) (I' := 𝓡 4) x hY
        (hSmooth.mdifferentiableAt (by simp)) (b i)
    rw [mvfderiv_eq_fderiv] at hComp
    change fderiv ℝ (fun z => S4NativeProjectedConnection.ambientField Y (N z)) x (b i) =
      mvfderiv (𝓡 4) (S4NativeProjectedConnection.ambientField Y) (N x)
        (mfderiv 𝓘(ℝ,E4) (𝓡 4) N x (b i)) at hComp
    rw [hGerm.fderiv_eq, (hNative x i).1] at hComp
    change tangentProjection (N x)
      (mvfderiv (𝓡 4) (S4NativeProjectedConnection.ambientField Y) (N x) (column i x)) = _
    rw [← hComp]
    exact hGamma x hx i j
  · intro x hx W _ _ T
    exact trace_in_resolved_frame (N x) (fun i => column i x) (fun i => D x (b i))
      (fun _ => rfl) (fun i j => gi i j x) (hProjection x hx) T

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNormalProjectedConnectionTrace
