import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4ProjectedFiniteSpinCurvatureContraction
import KnotHolonomy.ProofExecution20261113.S4FundamentalGaugeCoordinateCurvature

noncomputable section

open Bundle Manifold Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators ContDiff Manifold TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4ProjectedGaugeCliffordFrame

private abbrev S4 := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev V (p : S4) := TangentSpace (𝓡 4) p
private abbrev SpinMatrix := S4NativeClifford.M
private abbrev GaugeMatrix := Matrix (Fin 2) (Fin 2) ℂ
private abbrev AmbientTensor := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model
private abbrev TensorEnd := AmbientTensor →ₗ[ℂ] AmbientTensor
private abbrev Curvature (p : S4) := V p →L[ℝ] V p →L[ℝ] GaugeMatrix

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B203:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_41b97211752c_B203_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B203" then
    IO.FS.withFile "B203_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def ambientGammaLinear : E5 →ₗ[ℝ] SpinMatrix where
  toFun := S4AmbientClifford.G
  map_add' x y := by
    simp [S4AmbientClifford.G, Finset.sum_add_distrib, add_smul]
  map_smul' r x := by
    simp only [S4AmbientClifford.G, PiLp.smul_apply, Complex.ofReal_mul, Finset.smul_sum,
      ← smul_assoc, Complex.real_smul, smul_eq_mul, RingHom.id_apply]

private def ambientColumnLinear (p : S4) : V p →L[ℝ] E5 :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : E5)).toContinuousLinearMap ∘L
    mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) p

private def cliffordLinear (p : S4) : V p →ₗ[ℝ] SpinMatrix where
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

private def cliffordBilinear (p : S4) : V p →ₗ[ℝ] V p →ₗ[ℝ] SpinMatrix :=
  LinearMap.mk₂ ℝ (fun u v => cliffordLinear p u * cliffordLinear p v)
    (fun _ _ _ => by simp only [map_add, add_mul])
    (fun _ _ _ => by simp only [map_smul, smul_mul_assoc])
    (fun _ _ _ => by simp only [map_add, mul_add])
    (fun _ _ _ => by simp only [map_smul, mul_smul_comm])

private def gaugeBilinear (p : S4) (F : Curvature p) : V p →ₗ[ℝ] V p →ₗ[ℝ] GaugeMatrix :=
  (ContinuousLinearMap.coeLM ℝ).comp F.toLinearMap

private def gaugeMatrixAction : GaugeMatrix →ₗ[ℂ] ASDSectors.SU2Model →ₗ[ℂ] ASDSectors.SU2Model :=
  (ContinuousLinearMap.coeLM ℂ).comp S4NativeSpinBundles.matrixActionComplex.toLinearMap

private def tensorAction : SpinMatrix →ₗ[ℂ] GaugeMatrix →ₗ[ℂ] TensorEnd :=
  let spinAction : SpinMatrix →ₗ[ℂ] S4NativeSpinBundles.H4 →ₗ[ℂ] S4NativeSpinBundles.H4 :=
    Matrix.toEuclideanLin.toLinearMap
  ((TensorProduct.mapBilinear (RingHom.id ℂ) S4NativeSpinBundles.H4 ASDSectors.SU2Model
    S4NativeSpinBundles.H4 ASDSectors.SU2Model).compl₂ gaugeMatrixAction).comp spinAction

private def tensorActionReal : SpinMatrix →ₗ[ℝ] GaugeMatrix →ₗ[ℝ] TensorEnd :=
  LinearMap.mk₂ ℝ (fun s g => tensorAction s g)
    (fun s t g => (tensorAction.flip g).map_add s t)
    (fun r s g => ((tensorAction.flip g).restrictScalars ℝ).map_smul r s)
    (fun s g h => (tensorAction s).map_add g h)
    (fun r s g => ((tensorAction s).restrictScalars ℝ).map_smul r g)

private def fourSlot (p : S4) (F : Curvature p) (u v u' v' : V p) : TensorEnd :=
  tensorAction (cliffordBilinear p u v) (gaugeBilinear p F u' v')

run_cmd recordBoundary "FOUR_SLOT_LINEARITY_END"

private theorem bilinear_trace_of_resolution
    {ι κ U R : Type*} [Fintype ι] [Fintype κ] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup R] [Module ℝ R]
    (H : U →ₗ[ℝ] U →ₗ[ℝ] R) (a : κ → U) (b : Basis ι ℝ U)
    (hResolution : ∀ j, (∑ i, b.repr (a i) j • a i) = b j) :
    (∑ i, H (a i) (a i)) = ∑ j, H (b j) (b j) := by
  classical
  calc
    (∑ i, H (a i) (a i)) = ∑ i, ∑ j, b.repr (a i) j • H (b j) (a i) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (fun u : U => H u (a i)) (b.sum_repr (a i))
      simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using h.symm
    _ = ∑ j, ∑ i, b.repr (a i) j • H (b j) (a i) := Finset.sum_comm
    _ = ∑ j, H (b j) (b j) := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [map_sum, map_smul] using
        congrArg (fun u : U => H (b j) u) (hResolution j)

private def roundCovector (p : S4) (v : V p) : V p →ₗ[ℝ] ℝ :=
  let a : V p →ₗ[ℝ] E5 := (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap
  (innerSL ℝ (a v)).toLinearMap.comp a

private theorem roundCovector_apply (p : S4) (v w : V p) :
    roundCovector p v w = S4StereographicMetric.roundInner p v w := rfl

private theorem round_basis_coordinates (p : S4) (b : Basis (Fin 4) ℝ (V p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (v : V p) (j : Fin 4) :
    b.repr v j = S4StereographicMetric.roundInner p (b j) v := by
  calc
    b.repr v j = ∑ k, b.repr v k • roundCovector p (b j) (b k) := by
      simp only [roundCovector_apply, hb, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    _ = roundCovector p (b j) v := by
      simpa only [map_sum, map_smul] using
        congrArg (fun w : V p => roundCovector p (b j) w) (b.sum_repr v)
    _ = _ := roundCovector_apply p (b j) v

private def projectedDirection (p : S4) (i : Fin 5) : V p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private theorem projected_basis_resolution (p : S4) (b : Basis (Fin 4) ℝ (V p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0)
    (j : Fin 4) :
    (∑ i : Fin 5, b.repr (projectedDirection p i) j • projectedDirection p i) = b j := by
  have hCoord (i : Fin 5) : b.repr (projectedDirection p i) j =
      S4StereographicMetric.roundInner p (projectedDirection p i) (b j) :=
    (round_basis_coordinates p b hb (projectedDirection p i) j).trans (real_inner_comm _ _)
  simp_rw [hCoord]
  exact (S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p).2 (b j)

private theorem fourSlot_projected_eq_round (p : S4) (F : Curvature p)
    (b : Basis (Fin 4) ℝ (V p))
    (hb : ∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) :
    (∑ i : Fin 5, ∑ j : Fin 5, fourSlot p F
      (projectedDirection p i) (projectedDirection p j) (projectedDirection p i) (projectedDirection p j)) =
    ∑ i : Fin 4, ∑ j : Fin 4, fourSlot p F (b i) (b j) (b i) (b j) := by
  let a := projectedDirection p
  let Q := fourSlot p F
  have hResolution := projected_basis_resolution p b hb
  have hFirst (v : V p) :
      (∑ i : Fin 5, Q (a i) v (a i) v) = ∑ i : Fin 4, Q (b i) v (b i) v := by
    let H : V p →ₗ[ℝ] V p →ₗ[ℝ] TensorEnd :=
      (tensorActionReal.compl₂ ((gaugeBilinear p F).flip v)).comp ((cliffordBilinear p).flip v)
    exact bilinear_trace_of_resolution H a b hResolution
  have hSecond (u : V p) :
      (∑ j : Fin 5, Q u (a j) u (a j)) = ∑ j : Fin 4, Q u (b j) u (b j) := by
    let H : V p →ₗ[ℝ] V p →ₗ[ℝ] TensorEnd :=
      (tensorActionReal.compl₂ (gaugeBilinear p F u)).comp (cliffordBilinear p u)
    exact bilinear_trace_of_resolution H a b hResolution
  calc
    (∑ i : Fin 5, ∑ j : Fin 5, Q (a i) (a j) (a i) (a j)) =
        ∑ j : Fin 5, ∑ i : Fin 5, Q (a i) (a j) (a i) (a j) := Finset.sum_comm
    _ = ∑ j : Fin 5, ∑ i : Fin 4, Q (b i) (a j) (b i) (a j) :=
      Finset.sum_congr rfl fun j _ => hFirst (a j)
    _ = ∑ i : Fin 4, ∑ j : Fin 5, Q (b i) (a j) (b i) (a j) := Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ j : Fin 4, Q (b i) (b j) (b i) (b j) :=
      Finset.sum_congr rfl fun i _ => hSecond (b i)

run_cmd recordBoundary "PAIRED_TRACE_END"

private theorem fourSlot_diag_zero (p : S4) (F : Curvature p)
    (hF : ∀ v : V p, F v v = 0) (v : V p) : fourSlot p F v v v v = 0 := by
  change tensorAction (cliffordBilinear p v v) (F v v) = 0
  rw [hF, map_zero]

private theorem fourSlot_swap (p : S4) (F : Curvature p)
    (hF : ∀ v : V p, F v v = 0) (u v : V p)
    (huv : S4StereographicMetric.roundInner p u v = 0) :
    fourSlot p F v u v u = fourSlot p F u v u v := by
  have hc : S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p u =
      -(S4NativeClifford.nativeClifford p u * S4NativeClifford.nativeClifford p v) := by
    apply eq_neg_of_add_eq_zero_right
    simpa [huv] using (S4NativeClifford.native_clifford_contract.2.1 p u v).1
  have hg : F v u = -(F u v) := by
    apply eq_neg_of_add_eq_zero_right
    rw [add_comm]
    simpa only [map_add, add_apply, hF u, hF v, zero_add, add_zero] using
      hF (u + v)
  change tensorAction (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p u)
      (F v u) =
    tensorAction (S4NativeClifford.nativeClifford p u * S4NativeClifford.nativeClifford p v) (F u v)
  simp only [hc, hg, map_neg, LinearMap.neg_apply, neg_neg]

private theorem half_double_sum_eq_upper (q : Fin 4 → Fin 4 → TensorEnd)
    (hZero : ∀ i, q i i = 0) (hSwap : ∀ i j, i < j → q j i = q i j) :
    (1 / 2 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4, q i j) =
      ∑ i : Fin 4, ∑ j : Fin 4, if i < j then q i j else 0 := by
  let upper (i j : Fin 4) := if i < j then q i j else 0
  have hSplit (i j : Fin 4) : q i j = upper i j + upper j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [upper, hij, not_lt_of_ge hij.le]
    · simp [upper, hZero]
    · simp [upper, hji, not_lt_of_ge hji.le, hSwap j i hji]
  have hFull : (∑ i : Fin 4, ∑ j : Fin 4, q i j) =
      (∑ i : Fin 4, ∑ j : Fin 4, upper i j) + (∑ i : Fin 4, ∑ j : Fin 4, upper j i) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hSplit i j
  have hReverse : (∑ i : Fin 4, ∑ j : Fin 4, upper j i) =
      ∑ i : Fin 4, ∑ j : Fin 4, upper i j := Finset.sum_comm
  change (1 / 2 : ℂ) • (∑ i : Fin 4, ∑ j : Fin 4, q i j) =
    ∑ i : Fin 4, ∑ j : Fin 4, upper i j
  rw [hFull, hReverse]
  first | module

run_cmd recordBoundary "UPPER_TRIANGLE_END"

theorem projected_gauge_clifford_eq_orthonormal_upper_triangle :
  ∀ (p : S4StereographicMetric.S4)
    (F : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hF : ∀ v : TangentSpace (𝓡 4) p, F v v = 0)
    (b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p))
    (hb : ∀ i j : Fin 4, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0),
  let P := fun i : Fin 5 =>
    S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
  let W := S4NativeSpinBundles.H4 ⊗[ℂ] ASDSectors.SU2Model;
  let C : TangentSpace (𝓡 4) p → TangentSpace (𝓡 4) p → W →ₗ[ℂ] W :=
    fun u v => TensorProduct.map
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p u * S4NativeClifford.nativeClifford p v))
      (S4NativeSpinBundles.matrixActionComplex (F u v)).toLinearMap;
  (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5, C (P i) (P j)) =
    ∑ i : Fin 4, ∑ j : Fin 4, if i < j then C (b i) (b j) else 0 := by
  intro p F hF b hb
  dsimp only
  change (1 / 2 : ℂ) • (∑ i : Fin 5, ∑ j : Fin 5,
      fourSlot p F (projectedDirection p i) (projectedDirection p j)
        (projectedDirection p i) (projectedDirection p j)) =
    ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then fourSlot p F (b i) (b j) (b i) (b j) else 0
  rw [fourSlot_projected_eq_round p F b hb]
  apply half_double_sum_eq_upper
  · intro i
    exact fourSlot_diag_zero p F hF (b i)
  · intro i j hij
    apply fourSlot_swap p F hF (b i) (b j)
    rw [hb, if_neg (ne_of_lt hij)]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ProjectedGaugeCliffordFrame
