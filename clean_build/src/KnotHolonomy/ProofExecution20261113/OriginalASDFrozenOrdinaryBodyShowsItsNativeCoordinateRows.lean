import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows

universe u

def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ q : P, 0 < S.weight q) →
  let V := Model 4;
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let _read0 := fun (T : T0) (x : V) => b.repr (fiber x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) =>
      mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let gram : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V =>
      (fun i j : Fin 4 => g.tensor (qMap x) (dir x i) (dir x j) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen Uhat → IsCompact (closure Uhat) → closure Uhat ⊆ U →

    let T1 := ASDAdjoint.CovariantTensor E 1;
    let read1 := fun (T : T1) (i : Fin 4) (x : V) =>
      b.repr (fiber x (T (qMap x) ![dir x i]));
    let frameMat : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V => (fun i j : Fin 4 =>
      ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i : Matrix (Fin 4) (Fin 4) ℝ);
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      Real.sqrt (Matrix.det (gram x))) →
    ∃ (gV : SmoothMetric (n := 4) V) (B : Fin 4 → V → F →L[ℝ] F)
      (H : V → F →L[ℝ] F →L[ℝ] F),
      (∀ x ∈ Uhat, Matrix.PosDef (gram x)) ∧
      (∀ x ∈ Uhat, ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) = gram x i j) ∧
      (∀ i, ContDiffOn ℝ ∞ (B i) Uhat) ∧ ContDiffOn ℝ ∞ H Uhat ∧
      let Γ := fun (i j k : Fin 4) (x : V) =>
        (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k;
      let partialF := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (d i);
      let φ := fun x : V => S.weight (qMap x);
      (∀ (T : T1), CovariantSobolev.SmoothTensor ad T → ∀ i j : Fin 4, ∀ x ∈ Uhat,
        b.repr (fiber x (CovariantSobolev.jetAt ad g Dref.val T 1 (qMap x)
          ![dir x i,dir x j])) =
          partialF i (read1 T j) x + B i x (read1 T j x) -
            ∑ k : Fin 4, Γ i j k x • read1 T k x) ∧
      ∀ (a : T1) (freeze : P → ℝ), CovariantSobolev.SmoothTensor ad a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
        let a₀ : T1 := fun q => freeze q • a q;
        let cov := fun (T : T1) (i j : Fin 4) (x : V) =>
          partialF i (read1 T j) x + B i x (read1 T j x) -
            (∑ k : Fin 4, Γ i j k x • read1 T k x) +
            H x (read1 a₀ i x) (read1 T j x) +
            (fderiv ℝ φ x (d i) / φ x) • read1 T j x;
        let ext := fun (T : T1) (i j : Fin 4) (x : V) => cov T i j x - cov T j i x;
        ∀ (k : ℕ) (T : ASDLinearization.InputCore E J S.atlas g S.measure S.reference Dref k),
          let u := T.val.val;
          let v := ASDLinearization.physicalVariation E J S.atlas g S.measure S.reference Dref k S.weight T;
          ∃ (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E),
            ASDLinearization.ExteriorDerivativeRepresents E J g S.measure S.reference Dref a₀ v r₂ ∧
            (∀ q : P, ∀ t : E.Fiber q,
              ASDAdjoint.AdjointFiber.toEnd _ (r₀ q 0) t =
                ASDLinearization.negativeCodifferentialAction E J g S.reference Dref a₀ v q t) ∧
            ∀ x ∈ Uhat,
              (φ x)⁻¹ • b.repr (fiber x (r₀ (qMap x) 0)) =
                (∑ i : Fin 4, ∑ j : Fin 4, ((gram x)⁻¹ i j) • cov u i j x) ∧
              (∀ i j : Fin 4,
                (φ x)⁻¹ • b.repr (fiber x (r₂ (qMap x) ![dir x i,dir x j])) = ext u i j x) ∧
              (∀ l : Fin 6,
                (2 / φ x) • b.repr (fiber x (ASDClosedGraph.selfDualPart E g r₂ (qMap x)
                  ![dir x (ASDGeometry.pairFirst l),dir x (ASDGeometry.pairSecond l)])) =
                ext u (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) x +
                  ∑ t : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram x) l t •
                    ext u (ASDGeometry.pairFirst t) (ASDGeometry.pairSecond t) x)


open scoped Matrix MatrixOrder
open private coordinate_sum axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients
open private ordinaryAffineLocalDiffeo globalSmoothFieldInSameLocalDirection from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularEndPatchReadsItsActualPerturbationAndGainsOrder
open private cover_gram_is_metric_gram trace_through_cover from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
open private oneSlot oneSlot_value composedTwoSlots from
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows
open private unitVec wedgeCoeff wedge_value mulVec_unitVec raisedRow coordinateHodge
  coordinateHodge_change inverse_sqrt_gram alternating_swap bilinear_slots from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private pairSign raisedWeight alternating_pair_expansion distribute_raised_coefficients from
  KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalHodgeCoefficients

private abbrev V4 := Model 4
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev R4 := Fin 4 → ℝ

/-- The positive chart metric controls the whole physical tensor once its
values on the four literal coordinate directions have been identified. -/
private theorem metricFromAxes {W : Type*} [TopologicalSpace W] [ChartedSpace V4 W]
    (g : SmoothMetric (n := 4) W) (gV : SmoothMetric (n := 4) V4) (q : W) (x : V4)
    (e : V4 →L[ℝ] TangentSpace (𝓡 4) q)
    (h : ∀ i j : Fin 4,
      gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis j)) =
      g.tensor q (e (axis i)) (e (axis j))) :
    ∀ v w : V4, originalCoverMetricLinear gV x v w = g.tensor q (e v) (e w) := by
  let A := originalCoverMetricLinear gV x
  let B : V4 →L[ℝ] V4 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.precomp ℝ e).comp (g.tensor q)).comp e
  have ht (i j : Fin 4) : A (axis i) (axis j) = B (axis i) (axis j) := h i j
  have he : A = B := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [← coordinate_sum v, ← coordinate_sum w]
    simp only [map_sum, sum_apply, map_smul, smul_apply, ht]
  intro v w
  exact congrArg (fun f : V4 →L[ℝ] V4 →L[ℝ] ℝ => f v w) he

set_option linter.style.haveILetI false in
set_option maxHeartbeats 12000000 in
/-- Matrix expression of a change of basis for the same native Hodge star.
The sign is the actual signed volume of the preferred frame multiplied by
the determinant of the oriented chart frame. -/
private theorem hodgeInAxes
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (e : V4 ≃L[ℝ] TangentSpace (𝓡 4) q)
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F),
      let v := fun i : Fin 4 => e (axis i)
      let M : M4 := fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
      let A : M4 := fun i j => g.tensor q (v i) (v j)
      Matrix.PosDef A →
      ASDGeometry.volumeCoefficient G g q * M.det = Real.sqrt A.det →
      ∀ l : Fin 6,
        ASDGeometry.hodgeAt G g q T ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)] =
          ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l k •
            T ![v (ASDGeometry.pairFirst k),v (ASDGeometry.pairSecond k)] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ e T v M A hApos hOrientation l
  classical
  let f := ASDGeometry.tangentFrame G q
  let c := ASDGeometry.tangentCoordinates G q
  let G₀ := ASDGeometry.metricGram G g q
  let readN := fun i j : Fin 4 => T ![f i,f j]
  let readA := fun i j : Fin 4 => T ![v i,v j]
  let eval := fun (w : R4) => c.symm (WithLp.toLp 2 w)
  have hExpand (w : R4) : eval w = ∑ i, w i • f i := by
    symm
    simpa only [f, ASDGeometry.tangentFrame, map_sum, map_smul,
      EuclideanSpace.basisFun_apply] using
      congrArg c.symm (coordinate_sum (WithLp.toLp 2 w : V4))
  have hMat (w : R4) : M *ᵥ w = (c (e (WithLp.toLp 2 w))).ofLp := by
    funext i
    let p : V4 →L[ℝ] ℝ := PiLp.proj 2 _ i
    let D := p.comp (c.toContinuousLinearMap.comp e.toContinuousLinearMap)
    change (∑ j, M i j * w j) = D (WithLp.toLp 2 w)
    rw [← coordinate_sum (WithLp.toLp 2 w : V4), map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    change M i j * w j = w j * M i j
    exact mul_comm _ _
  have hMe (w : R4) : eval (M *ᵥ w) = ∑ i, w i • v i := by
    rw [hMat]
    change c.symm (WithLp.toLp 2 ((c (e (WithLp.toLp 2 w))).ofLp)) = _
    rw [WithLp.toLp_ofLp, c.symm_apply_apply]
    simpa only [v, map_sum, map_smul] using
      (congrArg e (coordinate_sum (WithLp.toLp 2 w : V4))).symm
  have hUnit (i : Fin 4) : eval (M *ᵥ unitVec i) = v i := by
    rw [hMe]
    simp [unitVec, ite_smul]
  have hMunit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro a b h
    rw [hMat, hMat] at h
    have h' : c (e (WithLp.toLp 2 a)) = c (e (WithLp.toLp 2 b)) := WithLp.ofLp_injective 2 h
    exact WithLp.toLp_injective 2 (e.injective (c.injective h')))
  have hMtInv : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hMunit
  have hGram : A = Mᵀ * (G₀ * M) := by
    ext i j
    change g.tensor q (v i) (v j) = (Mᵀ * (G₀ * M)) i j
    rw [← hUnit i, ← hUnit j, hExpand, hExpand, mulVec_unitVec, mulVec_unitVec]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    change M m j * (M k i * G₀ k m) = M k i * (G₀ k m * M m j)
    ring
  have hInv : G₀⁻¹ = M * (A⁻¹ * Mᵀ) := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = (Mᵀ)⁻¹ * (A * (A⁻¹ * Mᵀ)) := by
        nth_rw 2 [hGram]
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMtInv, Matrix.one_mul]
      _ = 1 := by
        rw [← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hApos.isUnit),
          Matrix.one_mul, Matrix.nonsing_inv_mul _ hMtInv]
  let S := CFC.sqrt A
  let Q := S⁻¹
  let R := M * Q
  obtain ⟨hQ, _⟩ := inverse_sqrt_gram A hApos
  have hR : G₀⁻¹ = R * Rᵀ := by
    change A⁻¹ = Q * Qᵀ at hQ
    rw [hInv, hQ]
    simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    ((CFC.isUnit_sqrt_iff A hApos.posSemidef.nonneg).mpr hApos.isUnit)
  have hQu (i : Fin 4) : Q *ᵥ (S *ᵥ unitVec i) = unitVec i := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
  have hRu (i : Fin 4) : R *ᵥ (S *ᵥ unitVec i) = M *ᵥ unitVec i := by
    change (M * Q) *ᵥ (S *ᵥ unitVec i) = M *ᵥ unitVec i
    rw [← Matrix.mulVec_mulVec, hQu]
  have hRaised (i j : Fin 4) : raisedRow Rᵀ readN i j = raisedRow Qᵀ readA i j := by
    have hCol (k : Fin 4) : (fun m => R m k) = M *ᵥ (fun m => Q m k) := rfl
    calc
      _ = T ![eval (fun m => R m i), eval (fun m => R m j)] := by
        simp only [hExpand]
        exact (bilinear_slots T.toContinuousMultilinearMap f (fun m => R m i) (fun m => R m j)).symm
      _ = _ := by
        simp only [hCol, hMe]
        exact bilinear_slots T.toContinuousMultilinearMap v (fun m => Q m i) (fun m => Q m j)
  have hCov (w : R4) (i : Fin 4) : ASDGeometry.tangentCovector G q i (eval w) = w i := by
    change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) (c (c.symm (WithLp.toLp 2 w))) = _
    rw [c.apply_symm_apply]
    rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
  have hRaw (a b : R4) :
      ASDGeometry.hodgeAt G g q T ![eval a,eval b] =
        ASDGeometry.volumeCoefficient G g q • coordinateHodge G₀⁻¹ readN a b := by
    unfold ASDGeometry.hodgeAt coordinateHodge
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      ASDGeometry.twoFormBasis, wedge_value, hCov]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (b (ASDGeometry.pairFirst k)) (a (ASDGeometry.pairSecond k))]
    exact smul_comm (wedgeCoeff a b k) (ASDGeometry.volumeCoefficient G g q)
      (raisedRow G₀⁻¹ readN (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))
  have hChange (i j : Fin 4) :
      ASDGeometry.hodgeAt G g q T ![v i,v j] =
        Real.sqrt A.det • coordinateHodge A⁻¹ readA (unitVec i) (unitVec j) := by
    let a := S *ᵥ unitVec i
    let b := S *ᵥ unitVec j
    have hRi : R *ᵥ a = M *ᵥ unitVec i := hRu i
    have hRj : R *ᵥ b = M *ᵥ unitVec j := hRu j
    have hQi : Q *ᵥ a = unitVec i := hQu i
    have hQj : Q *ᵥ b = unitVec j := hQu j
    have hQ' : A⁻¹ = Q * Qᵀ := hQ
    have hVol : ASDGeometry.volumeCoefficient G g q * R.det = Real.sqrt A.det * Q.det := by
      change ASDGeometry.volumeCoefficient G g q * (M * Q).det = Real.sqrt A.det * Q.det
      rw [Matrix.det_mul, ← mul_assoc, hOrientation]
    rw [← hUnit i, ← hUnit j, ← hRi, ← hRj, hRaw, hR, hQ', ← hQi, ← hQj]
    rw [coordinateHodge_change R readN (fun k m => alternating_swap T (f k) (f m)),
      coordinateHodge_change Q readA (fun k m => alternating_swap T (v k) (v m))]
    rw [smul_smul, smul_smul, hVol]
    simp only [coordinateHodge, hRaised]
  have hPick (k : Fin 6) :
      wedgeCoeff (unitVec (ASDGeometry.pairFirst l)) (unitVec (ASDGeometry.pairSecond l)) k =
        if k = l then (1 : ℝ) else 0 := by
    fin_cases l <;> fin_cases k <;>
      norm_num [wedgeCoeff, unitVec, ASDGeometry.pairFirst, ASDGeometry.pairSecond]
  rw [hChange, coordinateHodge]
  simp only [hPick, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change Real.sqrt A.det • (∑ i : Fin 4, ∑ j : Fin 4, raisedWeight A l i j • readA i j) = _
  let picked (j : Fin 6) := T ![v (ASDGeometry.pairFirst j),v (ASDGeometry.pairSecond j)]
  calc
    _ = Real.sqrt A.det • (∑ i : Fin 4, ∑ j : Fin 4, raisedWeight A l i j •
        (∑ k : Fin 6, pairSign i j k • picked k)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun z : F => raisedWeight A l i j • z)
        (alternating_pair_expansion T v i j)
    _ = _ := distribute_raised_coefficients (Real.sqrt A.det) (raisedWeight A l) picked




set_option linter.style.haveILetI false in
set_option maxHeartbeats 9000000 in
/-- The native derivative of a smooth section is its derivative in the
fixed fibre frame plus the actual reference connection coefficient. -/
private theorem sectionFrameDerivative
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ {r : ℕ} (a : ASDGeometry.Complement G) (b : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel)
      (qMap : V4 → ASDGeometry.Complement G) (U : Set V4) (x : V4),
      IsOpen U → x ∈ U →
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ qMap x →
      (∀ z ∈ U, qMap z ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet) →
      ∀ (w : V4) (B : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)),
        let y := mfderiv (𝓡 4) (𝓡 4) qMap x w
        (∀ j k, (B (EuclideanSpace.single k 1)).ofLp j =
          AdjointConnectionCoordinates.connectionCoefficient E J A D a b j k (qMap x) y) →
        ∀ (σ : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J σ →
        let R := fun z (s : ASDAdjoint.Fiber E (qMap z)) =>
          b.repr ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ
            (qMap z) s)
        let read := fun z => R z (σ (qMap z))
        DifferentiableAt ℝ read x ∧
          R x (D.val σ (qMap x) y) = fderiv ℝ read x w + B (read x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro r a b qMap U x hU hx hMap hBase w B y hB σ hσ R read
  let ad := ASDAdjoint.AdjointModel
  let frame := trivializationAt ad (ASDAdjoint.Fiber E) a
  let C := fun (τ : ASDAdjoint.Section E) (j : Fin r) =>
    AdjointConnectionCoordinates.sectionComponent E J a b τ j
  have hσ' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ad)) ∞
      (fun q => (⟨q, σ q⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) := hσ
  have hReadValue (τ : ASDAdjoint.Section E) (j : Fin r) (z : V4) (hz : z ∈ U) :
      C τ j (qMap z) = (R z (τ (qMap z))).ofLp j := by
    change AdjointConnectionCoordinates.sectionComponent E J a b τ j (qMap z) = _
    rw [AdjointConnectionCoordinates.sectionComponent_eq_inner E J a b _ (hBase z hz)]
    change inner ℝ (frame.continuousLinearMapAt ℝ (qMap z) (τ (qMap z))) (b j) =
      (b.repr (frame.continuousLinearMapAt ℝ (qMap z) (τ (qMap z)))).ofLp j
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have hAt (j : Fin r) : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (C σ j) (qMap x) := by
    have h := AdjointConnectionCoordinates.sectionComponent_contMDiffOn E J a b
      frame.baseSet frame.open_baseSet (subset_refl _) σ hσ'.contMDiffOn j
    exact (h (qMap x) (hBase x hx)).contMDiffAt (frame.open_baseSet.mem_nhds (hBase x hx))
  have hGerm (j : Fin r) : (fun z => (read z).ofLp j) =ᶠ[𝓝 x] (C σ j) ∘ qMap :=
    (show ∀ᶠ z in 𝓝 x, z ∈ U from hU.mem_nhds hx).mono
      (fun z hz => (hReadValue σ j z hz).symm)
  have hRead : DifferentiableAt ℝ read x := by
    apply (differentiableAt_piLp 2).2
    intro j
    have h := ((hAt j).comp x hMap).contDiffAt.differentiableAt (by simp)
    exact h.congr_of_eventuallyEq (hGerm j)
  refine ⟨hRead, ?_⟩
  ext j
  have hDeriv : (fderiv ℝ read x w).ofLp j = mvfderiv (𝓡 4) (C σ j) (qMap x) y := by
    let proj : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := PiLp.proj 2 _ j
    have hp := (proj.hasFDerivAt.comp x hRead.hasFDerivAt).fderiv
    change fderiv ℝ (fun z => (read z).ofLp j) x = _ at hp
    rw [(hGerm j).fderiv_eq] at hp
    have h := mvfderiv_comp x ((hAt j).mdifferentiableAt (by simp)) (hMap.mdifferentiableAt (by simp))
    rw [mvfderiv_eq_fderiv, hp] at h
    exact congrArg (fun M : TangentSpace (𝓡 4) x →L[ℝ] ℝ => M w) h
  have hBsum :
      (B (read x)).ofLp j = ∑ k, AdjointConnectionCoordinates.connectionCoefficient E J A D a b
        j k (qMap x) y * C σ k (qMap x) := by
    let proj : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := PiLp.proj 2 _ j
    change (proj.comp B) (read x) = _
    rw [← coordinate_sum (read x), map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    change (read x).ofLp k * (B (EuclideanSpace.single k 1)).ofLp j = _
    rw [hB j k, hReadValue σ k x hx, mul_comm]
  have hFormula := AdjointConnectionCoordinates.connection_coordinate_formula
    E J a b A D (qMap x) (hBase x hx) σ (hσ'.contMDiffAt.mdifferentiableAt (by simp)) y j
  let τ : ASDAdjoint.Section E := FiberBundle.extend ad (D.val σ (qMap x) y)
  have hτ : τ (qMap x) = D.val σ (qMap x) y := FiberBundle.extend_apply_self ad _
  have hLeft :
      frame.localFrameCoeff (𝓡 4) b.toBasis j (qMap x) (D.val σ (qMap x) y) =
        (R x (D.val σ (qMap x) y)).ofLp j := by
    rw [← hτ]
    exact hReadValue τ j x hx
  change frame.localFrameCoeff (𝓡 4) b.toBasis j (qMap x) (D.val σ (qMap x) y) =
    mvfderiv (𝓡 4) (C σ j) (qMap x) y +
      ∑ k, AdjointConnectionCoordinates.connectionCoefficient E J A D a b
        j k (qMap x) y * C σ k (qMap x) at hFormula
  rw [hLeft] at hFormula
  rw [PiLp.add_apply, hDeriv, hBsum]
  exact hFormula

/-- The scalar weight is applied before differentiation. Dividing its
output recovers the literal logarithmic derivative and leaves every
connection and Christoffel coefficient unchanged. -/
private theorem removeWeightFromSlot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ φ' : ℝ) (hφ : φ ≠ 0) (B H : F →L[ℝ] F)
    (γ : Fin 4 → ℝ) (u : Fin 4 → F) (j : Fin 4) (du : F) :
    φ⁻¹ • ((φ • du + φ' • u j) + B (φ • u j) -
      (∑ k : Fin 4, γ k • (φ • u k)) + H (φ • u j)) =
    du + B (u j) - (∑ k : Fin 4, γ k • u k) + H (u j) + (φ' / φ) • u j := by
  have hSum :
      (∑ k : Fin 4, γ k • (φ • u k)) = φ • ∑ k : Fin 4, γ k • u k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm (γ k) φ (u k)
  rw [hSum]
  simp only [map_smul, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ hφ, one_smul]
  rw [div_eq_mul_inv, mul_comm φ' φ⁻¹]
  abel



set_option linter.style.haveILetI false in
set_option maxHeartbeats 30000000 in
theorem the_same_weighted_frozen_asd_core_has_its_actual_ordinary_matrix_rows :
    expectedType := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Dref _μ ad hGeo hWeight hWeightPos V F b d T0 a₀ L Uhat c coord qMap U fiber
    _read0 dir gram hUhat hCompact hClosure T1 read1 frameMat hOriented

  obtain ⟨U',gV,B,H,hU',hCU',hU'U,_,hPositive,hMetricAxes,hB,hH,hBValue,hHValue,_⟩ :=
    OriginalASDNormalizedOrdinaryChartHasItsActualMetricAndFirstConnectionCoefficients.the_same_original_ordinary_chart_has_the_literal_smooth_metric_and_reference_coefficients
      S hGeo a₀ L Uhat hUhat hCompact hClosure
  have hSub : Uhat ⊆ U' := subset_closure.trans hCU'
  have hBase (x : V) (hx : x ∈ U') :
      qMap x ∈ (trivializationAt ad (ASDAdjoint.Fiber E) a₀).baseSet := (hU'U hx).2
  obtain ⟨raw, hRaw, hRawData⟩ := ordinaryAffineLocalDiffeo G a₀ L
  let part := raw.toPartialEquiv.copy qMap hRaw raw.symm rfl raw.source rfl raw.target rfl
  let chart := raw.replacePartialEquiv part (PartialEquiv.copy_eq _ _ _ _ _ _ _ _ _).symm
  have hChartEq : chart = raw := raw.replacePartialEquiv_eq_self _ _
  have hChart (x : V) (hx : x ∈ U') :
      x ∈ chart.source ∧ ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart x ∧
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ chart.symm (chart x) := by
    rw [hChartEq]
    exact hRawData x (hU'U hx).1
  have hMap (x : V) (hx : x ∈ U') : ContMDiffAt (𝓡 4) (𝓡 4) ∞ qMap x := (hChart x hx).2.1
  have hDiff (x : V) (hx : x ∈ U') : (mfderiv (𝓡 4) (𝓡 4) qMap x).IsInvertible :=
    original_smooth_local_coordinate_mfderiv_invertible chart x (hChart x hx).1
      (hChart x hx).2.1 (hChart x hx).2.2
  let R (x : V) : V →L[ℝ] TangentSpace (𝓡 4) (qMap x) :=
    (mfderiv (𝓡 4) (𝓡 4) qMap x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap
  have hEqv (x : V) (hx : x ∈ U') :
      ∃ e : V ≃L[ℝ] TangentSpace (𝓡 4) (qMap x), e.toContinuousLinearMap = R x := by
    obtain ⟨Lx,hLx⟩ := hDiff x hx
    refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.trans Lx, ?_⟩
    ext u
    exact congrArg (fun M : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) (qMap x) =>
      M ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) hLx
  have hMetric (x : V) (hx : x ∈ U') (v w : V) :
      originalCoverMetricLinear gV x v w = g.tensor (qMap x) (R x v) (R x w) :=
    metricFromAxes g gV (qMap x) x (R x) (hMetricAxes x hx) v w
  have hMetricNative (x : V) (hx : x ∈ U') (v w : TangentSpace (𝓡 4) x) :
      gV.tensor x v w = g.tensor (qMap x)
        (mfderiv (𝓡 4) (𝓡 4) qMap x v) (mfderiv (𝓡 4) (𝓡 4) qMap x w) := by
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    have hM := hMetric x hx (e v) (e w)
    rw [original_cover_metric_linear_value] at hM
    change gV.tensor x (e.symm (e v)) (e.symm (e w)) =
      g.tensor (qMap x) (mfderiv (𝓡 4) (𝓡 4) qMap x (e.symm (e v)))
        (mfderiv (𝓡 4) (𝓡 4) qMap x (e.symm (e w))) at hM
    rw [e.symm_apply_apply v, e.symm_apply_apply w] at hM
    exact hM
  have hDirection (x : V) (hx : x ∈ U') (v : V) :
      ∃ X : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) P)) ∧
        ∀ᶠ z in 𝓝 x, X (qMap z) = R z v :=
    globalSmoothFieldInSameLocalDirection G chart U' hU' (fun _ hz => (hChart _ hz).1)
      (fun z hz => (hChart z hz).2.1) (fun z hz => (hChart z hz).2.2) x hx v
  have hPull (x : V) (hx : x ∈ U') (X : CovariantSobolev.VectorField (n := 4) (M := P))
      (v : V) (hX : ∀ᶠ z in 𝓝 x, X (qMap z) = R z v) :
      (fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap X z)) =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [hX, hU'.mem_nhds hx] with z hXz hz
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z
    have hPullZ : _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap X z = e.symm v := by
      rw [_root_.VectorField.mpullback_apply, hXz]
      exact (hDiff z hz).inverse_apply_eq.mpr rfl
    rw [hPullZ]
    exact e.apply_symm_apply v

  let Γ := fun (i j k : Fin 4) (x : V) =>
    (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k
  let partialF := fun (i : Fin 4) (f : V → F) (x : V) => fderiv ℝ f x (d i)
  let φ := fun x : V => S.weight (qMap x)
  let Rf (x : V) : ASDAdjoint.Fiber E (qMap x) →L[ℝ] F :=
    b.repr.toContinuousLinearMap.comp (fiber x)
  have hFirst (T : T1) (hT : CovariantSobolev.SmoothTensor ad T) (i j : Fin 4)
      (x : V) (hx : x ∈ U') :
      DifferentiableAt ℝ (read1 T j) x ∧
      Rf x (CovariantSobolev.jetAt ad g Dref.val T 1 (qMap x) ![dir x i,dir x j]) =
        partialF i (read1 T j) x + B i x (read1 T j x) -
          ∑ k : Fin 4, Γ i j k x • read1 T k x := by
    as_aux_lemma =>
      obtain ⟨X,hX,hXg⟩ := hDirection x hx (d i)
      obtain ⟨Y,hY,hYg⟩ := hDirection x hx (d j)
      have hXi : X (qMap x) = dir x i := hXg.self_of_nhds
      have hYj : Y (qMap x) = dir x j := hYg.self_of_nhds
      let Xc := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap X
      let Yc := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap Y
      let LC := CovariantSobolev.leviCivitaFormula g Y X
      let γ := originalCoverChristoffelLinear gV x (d i) (d j)
      let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
      have hLC := original_native_levi_civita_pullback gV g qMap U' hU' x hx
        (hMap x hx) hDiff hMetricNative X Y
        (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
      have hXx : e (Xc x) = d i := (hPull x hx X (d i) hXg).self_of_nhds
      have hYx : e (Yc x) = d j := (hPull x hx Y (d j) hYg).self_of_nhds
      have hLCc : e (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap LC x) = γ := by
        rw [← hLC, original_model_levi_civita_derivative_add_christoffel,
          (hPull x hx Y (d j) hYg).fderiv_eq, hXx, hYx, ← original_cover_christoffel_linear_value]
        simp [γ]
      have hLCn : LC (qMap x) = R x γ := by
        have hP : _root_.VectorField.mpullback (𝓡 4) (𝓡 4) qMap LC x = e.symm γ :=
          e.injective (hLCc.trans (e.apply_symm_apply γ).symm)
        rw [_root_.VectorField.mpullback_apply] at hP
        exact (hDiff x hx).inverse_apply_eq.mp hP
      let σ : ASDAdjoint.Section E := fun q => T q (fun _ => Y q)
      have hσ := original_smooth_one_form_evaluated_on_global_vector E J T hT Y hY
      let readσ := fun z => Rf z (σ (qMap z))
      have hs : DifferentiableAt ℝ readσ x ∧
          Rf x (Dref.val σ (qMap x) (dir x i)) = partialF i readσ x + B i x (readσ x) :=
        sectionFrameDerivative E J S.reference.val.val Dref a₀ b qMap U' x
          hU' hx (hMap x hx) hBase (d i) (B i x) (hBValue x hx i) σ hσ
      have hsGerm : read1 T j =ᶠ[𝓝 x] readσ := by
        filter_upwards [hYg] with z hz
        change Rf z (T (qMap z) ![dir z j]) = Rf z (T (qMap z) (fun _ => Y (qMap z)))
        rw [hz]
        apply congrArg (Rf z)
        apply congrArg (T (qMap z))
        funext t
        fin_cases t
        rfl
      refine ⟨hs.1.congr_of_eventuallyEq hsGerm, ?_⟩
      have hEval := original_native_one_form_derivative_evaluation E J g Dref.val
        T hT (qMap x) X Y (hX.contMDiffAt.mdifferentiableAt (by simp))
        (hY.contMDiffAt.mdifferentiableAt (by simp))
      rw [hXi, hYj] at hEval
      have hJet :
          CovariantSobolev.jetAt ad g Dref.val T 1 (qMap x) ![dir x i,dir x j] =
            Dref.val σ (qMap x) (dir x i) - T (qMap x) (fun _ => LC (qMap x)) := by
        have hj := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
          E J g S.reference.val.val Dref T hT 1 (qMap x)) ![dir x i,dir x j]
        rw [← hj]
        have hstep := AdjointHigherCovariantJets.smoothJetTensor_succ
          E J g S.reference.val.val Dref T hT 0
        change AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref T hT (0+1)
          (qMap x) ![dir x i,dir x j] = _
        rw [hstep]
        exact hEval
      have hΓsum :
          Rf x (T (qMap x) (fun _ => LC (qMap x))) =
            ∑ k : Fin 4, Γ i j k x • read1 T k x := by
        rw [hLCn]
        let D := (Rf x).comp ((oneSlot (T (qMap x))).comp (R x))
        have hD (v : V) : D v = Rf x (T (qMap x) (fun _ => R x v)) := by
          change Rf x (oneSlot (T (qMap x)) (R x v)) = _
          rw [oneSlot_value]
          apply congrArg (Rf x)
          apply congrArg (T (qMap x))
          funext t
          fin_cases t
          rfl
        rw [← hD γ, ← coordinate_sum γ, map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_smul, hD]
        change Γ i j k x • Rf x (T (qMap x) (fun _ => R x (d k))) =
          Γ i j k x • Rf x (T (qMap x) ![dir x k])
        apply congrArg (fun y : F => Γ i j k x • y)
        apply congrArg (Rf x)
        apply congrArg (T (qMap x))
        funext t
        fin_cases t
        rfl
      change Rf x _ = fderiv ℝ (read1 T j) x (d i) + B i x (read1 T j x) - _
      rw [hJet, map_sub, hΓsum, hs.2, hsGerm.fderiv_eq, hsGerm.self_of_nhds]

  refine ⟨gV,B,H,fun x hx => hPositive x (hSub hx),
    fun x hx i j => hMetricAxes x (hSub hx) i j,
    fun i => (hB i).mono hSub, hH.mono hSub, ?_, ?_⟩
  · intro T hT i j x hx
    exact (hFirst T hT i j x (hSub hx)).2
  · intro a freeze _ha _hFreeze a₁ cov ext k T u v



    obtain ⟨br,hBracket,_,hRows⟩ :=
      OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
    obtain ⟨_,r₀,r₂,hTrace,hExt,hR₂,hR₀⟩ := hRows hWeight k a₁ T
    have hu : CovariantSobolev.SmoothTensor ad u := T.val.property.1
    have hv : CovariantSobolev.SmoothTensor ad v :=
      original_smooth_scalar_mul_tensor E J S.weight hWeight 1 u hu
    have hComm (q : P) (a b : ASDAdjoint.Fiber E q) :
        br q a b = originalAdjointCommutator (E.Fiber q) a b := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro t
      exact hBracket q a b t
    let jet (q : P) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) :=
      AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val Dref v hv 1 q
    let rows (q : P) :
        ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) :=
      jet q + composedTwoSlots (br q) (oneSlot (a₁ q)) (oneSlot (v q))
    have hRowsValue (q : P) (X Y : TangentSpace (𝓡 4) q) :
        rows q ![X,Y] = CovariantSobolev.jetAt ad g Dref.val v 1 q ![X,Y] +
          br q (a₁ q ![X]) (v q ![Y]) := by
      change jet q ![X,Y] + br q (oneSlot (a₁ q) X) (oneSlot (v q) Y) = _
      rw [oneSlot_value, oneSlot_value]
      exact congrArg (fun z => z + br q (a₁ q ![X]) (v q ![Y]))
        (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value
          E J g S.reference.val.val Dref v hv 1 q) ![X,Y])
    have hReadV (j : Fin 4) (z : V) : read1 v j z = φ z • read1 u j z := by
      change Rf z ((S.weight (qMap z) • u (qMap z)) ![dir z j]) =
        φ z • Rf z (u (qMap z) ![dir z j])
      simp only [smul_apply, map_smul, φ]
    refine ⟨r₀,r₂,hR₂,hR₀,?_⟩
    intro x hx
    have hx' := hSub hx
    let q := qMap x
    have hφ₀ : φ x ≠ 0 := (hWeightPos q).ne'
    have hφ : DifferentiableAt ℝ φ x :=
      (hWeight.contMDiffAt.comp x (hMap x hx')).contDiffAt.differentiableAt (by simp)
    have hWeightedRow (i j : Fin 4) :
        (φ x)⁻¹ • Rf x (rows q ![dir x i,dir x j]) = cov u i j x := by
      as_aux_lemma =>
        have hd := (hFirst u hu i j x hx').1
        have hD := congrArg (fun D : V →L[ℝ] F => D (d i))
          (hφ.hasFDerivAt.smul hd.hasFDerivAt).fderiv
        change fderiv ℝ (fun z => φ z • read1 u j z) x (d i) =
          φ x • partialF i (read1 u j) x + fderiv ℝ φ x (d i) • read1 u j x at hD
        have hDV : partialF i (read1 v j) x =
            φ x • partialF i (read1 u j) x + fderiv ℝ φ x (d i) • read1 u j x := by
          change fderiv ℝ (read1 v j) x (d i) = _
          rw [funext (hReadV j)]
          exact hD
        have hb : Rf x (br q (a₁ q ![dir x i]) (v q ![dir x j])) =
            H x (read1 a₁ i x) (read1 v j x) := by
          rw [hComm]
          exact (hHValue x hx' _ _).symm
        rw [hRowsValue, map_add, (hFirst v hv i j x hx').2, hb, hDV]
        simp only [hReadV]
        exact removeWeightFromSlot (φ x) (fderiv ℝ φ x (d i)) hφ₀
          (B i x) (H x (read1 a₁ i x)) (fun k => Γ i j k x)
          (fun k => read1 u k x) j (partialF i (read1 u j) x)
    have hExterior (i j : Fin 4) :
        (φ x)⁻¹ • Rf x (r₂ q ![dir x i,dir x j]) = ext u i j x := by
      have h : r₂ q ![dir x i,dir x j] =
          rows q ![dir x i,dir x j] - rows q ![dir x j,dir x i] := by
        rw [hExt, hRowsValue, hRowsValue]
      rw [h, map_sub, smul_sub, hWeightedRow, hWeightedRow]
    obtain ⟨e, he⟩ := hEqv x hx'
    have heDir (i : Fin 4) : e (axis i) = dir x i :=
      DFunLike.congr_fun he (axis i)
    have heMetric (v w : V) :
        originalCoverMetricLinear gV x v w = g.tensor q (e v) (e w) := by
      change originalCoverMetricLinear gV x v w =
        g.tensor q (e.toContinuousLinearMap v) (e.toContinuousLinearMap w)
      rw [he]
      exact hMetric x hx' v w
    have hGram : CovariantSobolev.metricGram gV x = gram x := by
      rw [← cover_gram_is_metric_gram gV x]
      ext i j
      exact hMetricAxes x hx' i j
    have hTr : r₀ q 0 = ∑ i : Fin 4, ∑ j : Fin 4,
        ((gram x)⁻¹ i j) • rows q ![dir x i,dir x j] := by
      calc
        _ = ∑ i : Fin 4, ∑ j : Fin 4,
            ((CovariantSobolev.metricGram g q)⁻¹ i j) •
              rows q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j] := by
          simp only [hRowsValue]
          exact hTrace q
        _ = _ := by
          have h := trace_through_cover g gV q x e heMetric (rows q)
          change _ = ∑ i : Fin 4, ∑ j : Fin 4,
            (CovariantSobolev.metricGram gV x)⁻¹ i j • rows q ![e (axis i),e (axis j)] at h
          simpa only [hGram, heDir] using h
    refine ⟨?_,hExterior,?_⟩
    · change (φ x)⁻¹ • Rf x (r₀ q 0) = _
      rw [hTr]
      simp only [map_sum, map_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm (φ x)⁻¹ ((gram x)⁻¹ i j), hWeightedRow]
    · intro l
      let pair := fun k : Fin 6 => ![dir x (ASDGeometry.pairFirst k),dir x (ASDGeometry.pairSecond k)]
      let ge : M4 := fun i j => g.tensor q (e (axis i)) (e (axis j))
      let me : M4 := fun i j => (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i
      have hge : ge = gram x := by
        ext i j
        change g.tensor q (e (axis i)) (e (axis j)) = _
        rw [heDir, heDir]
      have hme : me = frameMat x := by
        ext i j
        change (ASDGeometry.tangentCoordinates G q (e (axis j))).ofLp i = _
        rw [heDir]
      have hgePos : Matrix.PosDef ge := by rw [hge]; exact hPositive x hx'
      have hor : ASDGeometry.volumeCoefficient G g q * Matrix.det me = Real.sqrt (Matrix.det ge) := by
        rw [hme, hge]
        exact hOriented x hx
      have hh := hodgeInAxes G g q e (r₂ q) hgePos hor l
      change ASDGeometry.hodgeAt G g q (r₂ q)
          ![e (axis (ASDGeometry.pairFirst l)),e (axis (ASDGeometry.pairSecond l))] =
        ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient ge l k •
          r₂ q ![e (axis (ASDGeometry.pairFirst k)), e (axis (ASDGeometry.pairSecond k))] at hh
      simp only [hge, heDir] at hh
      have hC :
          (φ x)⁻¹ • Rf x (ASDGeometry.hodgeAt G g q (r₂ q) (pair l)) =
            ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient (gram x) l k •
              ext u (ASDGeometry.pairFirst k) (ASDGeometry.pairSecond k) x := by
        change (φ x)⁻¹ • Rf x (ASDGeometry.hodgeAt G g q (r₂ q)
          ![dir x (ASDGeometry.pairFirst l),dir x (ASDGeometry.pairSecond l)]) = _
        rw [hh]
        simp only [map_sum, map_smul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [smul_comm (φ x)⁻¹, hExterior]
      change (2 / φ x) • Rf x (ASDClosedGraph.selfDualPart E g r₂ q (pair l)) = _
      change (2 / φ x) • Rf x
          ((1 / 2 : ℝ) • (r₂ q (pair l) + ASDGeometry.hodgeAt G g q (r₂ q) (pair l))) = _
      have hFactor : (2 / φ x) * (1 / 2 : ℝ) = (φ x)⁻¹ := by
        rw [div_eq_mul_inv]
        ring
      rw [map_smul, smul_smul, hFactor, map_add, smul_add, hC]
      exact congrArg (fun z => z + _) (hExterior (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l))

end KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows

