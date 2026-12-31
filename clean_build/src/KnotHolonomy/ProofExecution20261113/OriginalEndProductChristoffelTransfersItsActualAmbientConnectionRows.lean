import KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
import KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
import KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
import KnotHolonomy.FullContracts20261013.BoundaryConeMetric

noncomputable section

open Set Filter Function Topology Manifold Matrix
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows

universe u

def ExpectedWholeB2355 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions →
    ∀ hn : (n : ℝ) ≠ 0,
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let End := UnitS3 × Completion.PositiveTime
      let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2
        (fun i : Fin 3 => z i.succ)
      ∀ (side : Bool) (p : End) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let s := extChartAt (𝓡 3) b
        let e := extChartAt (𝓡 4) q
        let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
        let g := S.metricData.metric
        let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
        let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
        let a3 := EuclideanSpace.basisFun (Fin 3) ℝ
        let parameter : Model 4 → End := fun z =>
          ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
        ∃ F : End → P,
          F p = q ∧
          (∀ᶠ z in 𝓝 p,
            ∃ hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk),
              F z = ASDGeometry.endPoint G side z hz) ∧
          let coord := e ∘ F ∘ parameter
          let J : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z r i =>
            fderiv ℝ coord z (a4 i) r
          let h := fun y => CovariantSobolev.chartMetric gB b y
          let Gprod := fun z => timeSpaceBlock 1 (h (spatial z))
          let dG := fun k i j : Fin 4 => fderiv ℝ (fun z => Gprod z i j) x (a4 k)
          let dh := fun k i j : Fin 3 => fderiv ℝ (fun z => h z i j) (spatial x) (a3 k)
          coord x = e q ∧ ContDiffAt ℝ ∞ coord x ∧ IsUnit (J x).det ∧
          (∀ᶠ z in 𝓝 x, ∀ i j : Fin 4,
            Gprod z i j =
              ∑ r : Fin 4, ∑ t : Fin 4,
                J z r i * CovariantSobolev.chartMetric g q (coord z) r t * J z t j) ∧
          dG = timeSpaceFirstDerivatives dh ∧
          (∀ i j : Fin 4, christoffelRows (Gprod x) dG 0 i j = 0) ∧
          (∀ out j : Fin 4, christoffelRows (Gprod x) dG out 0 j = 0) ∧
          (∀ out i : Fin 4, christoffelRows (Gprod x) dG out i 0 = 0) ∧
          (∀ out i j : Fin 3,
            christoffelRows (Gprod x) dG out.succ i.succ j.succ =
              CovariantSobolev.christoffel gB b (spatial x) out i j) ∧
          let H := fun r i j : Fin 4 =>
            fderiv ℝ (fun z => J z r j) x (a4 i)
          ∀ r i j : Fin 4,
            (∑ k : Fin 4, J x r k * christoffelRows (Gprod x) dG k i j) =
              H r i j + ∑ u' : Fin 4, ∑ v' : Fin 4,
                CovariantSobolev.christoffel g q (coord x) r u' v' * J x u' i * J x v' j

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 900000

open KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows
open private chartMetric_isUnit
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

private abbrev basisAxis (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

private def coordinateRows {d : ℕ} (C : Model d → Model d) (z : Model d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun r i => fderiv ℝ C z (basisAxis d i) r

private def coordinateHessian {d : ℕ} (C : Model d → Model d) (x : Model d)
    (r i j : Fin d) : ℝ :=
  fderiv ℝ (fun z => coordinateRows C z r j) x (basisAxis d i)

private def firstRows {d : ℕ} (B : Model d → Matrix (Fin d) (Fin d) ℝ) (z : Model d) :
    Fin d → Matrix (Fin d) (Fin d) ℝ :=
  fun k i j => fderiv ℝ (fun w => B w i j) z (basisAxis d k)

private def readDerivative {d : ℕ} (r j : Fin d) : (Model d →L[ℝ] Model d) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) (𝕜 := ℝ) r).comp
    (ContinuousLinearMap.apply ℝ (Model d) (basisAxis d j))

private theorem coordinateRows_hasFDerivAt {d : ℕ} {C : Model d → Model d} {x : Model d}
    (hC : ContDiffAt ℝ ∞ C x) (r j : Fin d) :
    HasFDerivAt (fun z => coordinateRows C z r j)
      ((readDerivative r j).comp (fderiv ℝ (fderiv ℝ C) x)) x :=
  (readDerivative r j).hasFDerivAt.comp x
    ((hC.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt

private theorem coordinateHessian_symmetric {d : ℕ} {C : Model d → Model d} {x : Model d}
    (hC : ContDiffAt ℝ ∞ C x) (r i j : Fin d) :
    coordinateHessian C x r i j = coordinateHessian C x r j i := by
  unfold coordinateHessian
  rw [(coordinateRows_hasFDerivAt hC r j).fderiv, (coordinateRows_hasFDerivAt hC r i).fderiv]
  exact congrArg (fun v : Model d => v r)
    (hC.isSymmSndFDerivAt (by simp) (basisAxis d i) (basisAxis d j))

private theorem firstRows_symmetric {d : ℕ} (B : Model d → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ y i j, B y i j = B y j i) (z : Model d) (k i j : Fin d) :
    firstRows B z k i j = firstRows B z k j i := by
  have h : (fun w => B w i j) = (fun w => B w j i) := funext fun w => hB w i j
  unfold firstRows
  rw [h]

private theorem derivative_of_eventual_gram
    {d : ℕ} (G B : Model d → Matrix (Fin d) (Fin d) ℝ)
    (C : Model d → Model d) (x : Model d)
    (hC : ContDiffAt ℝ ∞ C x)
    (hB : ∀ p q : Fin d, DifferentiableAt ℝ (fun w => B w p q) (C x))
    (hGram : ∀ᶠ z in 𝓝 x, ∀ i j : Fin d, G z i j =
      ∑ p : Fin d, ∑ q : Fin d, coordinateRows C z p i * B (C z) p q * coordinateRows C z q j)
    (k i j : Fin d) :
    let J := coordinateRows C x
    let H := coordinateHessian C x
    let h := B (C x)
    let dh := firstRows B (C x)
    firstRows G x k i j =
      (∑ p : Fin d, ∑ q : Fin d, (H p k i * h p q * J q j + J p i * h p q * H q k j)) +
      ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, J p i * J q j * J r k * dh r p q := by
  let J := coordinateRows C x
  let H := coordinateHessian C x
  let h := B (C x)
  let dh := firstRows B (C x)
  let V := fun w p q => B (C w) p q
  let row := fun w p q => coordinateRows C w p q
  let summand := fun w p q => row w p i * V w p q * row w q j
  have hC' := hC.differentiableAt (by simp)
  have hdV (p q : Fin d) : DifferentiableAt ℝ (fun w => V w p q) x := (hB p q).comp x hC'
  have hdRow (p q : Fin d) : DifferentiableAt ℝ (fun w => row w p q) x :=
    (coordinateRows_hasFDerivAt hC p q).differentiableAt
  have hdSummand (p q : Fin d) : DifferentiableAt ℝ (fun w => summand w p q) x :=
    ((hdRow p i).mul (hdV p q)).mul (hdRow q j)
  have hchain (p q : Fin d) : fderiv ℝ (fun w => V w p q) x (basisAxis d k) =
      ∑ r : Fin d, J r k * dh r p q := by
    change fderiv ℝ ((fun w => B w p q) ∘ C) x (basisAxis d k) = _
    rw [fderiv_comp x (hB p q) hC']
    change fderiv ℝ (fun w => B w p q) (C x) (fderiv ℝ C x (basisAxis d k)) = _
    have hBasis : (∑ r : Fin d, J r k • basisAxis d r) = fderiv ℝ C x (basisAxis d k) := by
      simpa only [EuclideanSpace.basisFun_repr, J, coordinateRows] using
        (basisAxis d).sum_repr (fderiv ℝ C x (basisAxis d k))
    rw [← hBasis, map_sum]
    simp only [map_smul, smul_eq_mul, dh, firstRows]
  have hproduct (p q : Fin d) :
      fderiv ℝ (fun w => summand w p q) x (basisAxis d k) =
        (H p k i * h p q * J q j + J p i * h p q * H q k j) +
        ∑ r : Fin d, J p i * J q j * J r k * dh r p q := by
    unfold summand
    rw [fderiv_fun_mul (c := fun w => row w p i * V w p q) ((hdRow p i).mul (hdV p q)) (hdRow q j),
      fderiv_fun_mul (hdRow p i) (hdV p q)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hchain p q]
    change (J p i * h p q) * H q k j + J q j *
        (J p i * (∑ r : Fin d, J r k * dh r p q) + h p q * H p k i) = _
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    calc
      _ = (H p k i * h p q * J q j + J p i * h p q * H q k j) +
          ∑ r : Fin d, J q j * (J p i * (J r k * dh r p q)) := by ring
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
  have hmetric : (fun z => G z i j) =ᶠ[𝓝 x]
      (fun z => ∑ p : Fin d, ∑ q : Fin d, summand z p q) :=
    hGram.mono fun _ hz => hz i j
  change fderiv ℝ (fun z => G z i j) x (basisAxis d k) = _
  rw [hmetric.fderiv_eq]
  rw [fderiv_fun_sum (fun p _ => DifferentiableAt.fun_sum (fun q _ => hdSummand p q))]
  simp only [_root_.sum_apply]
  calc
    _ = ∑ p : Fin d, ∑ q : Fin d, fderiv ℝ (fun w => summand w p q) x (basisAxis d k) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [fderiv_fun_sum (fun q _ => hdSummand p q), _root_.sum_apply]
    _ = _ := by
      simp only [hproduct, Finset.sum_add_distrib, H, h, J, dh]

theorem the_original_end_product_christoffel_transfers_its_actual_ambient_connection_rows :
    ExpectedWholeB2355.{u} := by
  intro K disk n omega S hGeom hn
  dsimp only
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side p ht hp
  let q := ASDGeometry.endPoint G side p hp
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint G side p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
  let parameter : Model 4 → UnitS3 × Completion.PositiveTime := fun z =>
    ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0, h⟩ else p.2)
  let g := S.metricData.metric
  let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
  let h := fun y => CovariantSobolev.chartMetric gB b y
  let Gprod := fun z => timeSpaceBlock 1 (h (spatial z))
  let dG := firstRows Gprod x
  let dh := firstRows h (spatial x)
  obtain ⟨F, hFp, hNear, hCoord, hSmooth, hJac, hGram, hDifferentials, hOut, hLeft, hRight, hSpatial⟩ :=
    the_original_end_coordinates_have_their_actual_product_christoffel_rows S hGeom hn side p ht hp
  let coord := e ∘ F ∘ parameter
  let B := fun y => CovariantSobolev.chartMetric g q y
  have hCoord' : coord x = e q := hCoord
  have hSmooth' : ContDiffAt ℝ ∞ coord x := hSmooth
  have hJac' : IsUnit (coordinateRows coord x).det := hJac
  have hGram' : ∀ᶠ z in 𝓝 x, ∀ i j : Fin 4,
      Gprod z i j = ∑ r : Fin 4, ∑ t : Fin 4,
        coordinateRows coord z r i * B (coord z) r t * coordinateRows coord z t j := hGram
  have hTarget : coord x ∈ e.target := by
    rw [hCoord']
    exact mem_extChartAt_target q
  have hSpatialX : spatial x = s b := by
    ext i
    rfl
  have hSpatialTarget : spatial x ∈ s.target := by
    rw [hSpatialX]
    exact mem_extChartAt_target b
  have hUnitSpatial : IsUnit (h (spatial x)).det := chartMetric_isUnit gB b hSpatialTarget
  have hUnitProd : IsUnit (Gprod x).det :=
    (christoffelRows_timeSpace_product 3 (h (spatial x)) dh hUnitSpatial).1
  have hUnitNative : IsUnit (B (coord x)).det := chartMetric_isUnit g q hTarget
  have hSymmB (z : Model 4) (i j : Fin 4) : B z i j = B z j i := g.symmetric _ _ _
  have hDiffNative (i j : Fin 4) : DifferentiableAt ℝ (fun y => B y i j) (coord x) := by
    have hDiff := (g.coefficients_smooth q i j _ hTarget).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hTarget)
    exact hDiff.differentiableAt (by simp)
  have hGramAt :
      ∀ i j : Fin 4, Gprod x i j = ∑ r : Fin 4, ∑ t : Fin 4,
        coordinateRows coord x r i * B (coord x) r t * coordinateRows coord x t j := by
    exact hGram'.self_of_nhds
  have hd := derivative_of_eventual_gram Gprod B coord x hSmooth' hDiffNative hGram'
  have htransfer := christoffelRows_coordinate_change 4
    (Gprod x) (B (coord x)) (coordinateRows coord x) dG (firstRows B (coord x))
    (coordinateHessian coord x) hUnitProd hUnitNative hJac'
    (hSymmB (coord x)) (firstRows_symmetric B hSymmB (coord x))
    (coordinateHessian_symmetric hSmooth') hGramAt hd
  refine ⟨F, hFp, hNear, hCoord, hSmooth, hJac, hGram, hDifferentials, hOut, hLeft, hRight, hSpatial, ?_⟩
  intro r i j
  change (∑ k : Fin 4, coordinateRows coord x r k * christoffelRows (Gprod x) dG k i j) =
    coordinateHessian coord x r i j + ∑ a : Fin 4, ∑ b : Fin 4,
      CovariantSobolev.christoffel g q (coord x) r a b *
        coordinateRows coord x a i * coordinateRows coord x b j
  calc
    _ = coordinateHessian coord x r i j + ∑ a : Fin 4, ∑ b : Fin 4,
        christoffelRows (B (coord x)) (firstRows B (coord x)) r a b *
          coordinateRows coord x a i * coordinateRows coord x b j := htransfer r i j
    _ = _ := congrArg (fun rows : ℝ => coordinateHessian coord x r i j + rows) <|
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        congrArg (fun m : ℝ => m * coordinateRows coord x a i * coordinateRows coord x b j)
          (original_christoffel_eq_rows g q (coord x) r a b).symm

end KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
