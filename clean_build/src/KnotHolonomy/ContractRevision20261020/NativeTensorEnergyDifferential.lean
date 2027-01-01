import KnotHolonomy.ContractRevision20261020.NativeTensorFrameDerivative
import KnotHolonomy.ContractRevision20261020.NativeTensorEnergyCancellation
import KnotHolonomy.ContractRevision20261020.NativeInverseMetricDerivative
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
Intrinsic metric differentiation for every rank of the SAME original
adjoint tensor. The complete inverse-metric product rule cancels against
the exact original LC corrections. The resulting derivative pairs the
single original tensor with its single actual native covariant tensor.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem nativeInverseMetricTensorWeight_fderiv {p : ℕ}
    (g : SmoothMetric (n := n) M) (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i k : Fin p → Fin n) (v : Model n) :
    fderiv ℝ (fun w => ∏ j : Fin p, (chartMetric g a w)⁻¹ (i j) (k j)) z v =
      ∑ slot : Fin p, (∏ j ∈ Finset.univ.erase slot, (chartMetric g a z)⁻¹ (i j) (k j)) *
        fderiv ℝ (fun w => (chartMetric g a w)⁻¹ (i slot) (k slot)) z v := by
  classical
  have h (j : Fin p) : DifferentiableAt ℝ
      (fun w => (chartMetric g a w)⁻¹ (i j) (k j)) z :=
    ((nativeInverseChartMetricCoefficient_contDiffOn g a (i j) (k j)).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_finsetProd (u := Finset.univ) (fun j _ => h j)]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- The actual metric pairing with one tensor derivative is linear in the
same tangent direction. This is used to pass from a genuine chart basis to
every actual tangent vector, without changing any frame or tensor witness. -/
def nativeTensorCurryFirst {p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (q : M)
    (DT : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => TangentSpace (𝓡 n) q) W) :
    TangentSpace (𝓡 n) q →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W where
  toFun v :=
    { toMultilinearMap := MultilinearMap.curryLeft (n := p)
        (M := fun _ : Fin (p+1) => TangentSpace (𝓡 n) q) DT.toMultilinearMap v
      cont := by
        change Continuous (fun w : Fin p → TangentSpace (𝓡 n) q => DT (Fin.cons v w))
        apply DT.cont.comp
        apply continuous_pi
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact continuous_const
        · exact continuous_apply i }
  map_add' := by
    intro v w
    apply ContinuousMultilinearMap.ext
    intro args
    exact MultilinearMap.cons_add DT.toMultilinearMap args v w
  map_smul' := by
    intro c v
    apply ContinuousMultilinearMap.ext
    intro args
    exact MultilinearMap.cons_smul DT.toMultilinearMap args c v

theorem nativeTensorCurryFirst_apply {p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (q : M)
    (DT : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => TangentSpace (𝓡 n) q) W)
    (v : TangentSpace (𝓡 n) q) (w : Fin p → TangentSpace (𝓡 n) q) :
    nativeTensorCurryFirst q DT v w = DT (Fin.cons v w) := rfl

def nativeTensorDerivativePair {p : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (g : SmoothMetric (n := n) M) (q : M)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W)
    (DT : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => TangentSpace (𝓡 n) q) W) :
    TangentSpace (𝓡 n) q →ₗ[ℝ] ℝ where
  toFun v := ∑ index : Fin p → Fin n,
    ⟪DT (Fin.cons v (fun j => metricFrame g q (index j))),
      T (fun j => metricFrame g q (index j))⟫_ℝ
  map_add' := by
    intro v w
    change (∑ index : Fin p → Fin n,
      ⟪(nativeTensorCurryFirst q DT (v+w)) (fun j => metricFrame g q (index j)),
        T (fun j => metricFrame g q (index j))⟫_ℝ) = _
    simp only [map_add,ContinuousMultilinearMap.add_apply,inner_add_left,
      Finset.sum_add_distrib,nativeTensorCurryFirst_apply]
  map_smul' := by
    intro c v
    change (∑ index : Fin p → Fin n,
      ⟪(nativeTensorCurryFirst q DT (c • v)) (fun j => metricFrame g q (index j)),
        T (fun j => metricFrame g q (index j))⟫_ℝ) = _
    simp only [map_smul,ContinuousMultilinearMap.smul_apply,real_inner_smul_left,
      Finset.mul_sum,smul_eq_mul,nativeTensorCurryFirst_apply,RingHom.id_apply]

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) {r : ℕ} (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Exact energy derivative in one original coordinate direction, with
all metric derivatives cancelled against the actual native tensor step. -/
theorem nativeAdjointTensorEnergy_fixedChart_fderiv {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a)
      (dir : Fin 4),
      fderiv ℝ (fun w => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T
        ((extChartAt (𝓡 4) a).symm w)‖^2) z (EuclideanSpace.basisFun (Fin 4) ℝ dir) =
      2 * nativeTensorDerivativePair g ((extChartAt (𝓡 4) a).symm z)
        (T ((extChartAt (𝓡 4) a).symm z))
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT
          ((extChartAt (𝓡 4) a).symm z)) (chartFrame a z dir) := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT a z hz dir
  let x := (extChartAt (𝓡 4) a).symm z
  let H : Matrix (Fin 4) (Fin 4) ℝ := (chartMetric g a z)⁻¹
  let C : Matrix (Fin 4) (Fin 4) ℝ := fun i k => christoffel g a z i dir k
  let dH : Matrix (Fin 4) (Fin 4) ℝ := fun i k =>
    fderiv ℝ (fun w => (chartMetric g a w)⁻¹ i k) z (EuclideanSpace.basisFun (Fin 4) ℝ dir)
  let t : (Fin p → Fin 4) → ASDAdjoint.Fiber E x :=
    fun i => T x (fun j => chartFrame a z (i j))
  let u : (Fin p → Fin 4) → ASDAdjoint.Fiber E x := fun i =>
    Dref.val (fun y => T y (fun j => nativeFixedChartField a (i j) y)) x (chartFrame a z dir)
  let weight (i k : Fin p → Fin 4) (w : Model 4) : ℝ :=
    ∏ j : Fin p, (chartMetric g a w)⁻¹ (i j) (k j)
  let pair (i k : Fin p → Fin 4) (w : Model 4) : ℝ :=
    ⟪T ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (i j)),
      T ((extChartAt (𝓡 4) a).symm w) (fun j => chartFrame a w (k j))⟫_ℝ
  have hw (i k : Fin p → Fin 4) : DifferentiableAt ℝ (weight i k) z := by
    apply (contDiffAt_prod (fun (j : Fin p) _ =>
      (nativeInverseChartMetricCoefficient_contDiffOn g a (i j) (k j)).contDiffAt
        ((isOpen_extChartAt_target a).mem_nhds hz.1))).differentiableAt
    simp
  have hp (i k : Fin p → Fin 4) : DifferentiableAt ℝ (pair i k) z :=
    (nativeAdjointTensorInner_fixedChart_contDiffAt E J T hT T hT a z hz i k).differentiableAt (by simp)
  have hwp (i k : Fin p → Fin 4) : DifferentiableAt ℝ
      (fun w => weight i k w * pair i k w) z := (hw i k).mul (hp i k)
  have hsum (i : Fin p → Fin 4) : DifferentiableAt ℝ
      (fun w => ∑ k : Fin p → Fin 4, weight i k w * pair i k w) z :=
    DifferentiableAt.fun_sum (fun k _ => hwp i k)
  have he : (fun w => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T
      ((extChartAt (𝓡 4) a).symm w)‖^2) =ᶠ[𝓝 z]
      (fun w => ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4, weight i k w * pair i k w) := by
    filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz.1] with w hw
    exact actualWeightedTensor_norm_sq_fixedChart ASDAdjoint.AdjointModel g basis T a w hw
  have hH : ∀ i k, H i k = H k i := by
    have hG : (chartMetric g a z).transpose = chartMetric g a z := by
      ext i k
      exact chartMetric_symmetric g a z k i
    have hInv : H.transpose = H := by
      dsimp only [H]
      rw [Matrix.transpose_nonsing_inv,hG]
    intro i k
    exact (congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B k i) hInv)
  have hdH : ∀ i k, dH i k = -(∑ b : Fin 4, C i b * H b k) -
      ∑ b : Fin 4, H i b * C k b :=
    fun i k => nativeInverseChartMetric_coordinate_derivative g a z hz.1 dir i k
  have hstep (i : Fin p → Fin 4) :
      u i - ∑ slot : Fin p, nativeTensorSlotConnection C slot t i =
        nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT x
          (Fin.cons (chartFrame a z dir) (fun j => chartFrame a z (i j))) := by
    exact (nativeCovariantTensor_fixedChart_vector ASDAdjoint.AdjointModel g Dref.val
      T hT a z hz.1 dir i).symm
  have hpair : nativeTensorCoefficientPairing H
      (fun i => nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT x
        (Fin.cons (chartFrame a z dir) (fun j => chartFrame a z (i j)))) t =
      nativeTensorDerivativePair g x (T x)
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT x) (chartFrame a z dir) := by
    have h := actualMetricFrame_tensor_pairing_in_basis g x (actualFixedChartTangentBasis a z hz.1)
      (nativeTensorCurryFirst x (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT x)
        (chartFrame a z dir))
      (T x)
    simpa only [x,nativeTensorDerivativePair,LinearMap.coe_mk,AddHom.coe_mk,
      nativeTensorCoefficientPairing,actualFixedChartTangentBasis_gram,
      actualFixedChartTangentBasis_apply,nativeTensorCurryFirst_apply,H,t] using h.symm
  calc
    _ = ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
        ((∑ slot : Fin p, (∏ j ∈ Finset.univ.erase slot, H (i j) (k j)) *
            dH (i slot) (k slot)) * ⟪t i,t k⟫_ℝ +
          (∏ j : Fin p, H (i j) (k j)) * (⟪u i,t k⟫_ℝ + ⟪t i,u k⟫_ℝ)) := by
      rw [he.fderiv_eq,fderiv_fun_sum (u := Finset.univ) (fun i _ => hsum i),
        ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_fun_sum (u := Finset.univ) (fun k _ => hwp i k),ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [fderiv_fun_mul (hw i k) (hp i k)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      dsimp only [weight,pair]
      rw [nativeInverseMetricTensorWeight_fderiv g a z hz.1 i k,
        nativeAdjointTensorInner_fixedChart_fderiv E J Aref Dref T hT T hT a z hz.1 dir i k]
      dsimp only [H,dH,t,u,x]
      ring
    _ = 2 * nativeTensorCoefficientPairing H
        (fun i => u i - ∑ slot : Fin p, nativeTensorSlotConnection C slot t i) t :=
      nativeTensorMetric_energy_cancellation H C dH hH hdH t u
    _ = _ := by simp_rw [hstep]; rw [hpair]

/-- The exact intrinsic energy derivative in every actual tangent
direction. Equality is checked on a true fixed chart basis, so no
coordinate selector regularity is used. -/
theorem nativeAdjointTensorEnergy_mvfderiv {p : ℕ} :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (T : Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x => ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T x‖^2)
        q v = 2 * nativeTensorDerivativePair g q (T q)
          (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT q) v := by
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro T hT q v
  let energy : ASDGeometry.Complement G → ℝ := fun x =>
    ‖weightedTensor ASDAdjoint.AdjointModel g basis (fun _ => 1) T x‖^2
  have henergy := nativeAdjointTensorEnergy_contMDiff E J g basis T hT
  have hlocal (a : ASDGeometry.Complement G) (z : Model 4)
      (hz : z ∈ chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) :
      ∀ w : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) a).symm z),
        mvfderiv (𝓡 4) energy ((extChartAt (𝓡 4) a).symm z) w =
          2 * nativeTensorDerivativePair g ((extChartAt (𝓡 4) a).symm z)
            (T ((extChartAt (𝓡 4) a).symm z))
            (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT
              ((extChartAt (𝓡 4) a).symm z)) w := by
    let x := (extChartAt (𝓡 4) a).symm z
    let L := nativeTensorDerivativePair g x (T x)
      (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT x)
    have hLin : (mvfderiv (𝓡 4) energy x).toLinearMap = (2 : ℝ) • L := by
      apply (actualFixedChartTangentBasis a z hz.1).ext
      intro dir
      rw [actualFixedChartTangentBasis_apply]
      change mvfderiv (𝓡 4) energy x (chartFrame a z dir) = 2 * L (chartFrame a z dir)
      rw [← nativeScalarChartDerivative a z hz.1 energy
        ((henergy x).mdifferentiableAt (by simp)) dir]
      exact nativeAdjointTensorEnergy_fixedChart_fderiv E J g basis Aref Dref T hT a z hz dir
    intro w
    exact congrArg (fun L : TangentSpace (𝓡 4) x →ₗ[ℝ] ℝ => L w) hLin
  have hzq : (extChartAt (𝓡 4) q) q ∈
      chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q := by
    refine ⟨mem_extChartAt_target q,?_⟩
    change (extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) q) ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).baseSet
    rw [extChartAt_to_inv]
    exact mem_baseSet_trivializationAt _ _ q
  let P : ASDGeometry.Complement G → Prop := fun x =>
    ∀ w : TangentSpace (𝓡 4) x, mvfderiv (𝓡 4) energy x w =
      2 * nativeTensorDerivativePair g x (T x)
        (nativeCovariantTensor ASDAdjoint.AdjointModel g Dref.val T hT x) w
  have hl : P ((extChartAt (𝓡 4) q).symm ((extChartAt (𝓡 4) q) q)) :=
    hlocal q ((extChartAt (𝓡 4) q) q) hzq
  have hq : P q := (congrArg P (extChartAt_to_inv (I := 𝓡 4) q)).mp hl
  exact hq v

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
