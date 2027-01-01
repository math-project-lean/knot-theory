import KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates
import KnotHolonomy.ContractRevision20261020.NativeTensorTraceCancellation
import KnotHolonomy.ContractRevision20261020.NativeWeakTensorUniqueness

/-! The SAME original covariant derivative commutes with the actual
last-two-slot metric trace, in every rank. The derivative and every LC/fiber
connection coefficient below are the literal original ones. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeTensorTraceDerivative
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeTensorTraceLast NativeTensorTraceCoordinates
open NativeTensorTraceCancellation

theorem nativeTrace_cons_lastTwo {I : Type*} {p : ℕ}
    (direction : I) (index : Fin p → I) (i j : I) :
    (Fin.cases direction
      (Fin.snoc (α := fun _ : Fin (p+2) => I)
        (Fin.snoc (α := fun _ : Fin (p+1) => I) index i) j) : Fin (p+3) → I) =
      Fin.snoc (α := fun _ : Fin (p+3) => I)
        (Fin.snoc (α := fun _ : Fin (p+2) => I) (Fin.cases direction index) i) j := by
  change Fin.cons (α := fun _ : Fin (p+3) => I) direction
      (Fin.snoc (α := fun _ : Fin (p+2) => I)
        (Fin.snoc (α := fun _ : Fin (p+1) => I) index i) j) =
    Fin.snoc (α := fun _ : Fin (p+3) => I)
      (Fin.snoc (α := fun _ : Fin (p+2) => I)
        (Fin.cons (α := fun _ : Fin (p+1) => I) direction index) i) j
  rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_snoc_eq_snoc_cons]

theorem nativeTrace_fiberConnection {n p r : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Fin r → ℝ)
    (T : (Fin (p+2) → Fin n) → Fin r → ℝ) (index : Fin p → Fin n) :
    (∑ input : Fin r, A input * nativeTensorIndexTrace H (fun full => T full input) index) =
      nativeTensorIndexTrace H (fun full => ∑ input : Fin r, A input*T full input) index := by
  simp only [nativeTensorIndexTrace,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro input _
  ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M)

theorem nativeTensorTraceLast_coefficient_fderiv {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (hT : SmoothTensor F T)
    (a : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) a)
    (index : Fin p → Fin n) (out : Fin r) (v : Model n) :
    fderiv ℝ (tensorCoefficient F b (nativeTensorTraceLast g T) a index out) z v =
      nativeTensorIndexTrace (fun i j => fderiv ℝ (fun w => (chartMetric g a w)⁻¹ i j) z v)
        (fun full => tensorCoefficient F b T a full out z) index +
      nativeTensorIndexTrace (chartMetric g a z)⁻¹
        (fun full => fderiv ℝ (tensorCoefficient F b T a full out) z v) index := by
  have hU := (nativeWeakChartDomain_isOpen (n := n) F (V := V) a).mem_nhds hz
  have hh (i j : Fin n) : DifferentiableAt ℝ (fun w => (chartMetric g a w)⁻¹ i j) z :=
    ((nativeInverseChartMetricCoefficient_contDiffOn g a i j).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)).differentiableAt (by simp)
  have ht (i j : Fin n) : DifferentiableAt ℝ
      (tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out) z :=
    ((nativeSmoothTensorCoefficient_contDiffOn F b T hT a
      (Fin.snoc (Fin.snoc index i) j) out).contDiffAt hU).differentiableAt (by simp)
  have hp (i j : Fin n) : DifferentiableAt ℝ
      (fun w => (chartMetric g a w)⁻¹ i j *
        tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out w) z :=
    (hh i j).mul (ht i j)
  have hs (i : Fin n) : DifferentiableAt ℝ
      (fun w => ∑ j : Fin n, (chartMetric g a w)⁻¹ i j *
        tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out w) z :=
    DifferentiableAt.fun_sum (fun j _ => hp i j)
  have he : tensorCoefficient F b (nativeTensorTraceLast g T) a index out =ᶠ[𝓝 z]
      (fun w => ∑ i : Fin n, ∑ j : Fin n, (chartMetric g a w)⁻¹ i j *
        tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out w) := by
    filter_upwards [hU] with w hw
    exact nativeTensorTraceLast_coefficient g F b T a w hw index out
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ (fun w => (chartMetric g a w)⁻¹ i j) z v *
          tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out z +
        (chartMetric g a z)⁻¹ i j *
          fderiv ℝ (tensorCoefficient F b T a (Fin.snoc (Fin.snoc index i) j) out) z v) := by
      rw [he.fderiv_eq,fderiv_fun_sum (u := Finset.univ) (fun i _ => hs i),
        ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => hp i j),ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [fderiv_fun_mul (hh i j) (ht i j)]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    _ = _ := by simp only [nativeTensorIndexTrace,smul_eq_mul,Finset.sum_add_distrib]

variable (A : CovariantDerivative (𝓡 n) F V)

theorem nativeCovariantTensor_trace_coefficient {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (hT : SmoothTensor F T)
    (a : M) (z : Model n) (hz : z ∈ chartDomain (n := n) F (V := V) a)
    (direction : Fin n) (index : Fin p → Fin n) (out : Fin r) :
    tensorCoefficient F b (nativeCovariantTensor F g A (nativeTensorTraceLast g T)
        (nativeTensorTraceLast_smooth g F b T hT)) a (Fin.cases direction index) out z =
      tensorCoefficient F b (nativeTensorTraceLast g (nativeCovariantTensor F g A T hT))
        a (Fin.cases direction index) out z := by
  let H : Matrix (Fin n) (Fin n) ℝ := (chartMetric g a z)⁻¹
  let C : Matrix (Fin n) (Fin n) ℝ := fun i j => christoffel g a z i direction j
  let dH : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    fderiv ℝ (fun w => (chartMetric g a w)⁻¹ i j) z (EuclideanSpace.basisFun (Fin n) ℝ direction)
  let t : (Fin (p+2) → Fin n) → ℝ := fun full => tensorCoefficient F b T a full out z
  let dt : (Fin (p+2) → Fin n) → ℝ := fun full =>
    fderiv ℝ (tensorCoefficient F b T a full out) z (EuclideanSpace.basisFun (Fin n) ℝ direction)
  let c : (Fin (p+2) → Fin n) → ℝ := fun full =>
    ∑ input : Fin r, connectionCoefficient F A b a direction out input z *
      tensorCoefficient F b T a full input z
  let u : (Fin (p+2) → Fin n) → ℝ := fun full => dt full+c full
  have hdH : ∀ i j, dH i j = -(∑ k : Fin n, C i k*H k j) - ∑ k : Fin n, H i k*C j k :=
    fun i j => nativeInverseChartMetric_coordinate_derivative g a z hz.1 direction i j
  have hconn : (∑ input : Fin r, connectionCoefficient F A b a direction out input z *
      tensorCoefficient F b (nativeTensorTraceLast g T) a index input z) =
      nativeTensorIndexTrace H c index := by
    simp_rw [nativeTensorTraceLast_coefficient g F b T a z hz]
    exact nativeTrace_fiberConnection H
      (fun input => connectionCoefficient F A b a direction out input z)
      (fun full input => tensorCoefficient F b T a full input z) index
  have hfree : (∑ slot : Fin p, ∑ j : Fin n,
      christoffel g a z j direction (index slot) *
        tensorCoefficient F b (nativeTensorTraceLast g T) a (Function.update index slot j) out z) =
      nativeTensorIndexLC C (nativeTensorIndexTrace H t) index := by
    simp_rw [nativeTensorTraceLast_coefficient g F b T a z hz]
    rfl
  have hu : nativeTensorIndexTrace H u index =
      nativeTensorIndexTrace H dt index+nativeTensorIndexTrace H c index := by
    simp only [nativeTensorIndexTrace,u,smul_add,Finset.sum_add_distrib]
  have hstep (full : Fin (p+2) → Fin n) :
      u full-nativeTensorIndexLC C t full =
      tensorCoefficient F b (nativeCovariantTensor F g A T hT)
        a (Fin.cases direction full) out z := by
    exact (nativeCovariantTensor_coefficient_formula F b g A T hT a z hz direction full out).symm
  calc
    _ = nativeTensorIndexTrace dH t index+nativeTensorIndexTrace H dt index+
        nativeTensorIndexTrace H c index-nativeTensorIndexLC C (nativeTensorIndexTrace H t) index := by
      rw [nativeCovariantTensor_coefficient_formula F b g A (nativeTensorTraceLast g T)
        (nativeTensorTraceLast_smooth g F b T hT) a z hz direction index out,
        nativeTensorTraceLast_coefficient_fderiv F b g T hT a z hz,
        hconn,hfree]
    _ = nativeTensorIndexTrace dH t index+nativeTensorIndexTrace H u index-
        nativeTensorIndexLC C (nativeTensorIndexTrace H t) index := by rw [hu]; abel
    _ = nativeTensorIndexTrace H (fun full => u full-nativeTensorIndexLC C t full) index :=
      nativeTensorTrace_covariant_cancellation H C dH hdH t u index
    _ = nativeTensorIndexTrace H
        (fun full => tensorCoefficient F b (nativeCovariantTensor F g A T hT)
          a (Fin.cases direction full) out z) index := by simp_rw [hstep]
    _ = _ := by
      rw [nativeTensorTraceLast_coefficient g F b (nativeCovariantTensor F g A T hT) a z hz]
      simp only [nativeTensorIndexTrace,smul_eq_mul,nativeTrace_cons_lastTwo,H]

/-- No differentiated trace is postulated: it is the actual native
covariant tensor of the same smooth trace, and equals the trace of the
same native covariant tensor pointwise. -/
theorem nativeCovariantTensor_trace {p : ℕ}
    (T : Tensor (n := n) (V := V) (p+2)) (hT : SmoothTensor F T) :
    nativeCovariantTensor F g A (nativeTensorTraceLast g T)
        (nativeTensorTraceLast_smooth g F b T hT) =
      nativeTensorTraceLast g (nativeCovariantTensor F g A T hT) := by
  funext q
  let z := (extChartAt (𝓡 n) q) q
  have hpoint : (extChartAt (𝓡 n) q).symm z = q :=
    (extChartAt (𝓡 n) q).left_inv (mem_extChartAt_source q)
  have hz : z ∈ chartDomain (n := n) F (V := V) q := by
    refine ⟨mem_extChartAt_target q,?_⟩
    change (extChartAt (𝓡 n) q).symm z ∈ (trivializationAt F V q).baseSet
    rw [hpoint]
    exact mem_baseSet_trivializationAt F V q
  have h := nativeTensor_eq_of_chartCoefficient_eq F b
    (nativeCovariantTensor F g A (nativeTensorTraceLast g T) (nativeTensorTraceLast_smooth g F b T hT))
    (nativeTensorTraceLast g (nativeCovariantTensor F g A T hT)) q z hz (by
      intro full out
      have hfull : Fin.cases (full 0) (fun j => full j.succ) = full := by
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      simpa only [hfull] using nativeCovariantTensor_trace_coefficient F b g A T hT q z hz
        (full 0) (fun j => full j.succ) out)
  let P : M → Prop := fun r =>
    nativeCovariantTensor F g A (nativeTensorTraceLast g T)
      (nativeTensorTraceLast_smooth g F b T hT) r =
    nativeTensorTraceLast g (nativeCovariantTensor F g A T hT) r
  have hp : P ((extChartAt (𝓡 n) q).symm z) := h
  exact Eq.mp (congrArg P hpoint) hp

end KnotHolonomy.ContractRevision20261020.NativeTensorTraceDerivative
