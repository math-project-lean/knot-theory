import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorDerivative
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorBound

/-!
First native covariant-jet product control for the actual adjoint tensors.
Both first derivatives are the original same-reference derivatives, and all
four norms use the actual metric coefficient arrays. This is the quantitative
product step used at higher original jet orders.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeMetricCoordinates NativeWeakCurvatureConstruction NativeSharpCommutatorBound

section FirstSlot
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

theorem nativeWeightedTensor_firstSlot_norm_sq {p : ℕ}
    (a : Tensor (n := n) (V := V) (p+1)) (q : M) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) a q‖^2 =
      ∑ i : Fin n, ∑ index : Fin p → Fin n,
        ‖a q (Fin.cons (metricFrame g q i) (fun j => metricFrame g q (index j)))‖^2 := by
  rw [actualWeightedTensor_norm_sq]
  have hs := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (p+1) => Fin n)).symm
    (fun index : Fin (p+1) → Fin n => ‖a q (fun j => metricFrame g q (index j))‖^2)
    (fun pair : Fin n × (Fin p → Fin n) =>
      ‖a q (Fin.cons (metricFrame g q pair.1) (fun j => metricFrame g q (pair.2 j)))‖^2)
    (by
      intro index
      apply congrArg (fun v : Fin (p+1) → TangentSpace (𝓡 n) q => ‖a q v‖^2)
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl)
  simpa only [Fintype.sum_prod_type] using hs

end FirstSlot

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDAdjoint
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

include J

theorem nativeCommutator_derivative_frame_sum_bound
    {I R D : Type*} [Fintype I] [Fintype R] [Fintype D]
    (q : ASDGeometry.Complement G)
    (a : I → Fiber E q) (b : R → Fiber E q)
    (da : D → I → Fiber E q) (db : D → R → Fiber E q) :
    (∑ k : D, ∑ i : I, ∑ j : R,
      ‖actualCommutator (E.Fiber q) (da k i) (b j) +
        actualCommutator (E.Fiber q) (a i) (db k j)‖^2) ≤
      8 * ((∑ k : D, ∑ i : I, ‖da k i‖^2) * (∑ j : R, ‖b j‖^2) +
        (∑ i : I, ‖a i‖^2) * (∑ k : D, ∑ j : R, ‖db k j‖^2)) := by
  classical
  have hp (k : D) (i : I) (j : R) :
      ‖actualCommutator (E.Fiber q) (da k i) (b j) +
        actualCommutator (E.Fiber q) (a i) (db k j)‖^2 ≤
      8 * ‖da k i‖^2 * ‖b j‖^2 + 8 * ‖a i‖^2 * ‖db k j‖^2 := by
    have h1 := norm_actualCommutator_fiber_le_two E J q (da k i) (b j)
    have h2 := norm_actualCommutator_fiber_le_two E J q (a i) (db k j)
    have h1sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
    have h2sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h2
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (norm_add_le (actualCommutator (E.Fiber q) (da k i) (b j))
        (actualCommutator (E.Fiber q) (a i) (db k j)))
    nlinarith [sq_nonneg (‖actualCommutator (E.Fiber q) (da k i) (b j)‖ -
      ‖actualCommutator (E.Fiber q) (a i) (db k j)‖)]
  have hfirst : (∑ k : D, ∑ i : I, ∑ j : R, 8 * ‖da k i‖^2 * ‖b j‖^2) =
      8 * (∑ k : D, ∑ i : I, ‖da k i‖^2) * (∑ j : R, ‖b j‖^2) := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  have hsecond : (∑ k : D, ∑ i : I, ∑ j : R, 8 * ‖a i‖^2 * ‖db k j‖^2) =
      8 * (∑ i : I, ‖a i‖^2) * (∑ k : D, ∑ j : R, ‖db k j‖^2) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
  calc
    _ ≤ ∑ k : D, ∑ i : I, ∑ j : R,
        (8 * ‖da k i‖^2 * ‖b j‖^2 + 8 * ‖a i‖^2 * ‖db k j‖^2) := by
      exact Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun i hi =>
        Finset.sum_le_sum (fun j hj => hp k i j)))
    _ = _ := by simp only [Finset.sum_add_distrib,hfirst,hsecond]; ring

variable (g : ASDGeometry.Metric G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- Both actual first jets control the first jet of their actual bracket
tensor. In particular no derivative of one factor is replaced by an assumed
new tensor. -/
theorem nativeTensorCommutator_firstJet_coefficient_sq_bound {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor AdjointModel a) (hb : SmoothTensor AdjointModel b)
      (q : ASDGeometry.Complement G),
    ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeCovariantTensor AdjointModel g Dref.val (nativeTensorCommutator E a b)
        (nativeTensorCommutator_smooth E J a b ha hb)) q‖^2 ≤
    8 * (‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
      (nativeCovariantTensor AdjointModel g Dref.val a ha) q‖^2 *
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g b q‖^2 +
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g a q‖^2 *
      ‖KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g
        (nativeCovariantTensor AdjointModel g Dref.val b hb) q‖^2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb q
  let da := nativeCovariantTensor AdjointModel g Dref.val a ha
  let db := nativeCovariantTensor AdjointModel g Dref.val b hb
  let dc := nativeCovariantTensor AdjointModel g Dref.val (nativeTensorCommutator E a b)
    (nativeTensorCommutator_smooth E J a b ha hb)
  change ‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
    (fun _ => 1) dc q‖^2 ≤
    8 * (‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
      (fun _ => 1) da q‖^2 *
      ‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
        (fun _ => 1) b q‖^2 +
      ‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
        (fun _ => 1) a q‖^2 *
      ‖CovariantWeakSobolev.weightedTensor AdjointModel g ASDDomains.coefficientBasis
        (fun _ => 1) db q‖^2)
  rw [nativeWeightedTensor_firstSlot_norm_sq AdjointModel g ASDDomains.coefficientBasis dc q,
    nativeWeightedTensor_firstSlot_norm_sq AdjointModel g ASDDomains.coefficientBasis da q,
    nativeWeightedTensor_firstSlot_norm_sq AdjointModel g ASDDomains.coefficientBasis db q,
    actualWeightedTensor_norm_sq AdjointModel g ASDDomains.coefficientBasis a q,
    actualWeightedTensor_norm_sq AdjointModel g ASDDomains.coefficientBasis b q]
  have hdc (k : Fin 4) (index : Fin (p+r) → Fin 4) :=
    nativeTensorCommutator_covariantTensor_apply E J g Aref Dref a b ha hb q
      (metricFrame g q k) (fun i => metricFrame g q (index i))
  have hsum (k : Fin 4) :
      (∑ index : Fin (p+r) → Fin 4,
        ‖dc q (Fin.cons (metricFrame g q k) (fun i => metricFrame g q (index i)))‖^2) =
      ∑ i : Fin p → Fin 4, ∑ j : Fin r → Fin 4,
        ‖actualCommutator (E.Fiber q)
          (da q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (i l))))
          (b q (fun l => metricFrame g q (j l))) +
        actualCommutator (E.Fiber q) (a q (fun l => metricFrame g q (i l)))
          (db q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (j l))))‖^2 := by
    simp only [dc,hdc]
    have he := Fintype.sum_equiv (nativeTensorSlotSplit p r 4)
      (fun index : Fin (p+r) → Fin 4 =>
        ‖actualCommutator (E.Fiber q)
          (da q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (index (Fin.castAdd r l)))))
          (b q (fun l => metricFrame g q (index (Fin.natAdd p l)))) +
        actualCommutator (E.Fiber q) (a q (fun l => metricFrame g q (index (Fin.castAdd r l))))
          (db q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (index (Fin.natAdd p l)))))‖^2)
      (fun pair : (Fin p → Fin 4) × (Fin r → Fin 4) =>
        ‖actualCommutator (E.Fiber q)
          (da q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (pair.1 l))))
          (b q (fun l => metricFrame g q (pair.2 l))) +
        actualCommutator (E.Fiber q) (a q (fun l => metricFrame g q (pair.1 l)))
          (db q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (pair.2 l))))‖^2)
      (fun index => rfl)
    simpa only [Fintype.sum_prod_type] using he
  simp only [hsum]
  exact nativeCommutator_derivative_frame_sum_bound E J
    (I := Fin p → Fin 4) (R := Fin r → Fin 4) (D := Fin 4) q
    (fun i => a q (fun l => metricFrame g q (i l)))
    (fun j => b q (fun l => metricFrame g q (j l)))
    (fun k i => da q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (i l))))
    (fun k j => db q (Fin.cons (metricFrame g q k) (fun l => metricFrame g q (j l))))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
