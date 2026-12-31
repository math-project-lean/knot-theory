import KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 120000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAxisCoefficientReadsBothTheWholeJetAndEveryScalarTest

universe u

/- A rank-one covariant tensor has an entire function Fin 1 → Fin 4
as its index. Evaluation at zero counts each frame vector once. -/
private theorem singleton_sum.{v}
    {A : Type u} {V : Type v} [Norm V]
    (T : (Fin 1 → A) → V) (e : Fin 4 → A) :
    (∑ a : Fin 1 → Fin 4, ‖T (fun k => e (a k))‖ ^ 2) =
      ∑ i : Fin 4, ‖T ![e i]‖ ^ 2 := by
  classical
  let pick : (Fin 1 → Fin 4) ≃ Fin 4 :=
    { toFun := fun a => a 0
      invFun := fun i _ => i
      left_inv := by
        intro a
        funext k
        exact congrArg a (Subsingleton.elim 0 k)
      right_inv := fun _ => rfl }
  refine Eq.trans ?_ (Equiv.sum_comp pick (fun i => ‖T ![e i]‖ ^ 2))
  apply Finset.sum_congr rfl
  intro a _
  have ha : (fun k => e (a k)) = ![e (pick a)] := by
    funext k
    fin_cases k
    rfl
  rw [ha]

/- Polarize after summing. This uses no choice of a measurable frame
in the target fiber and no reconstruction of individual CFC entries. -/
private theorem inner_from_squares.{v,w}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Z : Type w} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (x y : Z) (s t : Fin 4 → V)
    (hx : ‖x‖ ^ 2 = ∑ i, ‖s i‖ ^ 2)
    (hy : ‖y‖ ^ 2 = ∑ i, ‖t i‖ ^ 2)
    (hxy : ‖x + y‖ ^ 2 = ∑ i, ‖s i + t i‖ ^ 2) :
    ⟪x, y⟫_ℝ = ∑ i, ⟪s i, t i⟫_ℝ := by
  have hs : (∑ i, ‖s i + t i‖ ^ 2) =
      (∑ i, ‖s i‖ ^ 2) + 2 * (∑ i, ⟪s i, t i⟫_ℝ) + (∑ i, ‖t i‖ ^ 2) := by
    simp only [norm_add_sq_real, Finset.sum_add_distrib, Finset.mul_sum]
  rw [norm_add_sq_real, hx, hy, hs] at hxy
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    (add_left_cancel (add_right_cancel hxy))

/- Weight the axis coefficient once. The scalar in the test already
contains the factor multiplying the unit vector. -/
private theorem axis_energy.{v}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : V) (hn : ‖n‖ = 1) (t : Fin 4 → V) (r : ℝ)
    (ht : ∀ i, t i = ⟪t i, n⟫_ℝ • n) :
    (∑ i, (r * ⟪t i, n⟫_ℝ) ^ 2) = r ^ 2 * ∑ i, ‖t i‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : ‖t i‖ = |⟪t i, n⟫_ℝ| := by
    calc
      ‖t i‖ = ‖⟪t i, n⟫_ℝ • n‖ := congrArg norm (ht i)
      _ = _ := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  rw [mul_pow, h, sq_abs]

private theorem axis_duality.{v}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n : V) (s t : Fin 4 → V) (r : ℝ) (b : Fin 4 → ℝ)
    (hs : ∀ i, s i = b i • (r • n)) :
    (∑ i, ⟪s i, t i⟫_ℝ) = ∑ i, b i * (r * ⟪t i, n⟫_ℝ) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hs, real_inner_smul_left, real_inner_smul_left, real_inner_comm (t i) n]

theorem the_axis_coefficient_reads_both_the_whole_jet_and_every_scalar_test :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let μ := S.measure
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let ad := ASDAdjoint.AdjointModel
    let Read := fun q : P => CFCMetricReadout.originalTensorReadout
      (p := 1) (V := ASDAdjoint.Fiber E) ad g q ASDDomains.coefficientBasis
    let Tensor := ASDAdjoint.CovariantTensor E
    ∀ j : Tensor 0, (∀ q, ‖j q 0‖ = 1) →
    ∀ (x : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 m)
      (D : Tensor 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
      1 m (fun _ => 1) x D →
    (∀ᵐ q ∂μ, ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (D q ![v]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (D q ![v])
        (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
    let e := CovariantSobolev.metricFrame g
    let α := fun (q : P) (i : Fin 4) => φ q * ⟪D q ![e q i], j q 0⟫_ℝ
    ∀ᵐ q ∂μ,
      (∀ v, D q ![v] = ⟪D q ![v], j q 0⟫_ℝ • j q 0) ∧
      (∑ i, α q i ^ 2) = φ q ^ 2 * ‖(x.val 0) q‖ ^ 2 ∧
      ∀ (W : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q) (b : Fin 4 → ℝ),
        (∀ i, W ![e q i] = b i • (φ q • j q 0)) →
        ⟪Read q W, (x.val 0) q⟫_ℝ = ∑ i, b i * α q i := by
  classical
  intro K disk ν omega S _hGeom G P μ E J g m φ ad Read Tensor j hj x D hphys hcomm e α
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  let b₀ := ASDDomains.coefficientBasis
  have hD : ∀ᵐ q ∂μ, Read q (D q) = (x.val 0) q := by
    have hraw :
        CovariantWeakSobolev.weightedTensor ad g b₀ (fun _ => 1) D =ᵐ[μ]
          (fun q => (1 : ℝ) • (x.val 0) q) := hphys
    filter_upwards [hraw] with q hq
    change CovariantWeakSobolev.weightedTensor ad g b₀ (fun _ => 1) D q =
      (1 : ℝ) • (x.val 0) q at hq
    have hc : CovariantWeakSobolev.weightedTensor ad g b₀ (fun _ => 1) D q =
        Read q (D q) := by
      apply WithLp.ofLp_injective 2
      funext a
      change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient (V := ASDAdjoint.Fiber E) ad b₀ q
        (D q (fun k => e q (a.1 k))) a.2 =
        CovariantSobolev.metricFiberCoefficient (V := ASDAdjoint.Fiber E) ad b₀ q (D q (fun k => e q (a.1 k))) a.2
      exact one_mul _
    exact hc.symm.trans (hq.trans (one_smul ℝ _))
  filter_upwards [hcomm, hD] with q hc hq
  change Read q (D q) = (x.val 0) q at hq
  have hline (v : TangentSpace (𝓡 4) q) :
      D q ![v] = ⟪D q ![v], j q 0⟫_ℝ • j q 0 := by
    have haxis :=
      every_commuting_adjoint_in_the_actual_rank_two_fiber_is_a_real_multiple_of_its_unit_axis
        S q (j q 0) (hj q)
    have hv := haxis.2.2 (D q ![v]) (hc v)
    rw [real_inner_comm (D q ![v]) (j q 0)] at hv
    exact hv
  refine ⟨hline, ?_⟩
  let slot := fun (U : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q)
    (i : Fin 4) => U ![e q i]
  have hs (U : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q) :
      ‖Read q U‖ ^ 2 = ∑ i, ‖slot U i‖ ^ 2 := by
    have h := CFCMetricReadout.originalTensorReadout_norm_sq
      (p := 1) (V := ASDAdjoint.Fiber E) ad g q b₀
      (CFCMetricReadout.originalMetricONB g q) U
    simp only [CFCMetricReadout.originalMetricONB_full_value, physicalTensor_apply] at h
    exact h.trans (singleton_sum (fun a => U a) (e q))
  have hsq : ‖(x.val 0) q‖ ^ 2 = ∑ i, ‖slot (D q) i‖ ^ 2 := by
    rw [← hq]
    exact hs (D q)
  constructor
  · refine Eq.trans (axis_energy (j q 0) (hj q) (slot (D q)) (φ q)
      (fun i => hline (e q i))) ?_
    exact congrArg (fun z : ℝ => φ q ^ 2 * z) hsq.symm
  · intro W b hb
    rw [← hq]
    have hsum : ‖Read q W + Read q (D q)‖ ^ 2 =
        ∑ i, ‖slot W i + slot (D q) i‖ ^ 2 := by
      rw [← map_add]
      exact hs (W + D q)
    exact (inner_from_squares (Read q W) (Read q (D q)) (slot W) (slot (D q))
      (hs W) (hs (D q)) hsum).trans (axis_duality (j q 0) (slot W) (slot (D q)) (φ q) b hb)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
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
    let μ := S.measure
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let ad := ASDAdjoint.AdjointModel
    let Read := fun q : P => CFCMetricReadout.originalTensorReadout
      (p := 1) (V := ASDAdjoint.Fiber E) ad g q ASDDomains.coefficientBasis
    let Tensor := ASDAdjoint.CovariantTensor E
    ∀ j : Tensor 0, (∀ q, ‖j q 0‖ = 1) →
    ∀ (x : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val S.nativeAdjoint 1 m)
      (D : Tensor 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val S.nativeAdjoint
      1 m (fun _ => 1) x D →
    (∀ᵐ q ∂μ, ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (D q ![v]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (D q ![v])
        (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
    let e := CovariantSobolev.metricFrame g
    let α := fun (q : P) (i : Fin 4) => φ q * ⟪D q ![e q i], j q 0⟫_ℝ
    ∀ᵐ q ∂μ,
      (∀ v, D q ![v] = ⟪D q ![v], j q 0⟫_ℝ • j q 0) ∧
      (∑ i, α q i ^ 2) = φ q ^ 2 * ‖(x.val 0) q‖ ^ 2 ∧
      ∀ (W : TangentSpace (𝓡 4) q [×1]→L[ℝ] ASDAdjoint.Fiber E q) (b : Fin 4 → ℝ),
        (∀ i, W ![e q i] = b i • (φ q • j q 0)) →
        ⟪Read q W, (x.val 0) q⟫_ℝ = ∑ i, b i * α q i := the_axis_coefficient_reads_both_the_whole_jet_and_every_scalar_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAxisCoefficientReadsBothTheWholeJetAndEveryScalarTest
