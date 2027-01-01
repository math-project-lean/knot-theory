import KnotHolonomy.ContractRevision20261020.PositiveWeightLocalInverse

/-! Exact zeroth-order coefficient identities with the original metric and
native fiber frame. No derivative, measure, norm or operator is replaced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.ASDDomains
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G)
variable (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)

/-- Merely a notation for the original metric-adjusted coefficient map at
weight one. It has the exact original frame and fiber metric parameters. -/
abbrev nativeTensorCoefficient {degree : ℕ}
    (T : ASDAdjoint.CovariantTensor E degree) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  exact CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis (fun _ => 1) T

/-- Scalar multiplication commutes with the actual metric-adjusted zeroth
coefficient, even when the scalar varies with the base point. -/
theorem nativeTensorCoefficient_smul
    (phi : ASDGeometry.Complement G → ℝ) {degree : ℕ}
    (T : ASDAdjoint.CovariantTensor E degree) (q : ASDGeometry.Complement G) :
    nativeTensorCoefficient E J g (fun p => phi p • T p) q =
      phi q • nativeTensorCoefficient E J g T q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  ext index
  simp only [nativeTensorCoefficient, CovariantWeakSobolev.weightedTensor,
    PiLp.toLp_apply, PiLp.smul_apply, one_mul,
    ContinuousMultilinearMap.smul_apply,
    CovariantSobolev.metricFiberCoefficient, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

/-- Exact norm equality at zeroth order. Higher covariant jets have product
derivative terms and are deliberately not identified by this equality. -/
theorem nativeTensorCoefficient_smul_norm
    (phi : ASDGeometry.Complement G → ℝ) {degree : ℕ}
    (T : ASDAdjoint.CovariantTensor E degree) (q : ASDGeometry.Complement G) :
    ‖nativeTensorCoefficient E J g (fun p => phi p • T p) q‖ =
      |phi q| * ‖nativeTensorCoefficient E J g T q‖ := by
  rw [nativeTensorCoefficient_smul E J g, norm_smul, Real.norm_eq_abs]

/-- The upper bound already present in EndRescalingCondition gives a zeroth
coefficient contraction. This does not claim a contraction of the Sobolev norm. -/
theorem regularEndRescaling_nativeTensorCoefficient_contraction
    {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    {phi : ASDGeometry.Complement G → ℝ} {reducible : Bool → Prop}
    {delta : Bool → ℝ}
    (h : RegularEndRescalingCondition E atlas reducible delta phi)
    {degree : ℕ} (T : ASDAdjoint.CovariantTensor E degree)
    (q : ASDGeometry.Complement G) :
    ‖nativeTensorCoefficient E J g (fun p => phi p • T p) q‖ ≤
      ‖nativeTensorCoefficient E J g T q‖ := by
  rw [nativeTensorCoefficient_smul_norm E J g,
    abs_of_pos (h.1.2.1 q).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.1.2.1 q).2

end KnotHolonomy.ContractRevision20261020.ASDDomains
