import KnotHolonomy.ContractRevision20261021.ScalarNormalCoverJets
import KnotHolonomy.ContractRevision20261021.IntrinsicTensorPullbackBound

/-!
UNVERIFIED DRAFT. Actual finite-order scalar-jet bounds on compact FULL
normal covering sets, which may contain the singular axis. The same scalar
lift supplies its iterated derivatives and its inverse; the same original
cover differential and metric supply the pullback norm estimate.

The final theorem derives these bounds from the original regular-weight
condition for every admitted weight. No derivative boundedness is added to
Raw or to 03.06 Input. Ambient finite-cover gluing and exact product-end
bounds are separate obligations, so this module does not claim a global
multiplier theorem or the full 03.06 contract.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.ScalarNormalCoverBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverLeviCivita NativeNormalCoverMetricBounds
open NativeNormalCoverMetricRegularity NativeReferenceCoverEnergy
open ScalarNativeJets ScalarNormalCoverJets IntrinsicTensorPullbackBound

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS

/-- A full-cover compact bound controls the actual physical scalar jet
at every off-axis point in the same compact set, at every finite order. -/
theorem actualScalarCoverJet_compact_native_norm_bound
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (f : Model 4 → ℝ)
    (hf : ContDiffOn ℝ ∞ f
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (phi : ASDGeometry.Complement S.completion → ℝ)
      (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi),
      (∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        f z.val = phi (coverPoint nu (S.atlas.charts s).chart z)) →
      ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ P →
          scalarJetNorm S.metricData.metric phi hphi j
            (coverPoint nu (S.atlas.charts s).chart z) ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro phi hphi heq j
  obtain ⟨c,hc,hmetric⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) P hP
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn
    ((actualScalarCoverJet_contDiffOn S hS s f hf j).continuousOn.mono hsub)
  let D := ((4 : ℝ)^(tensorRank 0 j)+1) *
    (max 0 B * (1+c⁻¹)^(tensorRank 0 j))
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro z hz
  apply actualTensor_norm_bound_of_pullback ℝ S.metricData.metric scalarBasis
    (scalarJet S.metricData.metric phi hphi j).val
    (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    (LinearIsometryEquiv.refl ℝ ℝ) (actualScalarCoverJet S hS s f j z.val)
    (actualScalarCoverJet_eq S hS s q₀ f hf phi hphi heq j z)
    c hc ?_ (max 0 B) ?_
  · intro v
    change c * ‖v‖ ^ 2 ≤
      S.metricData.metric.tensor (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v)
        (coverTangent nu (S.atlas.charts s).chart z v)
    exact (hmetric z.val hz v).trans_eq (actualAtlasCover_metric S hS s z v v).symm
  · exact (hB z.val hz).trans (le_max_right 0 B)

/-- The original positive full-source extension of EACH regular weight
supplies all normalized scalar-jet bounds on compact normal-cover sets.
The expression phi^-1 nabla^j phi refers to the SAME actual scalar jet. -/
theorem actualRegularScalarJet_normalCover_bound
    (reducible : Bool → Prop) (delta : Bool → ℝ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      S.bundle S.atlas reducible delta phi)
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P →
        (phi (coverPoint nu (S.atlas.charts s).chart z))⁻¹ *
          scalarJetNorm S.metricData.metric phi hphi.1.1 j
            (coverPoint nu (S.atlas.charts s).chart z) ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro j
  obtain ⟨f,hf,hmatch,hdeck,hpos⟩ := hphi.2 s
  obtain ⟨D,hD,hbound⟩ := actualScalarCoverJet_compact_native_norm_bound S hS
    s q₀ P hP hsub f hf phi hphi.1.1 hmatch j
  have hi : ContinuousOn (fun z => (f z)⁻¹) P :=
    (hf.continuousOn.inv₀ (fun z hz => (hpos z hz).ne')).mono hsub
  obtain ⟨A,hA⟩ := hP.exists_bound_of_continuousOn hi
  refine ⟨max 0 A * D,mul_nonneg (le_max_left _ _) hD,?_⟩
  intro z hz
  have hinv : (phi (coverPoint nu (S.atlas.charts s).chart z))⁻¹ ≤ max 0 A := by
    rw [← hmatch z]
    exact (le_abs_self _).trans ((hA z.val hz).trans (le_max_right 0 A))
  exact mul_le_mul hinv (hbound z hz)
    (scalarJetNorm_nonneg S.metricData.metric phi hphi.1.1 j _)
    (le_max_left _ _)

/-- The same argument applies to the actual reciprocal and same-end ratio
once their positive full-cover lifts have been constructed. These geometric
scalar inputs need not satisfy the original weight upper bound phi ≤ 1. -/
theorem actualPositiveScalarJet_normalCover_bound
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (hfull : KnotHolonomy.ContractRevision20261020.ASDDomains.PositiveOrbifoldScalar
      S.bundle S.atlas phi)
    (s : Completion.Surface d) (q₀ : ASDGeometry.Complement S.completion)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∀ (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi) (j : ℕ),
      ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ P →
        (phi (coverPoint nu (S.atlas.charts s).chart z))⁻¹ *
          scalarJetNorm S.metricData.metric phi hphi j
            (coverPoint nu (S.atlas.charts s).chart z) ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro hphi j
  obtain ⟨f,hf,hmatch,hdeck,hpos⟩ := hfull s
  obtain ⟨D,hD,hbound⟩ := actualScalarCoverJet_compact_native_norm_bound S hS
    s q₀ P hP hsub f hf phi hphi hmatch j
  have hi : ContinuousOn (fun z => (f z)⁻¹) P :=
    (hf.continuousOn.inv₀ (fun z hz => (hpos z hz).ne')).mono hsub
  obtain ⟨A,hA⟩ := hP.exists_bound_of_continuousOn hi
  refine ⟨max 0 A * D,mul_nonneg (le_max_left _ _) hD,?_⟩
  intro z hz
  have hinv : (phi (coverPoint nu (S.atlas.charts s).chart z))⁻¹ ≤ max 0 A := by
    rw [← hmatch z]
    exact (le_abs_self _).trans ((hA z.val hz).trans (le_max_right 0 A))
  exact mul_le_mul hinv (hbound z hz)
    (scalarJetNorm_nonneg S.metricData.metric phi hphi j _) (le_max_left _ _)

#print axioms actualScalarCoverJet_compact_native_norm_bound
#print axioms actualRegularScalarJet_normalCover_bound
#print axioms actualPositiveScalarJet_normalCover_bound

end KnotHolonomy.ContractRevision20261021.ScalarNormalCoverBounds
