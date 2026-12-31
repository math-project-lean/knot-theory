import KnotHolonomy.ProofExecution20261113.OriginalASDWeightHasGlobalNormalizedPhysicalCovariantJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 33--250; declarations and proofs below are unchanged. -/
noncomputable section
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open private scalar_jet_step jet_evaluation_mdifferentiable scalar_jets_pullback
  uniform_scalar_body_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds

namespace Pro002V004.OriginalEndActualScalarJetBounds
universe u

section RealJets
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]

theorem same_original_real_scalar_jet_zero_order
    (g : SmoothMetric (n := 4) M) (phi : M → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (q : M) (v : Fin (CovariantSobolev.tensorRank 0 0) → TangentSpace (𝓡 4) q) :
    originalRealScalarJet g phi hphi 0 q v = phi q := by
  rfl

/-- Additivity is proved for the literal physical scalar jets by their
covariant recursion, with smooth vector fields having the prescribed values. -/
theorem same_original_real_scalar_jets_add
    (g : SmoothMetric (n := 4) M) (phi psi : M → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (hpsi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi)
    (hSum : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => phi q + psi q))
    (k : ℕ) (q : M)
    (v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q) :
    originalRealScalarJet g (fun q => phi q + psi q) hSum k q v =
      originalRealScalarJet g phi hphi k q v + originalRealScalarJet g psi hpsi k q v := by
  classical
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    choose X hX hXq using fun i => original_global_smooth_vector_field_with_value q (v i)
    have hv : (fun i => X i q) = v := funext hXq
    rw [← hv,scalar_jet_step g (fun q => phi q + psi q) hSum k q X
      (fun i => (hX i).contMDiffAt),scalar_jet_step g phi hphi k q X
      (fun i => (hX i).contMDiffAt),scalar_jet_step g psi hpsi k q X
      (fun i => (hX i).contMDiffAt)]
    dsimp only
    have hEval :
        (fun y => originalRealScalarJet g (fun q => phi q + psi q) hSum k y
          (fun i => X i.succ y)) =
        (fun y => originalRealScalarJet g phi hphi k y (fun i => X i.succ y)) +
          (fun y => originalRealScalarJet g psi hpsi k y (fun i => X i.succ y)) := by
      funext y
      exact ih y (fun i => X i.succ y)
    rw [hEval,mvfderiv_add
      (jet_evaluation_mdifferentiable g phi hphi k (fun i => X i.succ)
        (fun i => hX i.succ) q)
      (jet_evaluation_mdifferentiable g psi hpsi k (fun i => X i.succ)
        (fun i => hX i.succ) q)]
    simp only [ContinuousLinearMap.add_apply,ih,Finset.sum_add_distrib]
    ring

/-- A constant has zero positive-order original scalar jets, for the same
metric connection and the same literal scalar-jet recursion. -/
theorem same_original_real_scalar_positive_jets_of_constant
    (g : SmoothMetric (n := 4) M) (c : ℝ)
    (hc : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun _ : M => c))
    (k : ℕ) (q : M)
    (v : Fin (CovariantSobolev.tensorRank 0 (k+1)) → TangentSpace (𝓡 4) q) :
    originalRealScalarJet g (fun _ : M => c) hc (k+1) q v = 0 := by
  classical
  induction k generalizing q with
  | zero =>
    choose X hX hXq using fun i => original_global_smooth_vector_field_with_value q (v i)
    have hv : (fun i => X i q) = v := funext hXq
    rw [← hv,scalar_jet_step g (fun _ : M => c) hc 0 q X
      (fun i => (hX i).contMDiffAt)]
    simp [same_original_real_scalar_jet_zero_order,mvfderiv_const]
  | succ k ih =>
    choose X hX hXq using fun i => original_global_smooth_vector_field_with_value q (v i)
    have hv : (fun i => X i q) = v := funext hXq
    rw [← hv,scalar_jet_step g (fun _ : M => c) hc (k+1) q X
      (fun i => (hX i).contMDiffAt)]
    dsimp only
    have hEval :
        (fun y => originalRealScalarJet g (fun _ : M => c) hc (k+1) y
          (fun i => X i.succ y)) = (fun _ : M => 0) := by
      funext y
      exact ih y (fun i => X i.succ y)
    rw [hEval,mvfderiv_const (I := 𝓡 4) (x := q) (0 : ℝ)]
    simp only [ContinuousLinearMap.zero_apply,ih,Finset.sum_const_zero,sub_zero]

theorem same_original_real_scalar_positive_jets_ignore_added_constant
    (g : SmoothMetric (n := 4) M) (phi : M → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (c : ℝ)
    (hSum : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => phi q + c))
    (k : ℕ) (q : M)
    (v : Fin (CovariantSobolev.tensorRank 0 (k+1)) → TangentSpace (𝓡 4) q) :
    originalRealScalarJet g (fun q => phi q + c) hSum (k+1) q v =
      originalRealScalarJet g phi hphi (k+1) q v := by
  rw [same_original_real_scalar_jets_add g phi (fun _ => c) hphi contMDiff_const hSum,
    same_original_real_scalar_positive_jets_of_constant g c contMDiff_const,add_zero]

/-- Locality is the identity-map case of the same physical scalar-jet
pullback theorem. In particular no preferred-frame smoothness is needed. -/
theorem same_original_real_scalar_jets_agree_on_open_set
    (g : SmoothMetric (n := 4) M) (phi psi : M → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (hpsi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi)
    (O : Set M) (hO : IsOpen O) (hEq : EqOn phi psi O)
    (k : ℕ) (q : M) (hq : q ∈ O)
    (v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q) :
    originalRealScalarJet g phi hphi k q v = originalRealScalarJet g psi hpsi k q v := by
  have h := scalar_jets_pullback g g (id : M → M) O hO
    (fun q _ => contMDiffAt_id)
    (by intro q _; exact ⟨ContinuousLinearEquiv.refl ℝ _,by simp⟩)
    (by intro q _ v w; simp)
    psi hpsi phi hphi hEq k q hq v
  simpa using h

theorem same_original_real_scalar_jets_vanish_off_closed_support
    (g : SmoothMetric (n := 4) M) (phi : M → ℝ)
    (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi)
    (A : Set M) (hA : IsClosed A) (hZero : ∀ q, q ∉ A → phi q = 0)
    (k : ℕ) (q : M) (hq : q ∉ A)
    (v : Fin (CovariantSobolev.tensorRank 0 k) → TangentSpace (𝓡 4) q) :
    originalRealScalarJet g phi hphi k q v = 0 := by
  rw [same_original_real_scalar_jets_agree_on_open_set g phi (fun _ => 0)
    hphi contMDiff_const Aᶜ hA.isOpen_compl (fun q hq => hZero q hq) k q hq v]
  cases k with
  | zero => rfl
  | succ k => exact same_original_real_scalar_positive_jets_of_constant g 0 contMDiff_const k q v

end RealJets

/-- The actual smooth positive atlas lift of `1 + phi` bounds every physical
scalar jet on each original completed compact body. The cutoff itself may
vanish, and its support may meet the deleted axis. -/
theorem same_bounded_nonnegative_actual_atlas_scalar_has_all_body_jet_bounds
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (phi : P → ℝ) (hphi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ phi),
      (∀ q, 0 ≤ phi q ∧ phi q ≤ 1) →
      (∀ s : Completion.Surface disk,
        let chart := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G nu chart
        ∃ F : Model 4 → ℝ, ContDiffOn ℝ ∞ F U ∧
          (∀ z : ASDAdjoint.OffAxisSource nu chart,
            F z.val = phi (ASDAdjoint.coverPoint nu chart z)) ∧
          ∀ z ∈ U, 0 ≤ F z) →
      ∀ (height : ℝ) (j : ℕ), ∃ D : ℝ, 0 < D ∧
        ∀ (q : P), q.val ∈ originalCompletionCompactBody disk height →
        ∀ v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q,
          (∀ i, S.metricData.metric.tensor q (v i) (v i) ≤ 1) →
          ‖originalRealScalarJet S.metricData.metric phi hphi j q v‖ ≤ D := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro phi hphi hRange hLift height j
  let positive := fun q => phi q + 1
  have hPositive : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ positive := hphi.add contMDiff_const
  have hPos (q : P) : 0 < positive q := by dsimp [positive]; linarith [(hRange q).1]
  have hPositiveLift : ∀ s : Completion.Surface disk,
      ∃ F : Model 4 → ℝ,
        ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G nu (S.atlas.charts s).chart) ∧
        (∀ z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
          F z.val = positive (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) ∧
        ∀ z ∈ ASDGeometry.uniformizingSource G nu (S.atlas.charts s).chart, 0 < F z := by
    intro s
    obtain ⟨F,hF,hFRead,hFNonneg⟩ := hLift s
    refine ⟨fun z => F z + 1,hF.add contDiffOn_const,?_,?_⟩
    · intro z
      change F z.val + 1 = phi _ + 1
      rw [hFRead z]
    · intro z hz
      linarith [hFNonneg z hz]
  obtain ⟨D,hD,hBound⟩ := uniform_scalar_body_bound S hGeom positive hPositive hPos
    hPositiveLift height j
  refine ⟨1 + 2 * D,by positivity,?_⟩
  intro q hq v hv
  cases j with
  | zero =>
    rw [same_original_real_scalar_jet_zero_order,Real.norm_of_nonneg (hRange q).1]
    linarith [(hRange q).2]
  | succ j =>
    have hNormalized := hBound q hq v hv
    have hRead := same_original_real_scalar_positive_jets_ignore_added_constant
      S.metricData.metric phi hphi 1 hPositive j q v
    have hP : ‖positive q‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (hPos q).le]
      dsimp [positive]
      linarith [(hRange q).2]
    have hRecover : originalRealScalarJet S.metricData.metric phi hphi (j+1) q v =
        positive q * ((positive q)⁻¹ *
          originalRealScalarJet S.metricData.metric positive hPositive (j+1) q v) := by
      rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt (hPos q)),one_mul]
      exact hRead.symm
    rw [hRecover,norm_mul]
    exact (mul_le_mul hP hNormalized (norm_nonneg _) (by norm_num)).trans (by linarith)

end Pro002V004.OriginalEndActualScalarJetBounds
end

