import P015SameWitness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41MetricTransport
open GG02

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
  (T : ∀ q : N, TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)

/-- Pointwise speed transport uses only smoothness at the actual path point. -/
theorem ambientSpeed_map_at (f : M → N) (α : ℝ → M) (t : ℝ)
    (hf : MDifferentiableAt I J f (α t))
    (hα : MDifferentiableAt 𝓘(ℝ,ℝ) I α t)
    (hmetric : ∀ u v : TangentSpace I (α t),
      T (f (α t)) (mfderiv I J f (α t) u) (mfderiv I J f (α t) v) = G (α t) u v) :
    ambientSpeed J T (f ∘ α) t = ambientSpeed I G α t := by
  change Real.sqrt (T (f (α t))
      (mfderiv 𝓘(ℝ,ℝ) J (f ∘ α) t 1) (mfderiv 𝓘(ℝ,ℝ) J (f ∘ α) t 1)) =
    Real.sqrt (G (α t) (mfderiv 𝓘(ℝ,ℝ) I α t 1) (mfderiv 𝓘(ℝ,ℝ) I α t 1))
  have hD := mfderiv_comp_apply t hf hα (1:ℝ)
  have hc := congrArg₂ (fun u v : TangentSpace J (f (α t)) => T (f (α t)) u v) hD hD
  exact congrArg Real.sqrt (hc.trans (hmetric _ _))

/-- Every original finite joined path transports at exactly the same real cost.
Only the points inside its actual open domain require a smooth isometry. -/
theorem ambientPathLength_map_on (f : M → N) {U : Set M} {V : Set N}
    (hf : ∀ q ∈ U, ContMDiffAt I J ∞ f q)
    (hmetric : ∀ q ∈ U, ∀ u v : TangentSpace I q,
      T (f q) (mfderiv I J f q u) (mfderiv I J f q v) = G q u v)
    (hmap : MapsTo f U V) {a b : M} {l : ℝ}
    (h : ambientPathLength I G U a b l) : ambientPathLength J T V (f a) (f b) l := by
  induction h with
  | leg α hα hU =>
    have hcomp : ∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ,ℝ) J 1 (f ∘ α) t := by
      intro t ht
      exact ((hf (α t) (hU ht)).of_le (by simp)).comp t (hα t ht)
    have hcost : (∫ t in (0:ℝ)..1, ambientSpeed J T (f ∘ α) t) =
        ∫ t in (0:ℝ)..1, ambientSpeed I G α t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      exact ambientSpeed_map_at I J G T f α t
        ((hf (α t) (hU ht')).mdifferentiableAt (by simp))
        ((hα t ht').mdifferentiableAt (by simp)) (hmetric (α t) (hU ht'))
    rw [← hcost]
    exact ambientPathLength.leg (f ∘ α) hcomp (hmap.comp hU)
  | join h₁ h₂ ih₁ ih₂ => exact ambientPathLength.join ih₁ ih₂

/-- The infimum comparison includes the case where no admissible path exists. -/
theorem ambientIntrinsic_map_le (f : M → N) {U : Set M} {V : Set N}
    (hf : ∀ q ∈ U, ContMDiffAt I J ∞ f q)
    (hmetric : ∀ q ∈ U, ∀ u v : TangentSpace I q,
      T (f q) (mfderiv I J f q u) (mfderiv I J f q v) = G q u v)
    (hmap : MapsTo f U V) (a b : M) :
    ambientIntrinsic J T V (f a) (f b) ≤ ambientIntrinsic I G U a b := by
  unfold ambientIntrinsic
  refine le_iInf fun l => ?_
  exact iInf_le_of_le ⟨l.val,ambientPathLength_map_on I J G T f hf hmetric hmap l.property⟩ le_rfl

#print axioms ambientPathLength_map_on
#print axioms ambientIntrinsic_map_le

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41MetricTransport
