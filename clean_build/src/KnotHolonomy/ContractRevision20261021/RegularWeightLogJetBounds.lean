import KnotHolonomy.ContractRevision20261021.AmbientScalarCompactBounds
import KnotHolonomy.ContractRevision20261021.RegularWeightEndTranslation
import KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeJetShift
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeConjugation
import KnotHolonomy.ContractRevision20261020.NativeEndTranslationSlabs

/-!
SOURCE ONLY.  For each GIVEN original E20 positive-full-source regular
weight, construct log(phi) from that SAME phi and the SAME full-source
positive witness.  Its positive-order actual native scalar jets are
bounded on the entire original complement.

The tail argument uses the actual local metric isometry and
log(phi(T_c q)) = log(phi(q)) + rate*c.  An added constant has zero
positive-order native jets.  No new regularity or derivative bound is
placed in Raw, and no initial regular weight is manufactured here.

The logarithmic one-form is the actual native derivative of that SAME
log(phi).  Its j-th jet is the SAME scalar (j+1)-st jet by the existing
dependent-rank iteration identity.  These bounds are per given profile;
no common bound for all interior profiles is asserted.

This is a coefficient supplier candidate, not an actual tensor-product
Sobolev bound, target admission, operator Realizes theorem, completed
conjugacy, Fredholm/index statement, or full contract proof.  It does not
depend on a smooth extension of the attached time across t=1.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.RegularWeightLogJetBounds
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeEndTranslationSlabs PositiveWeightSupply
open ScalarNativeJets ScalarJetAlgebra ScalarJetNormNaturality
open AmbientScalarCompactBounds RegularWeightEndTranslation ActualEndLocalIsometry

section ScalarConstant
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SecondCountableTopology M]
  (g : SmoothMetric (n := 4) M)

private theorem scalarTensor_add_const (f : M → ℝ) (c : ℝ) :
    scalarTensor (n := 4) (fun q => f q+c) =
      fun q => scalarTensor (n := 4) f q + scalarTensor (n := 4) (fun _ => c) q := by
  funext q
  ext v
  simp only [scalarTensor_apply,ContinuousMultilinearMap.add_apply]

/-- All native LC corrections are preserved by the genuine scalar jet
additivity theorem; the added constant contributes no positive-order jet. -/
theorem scalarJet_add_const_succ (f : M → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (c : ℝ) (j : ℕ) (q : M) :
    (scalarJet g (fun x => f x+c) (hf.add contMDiff_const) (j+1)).val q =
      (scalarJet g f hf (j+1)).val q := by
  ext v
  rw [scalarJet_apply_eq_jetAt,scalarJet_apply_eq_jetAt,scalarTensor_add_const]
  rw [jetAt_add_of_smoothTensor ℝ g scalarConnection scalarConnection_contMDiff
    (scalarTensor f) (scalarTensor (fun _ => c))
    (scalarTensor_smooth f hf) (scalarTensor_smooth (fun _ => c) contMDiff_const)]
  have hz : jetAt ℝ g scalarConnection (scalarTensor (fun _ => c)) (j+1) q v = 0 := by
    rw [← scalarJet_apply_eq_jetAt g (fun _ => c) contMDiff_const (j+1) q v,
      scalarJet_const_succ_zero]
    rfl
  rw [hz,add_zero]

theorem scalarJetNorm_add_const_succ (f : M → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (c : ℝ) (j : ℕ) (q : M) :
    scalarJetNorm g (fun x => f x+c) (hf.add contMDiff_const) (j+1) q =
      scalarJetNorm g f hf (j+1) q := by
  have he : (scalarJet g (fun x => f x+c) (hf.add contMDiff_const) (j+1)).val =
      (scalarJet g f hf (j+1)).val :=
    funext (scalarJet_add_const_succ g f hf c j)
  unfold scalarJetNorm
  rw [he]

end ScalarConstant

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)

include hphi

/-- Ordinary smoothness of the SAME positive phi after applying log. -/
theorem actualRegularWeight_log_contMDiff :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => Real.log (phi q)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro q
  exact (Real.contDiffAt_log.mpr ((hphi.1.2.1 q).1.ne')).comp_contMDiffAt (hphi.1.1 q)

/-- The full-source lift is literally log f for the SAME positive witness
already contained in hphi.  It is not required to be positive itself. -/
theorem actualRegularWeight_log_orbifoldScalar :
    KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldScalar S.bundle S.atlas
      (fun q => Real.log (phi q)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  intro s
  obtain ⟨f,hf,hmatch,hdeck,hpositive⟩ := hphi.2 s
  refine ⟨fun z => Real.log (f z),hf.log (fun z hz => (hpositive z hz).ne'),?_,?_⟩
  · intro z
    exact congrArg Real.log (hmatch z)
  · intro k z hz
    exact congrArg Real.log (hdeck k z hz)

/-- The original t>1 end formula becomes an additive constant under the
SAME actual outward translation. No derivative assertion is assumed. -/
theorem actualRegularWeight_log_physicalTranslation
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ actualPhysicalEndTail S.completion side) :
    Real.log (phi (nativePhysicalEndTranslation S.completion side anchor c hc q)) =
      Real.log (phi q) + actualEndLogRate reducible delta side * c := by
  rw [actualRegularWeight_physicalTranslation S.bundle S.atlas hphi side anchor c hc q hq,
    Real.log_mul (Real.exp_ne_zero _) ((hphi.1.2.1 q).1.ne'),Real.log_exp]
  exact add_comm _ _

variable (hS : S.GeometryConditions)

include hS in
/-- Every positive-order log-jet norm is unchanged along the actual tail.
Only pointwise intrinsic norms are used; no old vector Lp transfer occurs. -/
theorem actualRegularWeight_logJetNorm_physicalTranslation
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (j : ℕ) (q : ASDGeometry.Complement S.completion)
    (hq : q ∈ actualPhysicalEndTail S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    scalarJetNorm S.metricData.metric (fun x => Real.log (phi x))
      (actualRegularWeight_log_contMDiff S hphi) (j+1)
      (nativePhysicalEndTranslation S.completion side anchor c hc q) =
    scalarJetNorm S.metricData.metric (fun x => Real.log (phi x))
      (actualRegularWeight_log_contMDiff S hphi) (j+1) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := fun x => Real.log (phi x)
  let a := actualEndLogRate reducible delta side * c
  have hf := actualRegularWeight_log_contMDiff S hphi
  have h := scalarJetNorm_pullback S.metricData.metric S.metricData.metric
    (nativePhysicalEndTranslation S.completion side anchor c hc)
    (actualPhysicalEndTail S.completion side)
    (actualPhysicalEndTail_isOpen S.completion side)
    (actualPhysicalEndTranslation_tail_contMDiffOn S.completion side anchor c hc)
    (fun x hx => actualPhysicalEndTranslation_isInvertible
      S.completion nu S.metricData hS.metric side anchor c hc x hx)
    (fun x hx => actualPhysicalEndTranslation_metric
      S.completion nu S.metricData hS.metric side anchor c hc x hx)
    (fun x => f x+a) f (hf.add contMDiff_const) hf
    (fun x hx => (actualRegularWeight_log_physicalTranslation
      S hphi side anchor c hc x hx).symm) (j+1) q hq
  rw [scalarJetNorm_add_const_succ] at h
  exact h.symm

include hS in
/-- Every finite positive-order derivative of log(phi) has a global bound
for this GIVEN phi, supplied on the ambient compact middle and exact tails. -/
theorem actualRegularWeight_log_allPositiveOrders_bound (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ASDGeometry.Complement S.completion,
      scalarJetNorm S.metricData.metric (fun x => Real.log (phi x))
        (actualRegularWeight_log_contMDiff S hphi) (j+1) q ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let A : Set (Completion.Ambient d) := {p | actualAttachedTime d p ≤ 2}
  obtain ⟨B,hB,hbound⟩ := actualOrbifoldScalar_ambientCompact_allOrders_bound S hS
    (fun x => Real.log (phi x)) (actualRegularWeight_log_orbifoldScalar S hphi)
    A (nativeAttachedTime_sublevel_isCompact d 2)
    (actualRegularWeight_log_contMDiff S hphi) (j+1)
  refine ⟨B,hB,?_⟩
  intro q
  by_cases hq : actualAttachedTime d q.val ≤ 2
  · exact hbound q hq
  · have hqt : 2 < actualAttachedTime d q.val := lt_of_not_ge hq
    rcases nativeComplement_middle_or_exact_tail S.completion q with hm |
      ⟨side,p,ht,hp,heq⟩
    · linarith
    · let anchor : endSource (G := S.completion) side := ⟨p,hp⟩
      have hend : q.val ∈ actualEndOpen S.completion side :=
        ⟨p,(congrArg Subtype.val heq).symm⟩
      let c := actualAttachedTime d q.val-2
      have hc : 0 ≤ c := by dsimp [c]; linarith
      have hct : c < actualAttachedTime d q.val := by dsimp [c]; linarith
      obtain ⟨r,hr,htr,hmap⟩ := nativePhysicalEndTranslation_has_preimage
        S.completion side anchor c hc q hend hct
      have hrtime : actualAttachedTime d r.val = 2 := by dsimp [c] at htr; linarith
      have hrtail : r ∈ actualPhysicalEndTail S.completion side :=
        ⟨hr,by rw [hrtime]; norm_num⟩
      have hn := actualRegularWeight_logJetNorm_physicalTranslation S hphi hS
        side anchor c hc j r hrtail
      rw [hmap] at hn
      exact hn.trans_le (hbound r (by change actualAttachedTime d r.val ≤ 2; rw [hrtime]))

/-- The logarithmic covector is the actual first native scalar derivative
of SAME log(phi), with the literal trivial real-line connection. -/
def actualWeightLogCovector :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement S.completion) ℝ) 1 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact nativeCovariantTensor ℝ S.metricData.metric scalarConnection
    (scalarTensor (fun q => Real.log (phi q)))
    (scalarTensor_smooth _ (actualRegularWeight_log_contMDiff S hphi))

theorem actualWeightLogCovector_apply (q : ASDGeometry.Complement S.completion)
    (v : Fin 1 → TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualWeightLogCovector S hphi q v =
      mvfderiv (𝓡 4) (fun r => Real.log (phi r)) q (v 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  unfold actualWeightLogCovector
  rw [nativeCovariantTensor_eq_jetAt_one]
  simp [jetAt,iteratedCovariantJet,covariantStep,scalarTensor_apply,
    scalarConnection,KnotHolonomy.Dots.Development.GaugeGeometry.trivialNativeCovariantDerivative,
    FiberBundle.extend_apply_self]

/-- The SAME actual native logarithmic covector is the literal
inverse-weight derivative appearing in the original conjugated operator.
The identity uses the existing admitted positive phi, without choosing
another profile or changing the sign of its correction. -/
theorem actualWeightLogCovector_inverse_mul_mvfderiv
    (q : ASDGeometry.Complement S.completion)
    (v : Fin 1 → TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualWeightLogCovector S hphi q v =
      (phi q)⁻¹ * mvfderiv (𝓡 4) phi q (v 0) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualWeightLogCovector_apply S hphi q v]
  exact regularEndRescaling_logarithmicDerivative S.bundle S.atlas hphi q (v 0)

/-- The dependent-rank identity transports the SAME actual tensor family,
then evaluates the NEW Borel coefficient norm. There is no eLp norm transfer. -/
theorem actualWeightLogCovector_jet_norm (j : ℕ)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ℝ S.metricData.metric scalarConnection scalarBasis (fun _ => 1)
      (actualWeightLogCovector S hphi) j q‖ =
      scalarJetNorm S.metricData.metric (fun x => Real.log (phi x))
        (actualRegularWeight_log_contMDiff S hphi) (j+1) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := fun x => Real.log (phi x)
  have hf := actualRegularWeight_log_contMDiff S hphi
  have h := congrArg
    (fun T : NativeSmoothTensorRanks (n := 4) ℝ
      (V := Bundle.Trivial (ASDGeometry.Complement S.completion) ℝ) =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        ℝ S.metricData.metric scalarBasis (fun _ => 1) T.2.val q‖)
    (nativeSmoothTensorJet_shift_rank ℝ scalarBasis S.metricData.metric scalarConnection
      scalarConnection_contMDiff (scalarTensor f) (scalarTensor_smooth f hf) j)
  change ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ℝ S.metricData.metric scalarBasis (fun _ => 1)
      (nativeSmoothTensorJet ℝ scalarBasis S.metricData.metric scalarConnection
        scalarConnection_contMDiff (actualWeightLogCovector S hphi)
        (nativeCovariantTensor_smooth ℝ scalarBasis S.metricData.metric scalarConnection
          scalarConnection_contMDiff (scalarTensor f) (scalarTensor_smooth f hf)) j).val q‖ =
    scalarJetNorm S.metricData.metric f hf (j+1) q at h
  rw [KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq] at h
  exact h

include hS in
/-- Actual all-order bounded coefficients for lambda=d(log(phi)), with a
single finite bound up to the requested order and no extra input condition. -/
theorem actualRegularWeight_logCovector_finiteOrder_uniform_bound (k : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ k, ∀ q : ASDGeometry.Complement S.completion,
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ℝ S.metricData.metric scalarConnection scalarBasis (fun _ => 1)
        (actualWeightLogCovector S hphi) j q‖ ≤ B := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  classical
  choose C hC hbound using (fun j => actualRegularWeight_log_allPositiveOrders_bound S hphi hS j)
  refine ⟨∑ j ∈ Finset.range (k+1), C j,
    Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro j hj q
  rw [actualWeightLogCovector_jet_norm S hphi j q]
  exact (hbound j q).trans (Finset.single_le_sum (fun i _ => hC i)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)))

#print axioms scalarJet_add_const_succ
#print axioms scalarJetNorm_add_const_succ
#print axioms actualRegularWeight_log_contMDiff
#print axioms actualRegularWeight_log_orbifoldScalar
#print axioms actualRegularWeight_log_physicalTranslation
#print axioms actualRegularWeight_logJetNorm_physicalTranslation
#print axioms actualRegularWeight_log_allPositiveOrders_bound
#print axioms actualWeightLogCovector_apply
#print axioms actualWeightLogCovector_inverse_mul_mvfderiv
#print axioms actualWeightLogCovector_jet_norm
#print axioms actualRegularWeight_logCovector_finiteOrder_uniform_bound
end KnotHolonomy.ContractRevision20261021.RegularWeightLogJetBounds
