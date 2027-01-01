import KnotHolonomy.ContractRevision20261030.ActualRegularLogLocalMatrices
import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalTensorJet

/-!
SOURCE_ONLY: no elaboration, native execution or axiom inspection.

The existing PASS original full-positive Regular profile supplies its literal tail value
log(phi(T_c q)) = log(phi(q)) - delta(side)*c. Differentiating this actual
neighborhood identity transports the SAME logarithmic covector, so the
logarithmic lower operator on a fixed normal cover is independent of c.
No invariance of the chosen atlas is assumed. The transported tensor is
the existing physical pullback with its actual tangent and fiber maps.

The last equality combines this edge with the already proved reference
and Levi--Civita pullback identity. It is for actual smooth core tensors,
not an assertion that an unknown completed value has a high jet. The
physical trace/self-dual output dictionary and the passage of the pair
weak equation to translated test functions remain separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedNormalLog
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeEndTranslationSlabs NativeEndParameterMetricTranslation
open NativeTranslatedCoverGradient NativeRiemannianParameterGram NativeCovariantCalculus
open NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261021.RegularWeightLogJetBounds
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalTensorJet ActualNormalPhysicalFourRowDictionary
open ActualNormalCoulombCoefficients
open KnotHolonomy.ContractRevision20261030.ActualRegularLogLocalMatrices

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hphi in
/-- This is the value shift of the actual admitted weight, rather than
an invariance assertion for the profile or for an arbitrary atlas. -/
theorem actualRegularLog_physical_translation
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) :
    Real.log (S.weight (nativePhysicalEndTranslation S.completion side anchor c hc q)) =
      Real.log (S.weight q) - delta side*c := by
  simpa only [actualEndLogRate,if_pos trivial,neg_mul,sub_eq_add_neg] using
    actualRegularWeight_log_physicalTranslation S hphi side anchor c hc q ⟨hq,ht⟩

include hphi in
private theorem actualRegularLog_physical_translation_germ
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) :
    ((fun r => Real.log (S.weight r)) ∘
        nativePhysicalEndTranslation S.completion side anchor c hc) =ᶠ[𝓝 q]
      (fun r => Real.log (S.weight r) - delta side*c) := by
  have htq : 1 < actualComplementTime S.completion q := ht
  have htime : ∀ᶠ r in 𝓝 q, 1 < actualComplementTime S.completion r :=
    (actualComplementTime_continuous S.completion).continuousAt.eventually
      (isOpen_Ioi.mem_nhds htq)
  have hEndNeighborhood : {r : ASDGeometry.Complement S.completion |
      r.val ∈ actualEndOpen S.completion side} ∈ 𝓝 q :=
    ((actualEndOpen S.completion side).isOpen.preimage continuous_subtype_val).mem_nhds hq
  filter_upwards [hEndNeighborhood,htime]
    with r hr hrt
  exact actualRegularLog_physical_translation S hphi side anchor c hc r hr hrt

include hphi in
/-- The derivative is transported by the derivative of the actual
physical translation. The scalar constant disappears only after the
literal Regular value identity has been established on a neighborhood. -/
theorem actualRegularLog_physical_translation_derivative
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) (X : TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    mvfderiv (𝓡 4) (fun r => Real.log (S.weight r))
        (nativePhysicalEndTranslation S.completion side anchor c hc q)
        (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc) q X) =
      mvfderiv (𝓡 4) (fun r => Real.log (S.weight r)) q X := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := nativePhysicalEndTranslation S.completion side anchor c hc
  let ell : ASDGeometry.Complement S.completion → ℝ := fun r => Real.log (S.weight r)
  have hf := (nativePhysicalEndTranslation_contMDiffAt S.completion
    side anchor c hc q hq).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) ell q :=
    (actualRegularWeight_log_contMDiff S hphi).contMDiffAt.mdifferentiableAt (by simp)
  have hlf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) ell (f q) :=
    (actualRegularWeight_log_contMDiff S hphi).contMDiffAt.mdifferentiableAt (by simp)
  have he : ell ∘ f =ᶠ[𝓝 q] (fun r => ell r - delta side*c) :=
    actualRegularLog_physical_translation_germ S hphi side anchor c hc q hq ht
  have hd : mvfderiv (𝓡 4) (ell ∘ f) q =
      mvfderiv (𝓡 4) (fun r => ell r - delta side*c) q := by
    unfold mvfderiv
    rw [he.mfderiv_eq]
    ext v
    rfl
  have hconst : mvfderiv (𝓡 4) (fun r => ell r - delta side*c) q =
      mvfderiv (𝓡 4) ell q := by
    change mvfderiv (𝓡 4) (ell - (fun _ => delta side*c)) q = _
    rw [mvfderiv_sub hl mdifferentiableAt_const,mvfderiv_const,sub_zero]
  rw [hconst,mvfderiv_comp q hlf hf] at hd
  exact congrArg (fun L => L X) hd

/-- On the fixed baseline normal cover the log covector is precisely
the existing full-cover smooth extension, independent of the shift. -/
theorem actualRegularLog_translatedCover_derivative
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q0 : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    mvfderiv (𝓡 4) (fun r => Real.log (S.weight r))
        (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
        (actualParameterTangent S.completion
          (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val v) =
      fderiv ℝ (actualRegularLocalCoverLog S hphi s) z.val v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualRegularLocalCoverLog_fderiv S hphi s z v,
    actualTranslatedNormal_parameterTangent S side anchor c hc q0 s z hend v,
    nativeTranslatedCoverBase_apply S side anchor c hc q0 s z]
  exact actualRegularLog_physical_translation_derivative S hphi side anchor c hc
    (coverPoint nu (S.atlas.charts s).chart z) hend ht
    (coverTangent nu (S.atlas.charts s).chart z v)

/-- Arbitrary original one-form values are allowed here: the logarithm
acts on the value and never asks for a derivative of the rough tensor. -/
theorem actualRegularLog_translatedTensor_slot
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q0 : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (b : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v w : Model 4) :
    actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeLogTensor S.bundle S.weight b) z.val ![v,w] =
      fderiv ℝ (actualRegularLocalCoverLog S hphi s) z.val v •
        actualTranslatedNormalTensor S side anchor c hc q0 s b z.val (fun _ => w) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let q := nativeTranslatedCoverBase S side anchor c hc q0 s z.val
  let A := actualParameterTangent S.completion
    (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val
  let I := actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
  have htwo : (fun i : Fin 2 => A (![v,w] i)) = ![A v,A w] := by
    funext i
    fin_cases i <;> rfl
  have hone : (fun _ : Fin 1 => A w) = ![A w] := by
    funext i
    fin_cases i
    rfl
  change I (nativeLogTensor S.bundle S.weight b q (fun i => A (![v,w] i))) =
    fderiv ℝ (actualRegularLocalCoverLog S hphi s) z.val v • I (b q (fun _ => A w))
  rw [htwo,hone,nativeLogTensor_apply,map_smul,
    actualRegularLog_translatedCover_derivative S hphi side anchor c hc q0 s z hend ht v]

/-- The actual translated log tensor has the SAME fixed smooth lower
row operator. The scalar minus sign and self-dual row convention here
are exactly the original normal four-row convention. -/
theorem actualRegularLog_translatedNormalRows
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q0 : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (z0 : Model 4) (b : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (r : Fin 4) :
    actualCoulombTargetSign r • normalFourJetReadout S s z0 z.val
        (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s
          (nativeLogTensor S.bundle S.weight b) z.val
          ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j]) r =
      actualNormalLogRowOperator S hphi s z0 r z.val
        (actualTranslatedNormalTensor S side anchor c hc q0 s b z.val) := by
  rw [actualNormalLogRowOperator_apply]
  simp only [actualRegularLog_translatedTensor_slot S hphi side anchor c hc q0 s b z hend ht]

/-- Reference, LC and logarithm combine on the SAME actual tensor.
Only the original core's smoothness is used; this theorem supplies no
high regularity premise for a completed low pair. -/
theorem actualRegularTranslatedNormal_covariant_log
    (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q0 : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (b : CovariantTensor S.bundle 1)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hb : SmoothTensor AdjointModel b) (v w : Model 4),
      actualTranslatedNormalTensor S side anchor c hc q0 s
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb +
            nativeLogTensor S.bundle S.weight b) z.val ![v,w] =
        actualReferenceCoverCovariantTensor S hS s
          (actualTranslatedNormalTensor S side anchor c hc q0 s b) z.val ![v,w] +
        fderiv ℝ (actualRegularLocalCoverLog S hphi s) z.val v •
          actualTranslatedNormalTensor S side anchor c hc q0 s b z.val (fun _ => w) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hb v w
  have hadd : actualTranslatedNormalTensor S side anchor c hc q0 s
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb +
        nativeLogTensor S.bundle S.weight b) z.val ![v,w] =
      actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val b hb) z.val ![v,w] +
      actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeLogTensor S.bundle S.weight b) z.val ![v,w] := by
    change actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val (_ + _) = _
    exact map_add _ _ _
  rw [hadd,← actualTranslatedNormalTensor_covariant_eq S hS side anchor c hc q0 s b z hend ht hb,
    actualRegularLog_translatedTensor_slot S hphi side anchor c hc q0 s b z hend ht v w]

#print axioms actualRegularLog_physical_translation
#print axioms actualRegularLog_physical_translation_derivative
#print axioms actualRegularLog_translatedCover_derivative
#print axioms actualRegularLog_translatedTensor_slot
#print axioms actualRegularLog_translatedNormalRows
#print axioms actualRegularTranslatedNormal_covariant_log

end KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedNormalLog
end
