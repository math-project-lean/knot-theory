import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14BackwardFour

/- Actual original B binding of the fixed-interval smooth endpoint. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance stageLawsFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance stageLawsFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance stageLawsFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance stageLawsFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

set_option maxHeartbeats 300000 in
theorem uniformCanonicalStage_ODE (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)
    {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ)
    (k : Fin 4) (Q : ActualModelEnd) (t : ℝ) (ht : t ∈ Ioo (-2*δ) (2*δ)) :
    HasDerivAt (fun u => endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,u),Q))
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp
        (endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,t),Q))) t := by
  have hb := coordinateVertex_dist_le z a k.val hδ.le (fun i => (fixedClockBox_abs_lt ha i).le)
  have hb2 : dist (coordinateVertex z a k.val) z ≤ 2*δ*nativeClockSize := by
    nlinarith [mul_nonneg hδ.le nativeClockSize_pos.le]
  have hd := (uniformEndpoint_ODE S hS p z M hr hδ hgeo hPic hVol k (hK k).1 (hK k).2
    (coordinateVertex z a k.val) hb2 t ht).2.1
  let L : ActualModelEnd →L[ℝ] ActualModelEnd :=
    (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip Q
  have hd' := L.hasFDerivAt.comp_hasDerivAt t hd
  exact hd'

#print axioms uniformCanonicalStage_ODE

set_option maxHeartbeats 300000 in
theorem uniformCanonicalStage_source (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)
    {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ)
    (k : Fin 4) (t : ℝ) (ht : t ∈ Icc (-2*δ) (2*δ)) :
    coordinatePath (coordinateVertex z a k.val) k t ∈
      ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart := by
  have hb := coordinateVertex_dist_le z a k.val hδ.le (fun i => (fixedClockBox_abs_lt ha i).le)
  have hb2 : dist (coordinateVertex z a k.val) z ≤ 2*δ*nativeClockSize := by
    nlinarith [mul_nonneg hδ.le nativeClockSize_pos.le]
  have hmem : (coordinateVertex z a k.val,t) ∈ coordinateParameterDomain S p k :=
    (hK k).1 (uniformStage_parameter_compact z (coordinateVertex z a k.val) hr hδ hgeo hb2
      (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩))
  simpa only [coordinateParameterDomain,Set.mem_preimage] using hmem

#print axioms uniformCanonicalStage_source

set_option maxHeartbeats 300000 in
theorem uniformCanonicalStage_unique (hS : S.GeometryConditions) (p : Completion.Surface d) (z : Model 4)
    {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {a : Fin 4 → ℝ} (ha : a ∈ fixedClockBox δ)
    (k : Fin 4) (Q : ActualModelEnd) (F : ℝ → ActualModelEnd)
    (hFc : ContinuousOn F (Icc (-δ) δ))
    (hF : ∀ t ∈ Ioo (-δ) δ, HasDerivAt F
      ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (F t)) t)
    (hF0 : F 0 = Q) :
    EqOn F (fun u => endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,u),Q)) (Icc (-δ) δ) := by
  let G : ℝ → ActualModelEnd := fun u => endpointWithInitialFrame S hS p k ((coordinateVertex z a k.val,u),Q)
  have hd (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      HasDerivAt G ((coordinateCoefficient S hS p k (coordinateVertex z a k.val,t)).comp (G t)) t :=
    uniformCanonicalStage_ODE S hS p z M hr hδ hgeo hPic hVol hK ha k Q t
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hGc : ContinuousOn G (Icc (-δ) δ) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hseg : ∀ t ∈ Icc (-δ) δ, (coordinateVertex z a k.val,t) ∈ coordinateParameterDomain S p k := by
    intro t ht
    have hs := uniformCanonicalStage_source S hS p z M hr hδ hgeo hPic hVol hK ha k t
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact hs
  have hG0 : G 0 = Q := endpointWithInitialFrame_zero S hS p k (coordinateVertex z a k.val) Q
  exact coordinateTransport_unique S hS p k (coordinateVertex z a k.val) hseg
    (t₀ := 0) ⟨by linarith,by linarith⟩ F G hFc hGc hF
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) (hF0.trans hG0.symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformCanonicalStage_ODE
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformCanonicalStage_source
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformCanonicalStage_unique
