import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14NativeBox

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
local instance nativeLawsFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeLawsFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance nativeLawsFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeLawsFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem fixedNativeBox_center (z : Model 4) {δ : ℝ} (hδ : 0 < δ) : z ∈ fixedNativeBox z δ := by
  refine ⟨0,fixedClockBox_zero hδ,?_⟩
  change z + nativeClockCLE.symm 0 = z
  simp

theorem fixedNativeBox_convex (z : Model 4) (δ : ℝ) : Convex ℝ (fixedNativeBox z δ) := by
  intro x hx y hy u v hu hv huv
  rcases hx with ⟨a,ha,rfl⟩
  rcases hy with ⟨b,hb,rfl⟩
  refine ⟨u • a + v • b,(convex_ball (0 : Fin 4 → ℝ) δ) ha hb hu hv huv,?_⟩
  change z + nativeClockCLE.symm (u • a + v • b) =
    u • (z + nativeClockCLE.symm a) + v • (z + nativeClockCLE.symm b)
  rw [map_add,map_smul,map_smul,smul_add,smul_add]
  have hz : u • z + v • z = z := by rw [←add_smul,huv,one_smul]
  calc
    z + (u • nativeClockCLE.symm a + v • nativeClockCLE.symm b) =
        (u • z + v • z) + (u • nativeClockCLE.symm a + v • nativeClockCLE.symm b) := by rw [hz]
    _ = (u • z + u • nativeClockCLE.symm a) + (v • z + v • nativeClockCLE.symm b) := by abel

theorem fixedNativeBox_simplyConnected (z : Model 4) {δ : ℝ} (hδ : 0 < δ) :
    SimplyConnectedSpace (fixedNativeBox z δ) := by
  letI : ContractibleSpace (fixedNativeBox z δ) :=
    (fixedNativeBox_convex z δ).contractibleSpace ⟨z,fixedNativeBox_center z hδ⟩
  infer_instance

def nativeBackwardFourCoordinateFrame (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z x : Model 4) (Q : AdjointModel ≃L[ℝ] AdjointModel) : ActualModelEnd :=
  backwardFourCoordinateFrame S hS p z ((nativeClockHomeomorph z).symm x) Q

theorem uniformNativeBox_source (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ)) :
    fixedNativeBox z δ ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart := by
  rintro x ⟨a,ha,rfl⟩
  rw [←coordinateVertex_eq_nativeClockMap]
  have hb := coordinateVertex_dist_le z a 4 hδ.le (fun i => (fixedClockBox_abs_lt ha i).le)
  have hb2 : dist (coordinateVertex z a 4) z ≤ 2*δ*nativeClockSize := by
    nlinarith [mul_nonneg hδ.le nativeClockSize_pos.le]
  have hs := (hK 0).1 (uniformStage_parameter_compact z (coordinateVertex z a 4) hr hδ hgeo hb2
    (t := 0) (by simp; positivity))
  simpa only [coordinateParameterDomain,Set.mem_preimage,coordinatePath_zero] using hs

theorem uniformNativeBackwardFour_inverse (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ))
    {x : Model 4} (hx : x ∈ fixedNativeBox z δ) (Q : AdjointModel ≃L[ℝ] AdjointModel) :
    (nativeBackwardFourCoordinateFrame S hS p z x Q).comp
      (nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap)) = ContinuousLinearMap.id ℝ AdjointModel ∧
    (nativeFourCoordinateFrame S hS p z (x,Q.toContinuousLinearMap)).comp
      (nativeBackwardFourCoordinateFrame S hS p z x Q) = ContinuousLinearMap.id ℝ AdjointModel :=
  uniformBackwardFour_inverse S hS p z M hr hδ hgeo hPic hVol hK (fixedNativeBox_inverse_mem hx) Q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.fixedNativeBox_simplyConnected
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformNativeBox_source
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformNativeBackwardFour_inverse
