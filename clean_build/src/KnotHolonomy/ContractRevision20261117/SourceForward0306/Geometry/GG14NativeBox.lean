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
local instance nativeBoxFrameEndGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeBoxFrameEndSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance nativeBoxFrameOperatorGroup : NormedAddCommGroup (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance nativeBoxFrameOperatorSpace : NormedSpace ℝ (ActualModelEnd →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Coordinate conversion uses the literal native model basis. It does not
replace the physical metric or claim that the sup-norm clock basis is isometric. -/
def nativeClockCLE : Model 4 ≃L[ℝ] (Fin 4 → ℝ) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equivFun.toContinuousLinearEquiv

def nativeClockHomeomorph (z : Model 4) : (Fin 4 → ℝ) ≃ₜ Model 4 where
  toFun a := z + nativeClockCLE.symm a
  invFun x := nativeClockCLE (x-z)
  left_inv a := by simp
  right_inv x := by simp
  continuous_toFun := continuous_const.add nativeClockCLE.symm.continuous
  continuous_invFun := nativeClockCLE.continuous.comp (continuous_id.sub continuous_const)

theorem coordinateVertex_eq_nativeClockMap (z : Model 4) (a : Fin 4 → ℝ) :
    coordinateVertex z a 4 = nativeClockHomeomorph z a := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hrepr (i : Fin 4) : b.repr (b.equivFun.symm a) i = a i :=
    congrFun (b.equivFun.apply_symm_apply a) i
  have hsum : ∑ i : Fin 4, a i • EuclideanSpace.basisFun (Fin 4) ℝ i = b.equivFun.symm a := by
    have h : ∑ i : Fin 4, a i • b i = b.equivFun.symm a := by
      simpa only [hrepr] using b.sum_repr (b.equivFun.symm a)
    simpa [b] using h
  simp only [coordinateVertex,Fin.isLt,ite_true]
  change z + (∑ i : Fin 4, a i • EuclideanSpace.basisFun (Fin 4) ℝ i) = z + b.equivFun.symm a
  exact congrArg (fun x => z+x) hsum

def fixedNativeBox (z : Model 4) (δ : ℝ) : Set (Model 4) :=
  nativeClockHomeomorph z '' fixedClockBox δ

theorem fixedNativeBox_isOpen (z : Model 4) (δ : ℝ) : IsOpen (fixedNativeBox z δ) :=
  (nativeClockHomeomorph z).isOpenMap _ Metric.isOpen_ball

theorem fixedNativeBox_inverse_mem {z : Model 4} {δ : ℝ} {x : Model 4}
    (hx : x ∈ fixedNativeBox z δ) : (nativeClockHomeomorph z).symm x ∈ fixedClockBox δ := by
  rcases hx with ⟨a,ha,rfl⟩
  simpa only [Homeomorph.symm_apply_apply] using ha

def nativeFourCoordinateFrame (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) (xQ : Model 4 × ActualModelEnd) : ActualModelEnd :=
  fourCoordinateFrame S hS p z ((nativeClockHomeomorph z).symm xQ.1,xQ.2)

theorem nativeClockInverse_smooth (z : Model 4) :
    ContDiff ℝ ∞ (nativeClockHomeomorph z).symm := by
  change ContDiff ℝ ∞ (fun x : Model 4 => nativeClockCLE (x-z))
  exact nativeClockCLE.contDiff.comp (contDiff_id.sub contDiff_const)

theorem nativeFourCoordinateFrame_zero (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4) (Q : ActualModelEnd) :
    nativeFourCoordinateFrame S hS p z (z,Q) = Q := by
  have hz : (nativeClockHomeomorph z).symm z = 0 := by
    change nativeClockCLE (z-z) = 0
    simp
  simp only [nativeFourCoordinateFrame,hz,fourCoordinateFrame_zero]

theorem uniformNativeFourCoordinateFrame_smoothOn (hS : S.GeometryConditions) (p : Completion.Surface d)
    (z : Model 4) {r δ : ℝ} (M : NNReal) (hr : 0 < r) (hδ : 0 < δ)
    (hgeo : δ*nativeClockSize ≤ r/16)
    (hPic : (M:ℝ)*(‖ContinuousLinearMap.id ℝ AdjointModel‖+1)*(2*δ) ≤ 1)
    (hVol : 2*δ*(M:ℝ) < 1)
    (hK : ∀ k : Fin 4, Metric.closedBall (z,(0:ℝ)) r ⊆ coordinateParameterDomain S p k ∧
      ∀ w ∈ Metric.closedBall (z,(0:ℝ)) r, ‖coordinateOperator S hS p k w‖ ≤ (M:ℝ)) :
    ContDiffOn ℝ ∞ (nativeFourCoordinateFrame S hS p z)
      (fixedNativeBox z δ ×ˢ (Set.univ : Set ActualModelEnd)) := by
  have hmap : ContDiff ℝ ∞ (fun xQ : Model 4 × ActualModelEnd =>
      ((nativeClockHomeomorph z).symm xQ.1,xQ.2)) :=
    ((nativeClockInverse_smooth z).comp contDiff_fst).prodMk contDiff_snd
  exact (uniformFourCoordinateFrame_smoothOn S hS p z M hr hδ hgeo hPic hVol hK).comp hmap.contDiffOn
    (fun xQ hxQ => ⟨fixedNativeBox_inverse_mem hxQ.1,Set.mem_univ _⟩)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateVertex_eq_nativeClockMap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.fixedNativeBox_isOpen
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.nativeFourCoordinateFrame_zero
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.uniformNativeFourCoordinateFrame_smoothOn
