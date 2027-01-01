import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualIncomingOrdinaryPhase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
open ASDNormalConventions GG21PositiveNormalDictionary
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110.SourceOriginalOutgoingNormalOrientation
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261029.ActualAxisCoordinateSplit
open KnotHolonomy.Family.KnotTubeMap
open scoped ContDiff Manifold
open GG21PositiveNormalWinding GG19 DifferentialGeometry.Topology
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open GG20
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Topology.CircleFundamentalGroup
open GG20
open SourceNativeProductAngleCover
open SourceNativeDiskRadial SourceNativeDiskWinding SourceNativeNormalWinding SourceNativeAngleCovering SourceCapLocalNativeLift
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Dots.Development.ReferenceConnection
def circleDivide (c : Circle) : C(Circle,Circle) := ⟨fun v=>v/c,continuous_id.div_const _⟩
theorem circleDivide_homotopic (c : Circle) : (ContinuousMap.id Circle).Homotopic (circleDivide c) := by
  let P := PathConnectedSpace.somePath (1:Circle) c
  refine ⟨{toFun:=fun q=>q.2/P q.1,continuous_toFun:=by simp only [div_eq_mul_inv]; fun_prop,
           map_zero_left:=?_,map_one_left:=?_}⟩
  · intro v; rw [P.source,div_one]; rfl
  · intro v; rw [P.target]; rfl
theorem circleDivide_homology (c : Circle) :
    integralSingularHomologyMap 1 (circleDivide c)=LinearMap.id := by
  rw [←integralSingularHomologyMap_homotopic 1 (circleDivide_homotopic c),integralSingularHomologyMap_id]
theorem diskRelative_absolute {M : ℝ} (b : puncturedNativeDisk M) :
    nativeDiskRelativePhase b=(circleDivide (ordinaryDiskPhase M b)).comp (ordinaryDiskPhase M) := by
  apply ContinuousMap.ext; intro v; apply Subtype.ext
  change ((nativePhase ((nativeDiskInclude M) v)):ℂ)/((nativePhase ((nativeDiskInclude M) b)):ℂ)=_
  rw [nativePhase_coe,nativePhase_coe]
  have same (w : NativeNormal) : normalComplexCLM w=complexToNative.symm w := by
    apply Complex.ext <;> simp [normalComplexCLM,nativeToComplex_re,nativeToComplex_im]
  have norm (w : NativeNormal) : ‖complexToNative.symm w‖=‖w‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map w
  change (normalComplexCLM v.val/(‖v.val‖:ℂ))/(normalComplexCLM b.val/(‖b.val‖:ℂ))=
    (complexToNative.symm v.val/(‖complexToNative.symm v.val‖:ℂ))/(complexToNative.symm b.val/(‖complexToNative.symm b.val‖:ℂ))
  rw [same,same,norm,norm]
theorem ordinaryDiskPhase_injectiveH1 {M : ℝ} (b : puncturedNativeDisk M) :
    Injective (integralSingularHomologyMap 1 (ordinaryDiskPhase M)) := by
  let Φ := nativeDiskRelativePhase b
  let σ := nativeDiskCircleSection b
  have he : (σ.comp Φ).Homotopic (ContinuousMap.id _) := (nativeDiskPhaseHomotopyEquiv b).left_inv
  have inv := integralSingularHomologyMap_homotopic 1 he
  rw [integralSingularHomologyMap_comp,integralSingularHomologyMap_id] at inv
  have eq : integralSingularHomologyMap 1 Φ=integralSingularHomologyMap 1 (ordinaryDiskPhase M) := by
    change integralSingularHomologyMap 1 (nativeDiskRelativePhase b)=_
    rw [diskRelative_absolute,integralSingularHomologyMap_comp,circleDivide_homology,LinearMap.id_comp]
  rw [←eq]
  intro c d e
  have hd := congrArg (fun L=>L c) inv
  have hd' := congrArg (fun L=>L d) inv
  exact hd.symm.trans ((congrArg (integralSingularHomologyMap 1 σ) e).trans hd')
theorem diskPhase_based_separates {M : ℝ} {b : puncturedNativeDisk M} (P Q : _root_.Path b b)
    (e : loopClassZ (P.map (ordinaryDiskPhase M).continuous)=loopClassZ (Q.map (ordinaryDiskPhase M).continuous)) :
    FundamentalGroup.fromPath ⟦P⟧=FundamentalGroup.fromPath ⟦Q⟧ := by
  letI := nativeDisk_pathConnected b
  apply (nativeDiskWindingEquiv b).injective
  apply Multiplicative.toAdd.injective
  change Multiplicative.toAdd (nativeDiskWinding b (FundamentalGroup.fromPath ⟦P⟧))=Multiplicative.toAdd (nativeDiskWinding b (FundamentalGroup.fromPath ⟦Q⟧))
  rw [←GG20.integerCharacterOnH1_loop b _ P,←GG20.integerCharacterOnH1_loop b _ Q]
  apply congrArg
  apply ordinaryDiskPhase_injectiveH1 b
  exact (loopClassZ_map (ordinaryDiskPhase M) P).trans (e.trans (loopClassZ_map (ordinaryDiskPhase M) Q).symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.diskPhase_based_separates
