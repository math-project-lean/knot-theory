import Pullback910ChainV3

import Incoming920PhysicalGermV2
import Actual905PostedProjectionRatioV4
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG01 GG13CoverNative GP01 GG13
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingUnknotCollar001
open KnotHolonomy.Dots.Development.ImmersedCobordism Completion
universe u
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ} (S : ASDSetup.Raw.{u} d.disk n x.omega)
set_option quotPrecheck false
local notation "chart(" p ")" => (S.atlas.charts p).chart


open GC03 GG06
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open SourceActualIncomingBallNative001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates

theorem incoming920_posted_positive (hn:0<n) (p:Completion.Surface d.disk)
 (center:incomingCapBall) (E:OpenPartialHomeomorph (Coord 4) (Coord 4))
 (y:Coord 4) (hy:y∈E.source) (diff:DifferentiableAt ℝ E y)
 (hj:E y∈(incoming872CoordinateChart center original891TargetFrame).source)
 (regular:incoming872CoordinateChart center original891TargetFrame (E y)∉incomingCapDivisor)
 (src:original891SourceFrame y∈OffAxisSource (G:=S.completion) n (chart(p)))
 (k:Model 4→UnitS3 × capAttachmentTimeOpen x d)
 (retained:(originalCollarAmbient x d S.completion false) ∘ k
   =ᶠ[𝓝 (original891SourceFrame y)] uniformizingMap S.completion n (chart(p)))
 (physical:((fun v=>(incomingNativeBallMap n v).val) ∘
   native895Forward original891SourceFrame E (incoming872CoordinateChart center original891TargetFrame))
   =ᶠ[𝓝 (original891SourceFrame y)] (physicalAttachmentPoint x d false) ∘ k) :
 0 < (fderiv ℝ E y).det /
   normalAmbientOrientationCoefficient S.completion (chart(p))
     (normalUniformizingCoordinates n (original891SourceFrame y)) := by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 let z:=original891SourceFrame y
 let f:=incoming920PhysicalProjection n E
 have off:unknotNormalReadout (original891TargetFrame (E y))≠0:=by
   intro h
   apply regular
   change (incoming872CoordinateChart center original891TargetFrame (E y)).val 2=0 ∧
     (incoming872CoordinateChart center original891TargetFrame (E y)).val 3=0
   rw [incoming909_chart_value center _ hj]
   exact (unknotNormalReadout_eq_zero_iff _).1 h
 have phys:f =ᶠ[𝓝 z] (physicalAttachmentPoint x d false) ∘ k :=
   (incoming920_physical_germ n center E y hy hj).symm.trans physical
 obtain ⟨c,hc,ratio⟩:=actual905_posted_projection_positive_ratio x d S p false z src k retained f phys
 have src':z∈uniformizingSource S.completion n (chart(p)) ∧ normalProjection z≠0 := by
   rwa [GG13.actualOffAxisSource_eq] at src
 have basis (i:Fin 4):incoming909PhysicalBasis i=EuclideanSpace.basisFun (Fin 4) ℝ i:=by
   ext j
   simp [incoming909PhysicalBasis,original891TargetFrame,EuclideanSpace.basisFun_apply]
 have h:=ratio incoming909PhysicalBasis
 have rhs:=pullback910_original_uniformizing_ordered S.completion n (chart(p)) z src'.1 src'.2
 rw [show (fun i=>mfderiv 𝓘(ℝ,E4) (𝓡 4) (uniformizingMap S.completion n (chart(p))) z (incoming909PhysicalBasis i)) =
       (fun i=>mfderiv 𝓘(ℝ,E4) (𝓡 4) (uniformizingMap S.completion n (chart(p))) z
       ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))) by
         funext i; rw [basis]; rfl, rhs] at h
 simp only [physicalCalibratedVolume, Bool.false_eq_true, ite_false, one_smul] at h
 unfold mvfderiv at h
 rw [mfderiv_eq_fderiv] at h
 change physicalFourVolume (fun i=>fderiv ℝ f z (incoming909PhysicalBasis i))=_ at h
 rw [incoming909_frame_jacobian] at h

 have det: (fderiv ℝ f z).det=(n:ℝ)*(fderiv ℝ E y).det :=
   incoming920_projection_det n E y diff off
 change (fderiv ℝ f z).det = c*((n:ℝ)*normalAmbientOrientationCoefficient S.completion (chart(p)) (normalUniformizingCoordinates n z)) at h
 rw [det] at h
 have nn:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
 have eq:(fderiv ℝ E y).det =
   c*normalAmbientOrientationCoefficient S.completion (chart(p)) (normalUniformizingCoordinates n z) := by
   apply mul_left_cancel₀ nn
   calc
     (n:ℝ)*(fderiv ℝ E y).det = _ := h
     _ = _ := by ring
 have nz:=normalAmbientOrientationCoefficient_ne_zero S.completion (chart(p))
   (normalUniformizingCoordinates n z) src'.1
 rw [eq,mul_div_cancel_right₀ _ nz]
 exact hc
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
