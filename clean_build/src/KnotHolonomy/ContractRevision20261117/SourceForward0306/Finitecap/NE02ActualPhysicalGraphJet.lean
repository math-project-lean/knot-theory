import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE02ActualPositiveChartJet


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance cp042PhysicalEAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp042PhysicalEAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp042PhysicalEAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp042PhysicalEAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp042PhysicalEAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp042PhysicalEAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open NE01 GC03 GC04 Filter
open scoped Topology
local notation "P₀" => GP03.actual x d n S hn D7
local notation "U₀" => actualOriginalTubeCore x d n S hn D7 g D5
local notation "Cₚ" => positiveFrameCover x d n S hn D7 P₀
local notation "σ₀" => actualOriginalNormalSection x d n S hn D7
local notation "A₀" => TE09ActualNormal.normalAtlas x d n S hn D7

local instance cp042CompactSigma : CompactSpace Sigma := (GP031067.actual_closed_surface_law x d n S).1
local instance cp042HausdorffSigma : T2Space Sigma := GP031054.originalSigmaHausdorff x d S.completion

private theorem cp042_mfderiv_self {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (p : E) :
    (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p) = fderiv ℝ f p := by
  apply ContinuousLinearMap.ext
  intro u
  rw [mfderiv_eq_fderiv] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- At an actual old zero, read both tangential and scaled normal
components of the actual graph into the original tangent-first
orientation, without claiming the ambient ordinary chart is positive. -/
theorem actualNormalGraph_zeroPhysicalDerivative
    (c : Sigma) (hc : c ∈ (U₀).centers) (t : ℝ) (y : Sigma)
    (hy : y ∈ ((U₀).patch c).val.innerOpen)
    (hz : y ∈ (TE09.actual x d n S hn D7).2.zeros)
    (hg : ∀ z : Sigma, actualNormalGraphInTube x d n S hn D7 g D5 t z) :
    ∃ (j : (A₀).Index) (hj : y ∈ ((A₀).chart j).base.source),
    let v := (U₀).patch c
    let i := v.val.frameIndex
    let a := (A₀).chart j
    let aFirm : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (aFirm.tangentFrame y).symm.toLinearEquiv
    let bN := TE09.LocalFrame.basis ((Cₚ).frame i y)
    let L := fderiv ℝ (a.coefficient σ₀) (a.base y)
    let Q := actualOrthogonalRepresentative x d n S hn D7 P₀ g D5 y
    let I : V2 →L[ℝ] V4 := mfderiv I2 I4 (Subtype.val : Sigma → X) y
    let G : V2 →L[ℝ] V4 := mfderiv I2 I4 (actualScaledNormalGraph x d n S hn D7 g D5 t) y
    let z : (TE09.actual x d n S hn D7).2.Z := ⟨y,((TE09.actual x d n S hn D7).2.mem_zeros y).mp hz⟩
    (∀ w : V2, G ((aFirm.tangentFrame y).symm w) =
      I ((aFirm.tangentFrame y).symm w) + Q (t • ((Cₚ).frame i y).symm (L w))) ∧
    (actualGP02 x d n S).positive y.val
      (fun k : Fin 4 => I (((b.prod bN).reindex finSumFinEquiv k).1) +
        Q (((b.prod bN).reindex finSumFinEquiv k).2)) ∧
    Function.Bijective L ∧
    SignType.sign L.det = SignType.sign ((TE09.actual x d n S hn D7).2.verticalDerivative z).det := by
  obtain ⟨j,hj,hFrame,hPos,hraw,hSign⟩ :=
    actualNormalGraph_positiveChartZeroDerivative x d n S hn D7 g D5 c hc t y hy hz hg
  let v := (U₀).patch c
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let α := extChartAt (M := Sigma) I2 aσ
  let β := extChartAt (M := X) I4 (aσ.val : X)
  let e := actualNormalExpChartEncoding
  let a := (A₀).chart j
  let af : TE09.SmoothBaseChart Sigma := ⟨a.base,a.base_smooth⟩
  let tInv := (af.tangentFrame y).symm
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map tInv.toLinearEquiv
  let bN := TE09.LocalFrame.basis ((Cₚ).frame i y)
  let w₀ := a.base y
  let L := fderiv ℝ (a.coefficient σ₀) w₀
  let B : V2 → V2 := α ∘ a.base.symm
  let K := actualNormalExpFullZeroBlock x d n S hn D7 P₀ g D5 i y
  let F := actualScaledNormalGraph x d n S hn D7 g D5 t
  let M : V2 →L[ℝ] V4 := mfderiv I2 I4 F y
  let M₀ : V2 →L[ℝ] V4 := mfderiv I2 I4 (Subtype.val : Sigma → X) y
  let Q := actualOrthogonalRepresentative x d n S hn D7 P₀ g D5 y
  let Sα := actualBaseChange x d n S aσ y
  let Sβ := actualAmbientChange x d n S aσ y
  have hσ : σ₀ y = 0 := ((TE09.actual x d n S hn D7).2.mem_zeros y).mp hz
  have hcert := actualOriginalTubeCore_certified x d n S hn D7 g D5
  have hF0 : F y = y.val := by
    change (U₀).endpoint y (t • σ₀ y) = y.val
    rw [hσ,smul_zero]
    exact hcert.2.2.2.1 y
  have hi : y ∈ (Cₚ).source i := v.property.2.2.2.1 (subset_closure hy)
  have hp := (actualFrameCover x d n S hn D7 P₀).signedSource_subset
    (actualNormalForm x d n S hn D7 P₀) i.1 i.2 hi
  have ha₀ : y ∈ (chartAt V2 aσ).source := hp.1.1
  have hb₀ : y.val ∈ (chartAt V4 (aσ.val : X)).source := hp.1.2
  have hα : MDifferentiableAt I2 I2 (⇑α) y := mdifferentiableAt_extChartAt ha₀
  have hβ : MDifferentiableAt I4 I4 (⇑β) (F y) := by
    rw [hF0]
    exact mdifferentiableAt_extChartAt hb₀
  have hF : MDifferentiableAt I2 I4 F y :=
    ((actualScaledNormalGraph_contMDiff x d n S hn D7 g D5 t hg) y).mdifferentiableAt (by simp)
  have haInv : MDifferentiableAt I2 I2 (⇑a.base.symm) w₀ :=
    (contMDiffAt_symm_of_mem_maximalAtlas a.base_smooth (a.base.map_source hj)).mdifferentiableAt (by simp)
  have hAmd : tInv.toContinuousLinearMap = mfderiv I2 I2 (⇑a.base.symm) w₀ :=
    af.tangentFrame_symm_eq hj
  have hDB : fderiv ℝ B w₀ = Sα.comp tInv.toContinuousLinearMap := by
    have he : a.base.symm w₀ = y := a.base.left_inv hj
    have hh := mfderiv_comp_of_eq hα haInv he
    rw [he] at hh
    rw [← cp042_mfderiv_self B w₀,hAmd]
    exact hh
  have hDS : fderiv ℝ (fun w : V2 => β (F (a.base.symm w))) w₀ =
      (Sβ.comp M).comp tInv.toContinuousLinearMap := by
    let F₀ : V2 → V4 := fun w => β (F (a.base.symm w))
    let η : Sigma → V2 →L[ℝ] V4 := fun z =>
      show V2 →L[ℝ] V4 from mfderiv I2 I4 ((⇑β) ∘ F) z
    let ζ : X → V4 →L[ℝ] V4 := fun z =>
      show V4 →L[ℝ] V4 from mfderiv I4 I4 (⇑β) z
    have he : a.base.symm w₀ = y := a.base.left_inv hj
    have h₁ : (show V2 →L[ℝ] V4 from mfderiv I2 I4 F₀ w₀) =
        (η (a.base.symm w₀)).comp (show V2 →L[ℝ] V2 from mfderiv I2 I2 (⇑a.base.symm) w₀) :=
      mfderiv_comp_of_eq (hβ.comp y hF) haInv he
    have h₂ : η y = (ζ (F y)).comp M := mfderiv_comp y hβ hF
    calc
      fderiv ℝ F₀ w₀ = (show V2 →L[ℝ] V4 from mfderiv I2 I4 F₀ w₀) :=
        (cp042_mfderiv_self F₀ w₀).symm
      _ = (η (a.base.symm w₀)).comp (show V2 →L[ℝ] V2 from mfderiv I2 I2 (⇑a.base.symm) w₀) := h₁
      _ = (Sβ.comp M).comp tInv.toContinuousLinearMap := by
        rw [congrArg η he, h₂, congrArg ζ hF0, ← hAmd]
        rfl
  have hK : fderiv ℝ (fun w : V2 => β (F (a.base.symm w))) w₀ =
      e.toContinuousLinearMap.comp (K.comp ((fderiv ℝ B w₀).prod (t • L))) := hraw.fderiv
  have hA : (actualAmbientChange x d n S aσ y).IsInvertible :=
    actualAmbientChange_invertible x d n S hn D7 P₀ aσ y hb₀
  have hOrient :
      (actualGP02 x d n S).positive y.val
        (fun k : Fin 4 => M₀ (((b.prod bN).reindex finSumFinEquiv k).1) +
          Q (((b.prod bN).reindex finSumFinEquiv k).2)) := by
    have hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b := hPos
    have ho := actualNormalExpPhysicalZeroDerivative_tangentFirst x d n S hn D7 P₀ g D5 i y hi b hb
    have heq :
        (fun k : Fin 4 => actualNormalExpPhysicalZeroDerivative x d n S hn D7 P₀ g D5 i y
          (((b.prod bN).reindex finSumFinEquiv k).1) (((b.prod bN).reindex finSumFinEquiv k).2)) =
        (fun k : Fin 4 => M₀ (((b.prod bN).reindex finSumFinEquiv k).1) +
          Q (((b.prod bN).reindex finSumFinEquiv k).2)) := by
      funext k
      exact actualNormalExpPhysicalZeroDerivative_readback x d n S hn D7 P₀ g D5 i y hi _ _
    rw [← heq]
    exact ho
  have hReg : Function.Bijective L :=
    (TE09.actual x d n S hn D7).2.transverse j y (mem_univ y) hj hσ
  refine ⟨j,hj,?_,hOrient,hReg,hSign⟩
  intro w
  let u := tInv w
  let q := t • ((Cₚ).frame i y).symm (L w)
  have hT := congrArg (fun D : V2 →L[ℝ] V4 => D w) (hDS.symm.trans hK)
  change Sβ (M u) = e (K ((fderiv ℝ B w₀) w,t • L w)) at hT
  rw [hDB] at hT
  have hq : (Cₚ).frame i y q = t • L w := by
    change (Cₚ).frame i y (t • ((Cₚ).frame i y).symm (L w)) = t • L w
    rw [map_smul,LinearEquiv.apply_symm_apply]
  change M u = M₀ u + Q q
  apply hA.injective
  have hPhys := actualNormalExpPhysicalZeroDerivative_readback x d n S hn D7 P₀ g D5 i y hi u q
  change Sβ.inverse (e (K (Sα u,(Cₚ).frame i y q))) = M₀ u + Q q at hPhys
  rw [← hPhys,hA.self_apply_inverse,hq]
  exact hT

#print axioms actualNormalGraph_zeroPhysicalDerivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE02
