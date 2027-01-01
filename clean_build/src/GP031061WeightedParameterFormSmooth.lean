import GP031061SurfaceOrientationPartitionV3
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Topology
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
local notation "V" => Model 2
local notation "I4" => 𝓡 2
local notation "TopForm" => V [⋀^Fin 2]→L[ℝ] ℝ

section
variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [ChartedSpace V X] [ChartedSpace V M] [IsManifold I4 ∞ X] [IsManifold I4 ∞ M] [T2Space M]
    (O : SmoothOrientation (n := 2) M) (f : X → M)
    
def localOrientationForm (q : X) : TopForm :=
  (O.topForm (f q)).compContinuousLinearMap (mfderiv I4 I4 f q)

theorem localOrientationForm_chartSmooth (U : Set X) (hU : IsOpen U)
    (hf : ContMDiffOn I4 I4 ∞ f U) (a : X) :
    let e := extChartAt I4 a
    ContDiffOn ℝ ∞ (fun z => localOrientationForm O f (e.symm z) (chartFrame a z))
      (e.target ∩ e.symm ⁻¹' U) := by
  let e := extChartAt I4 a
  let W := e.target ∩ e.symm ⁻¹' U
  let F : V → M := f ∘ e.symm
  have hd : ContMDiffOn I4 I4 ∞ e.symm e.target := contMDiffOn_extChartAt_symm a
  have hW : IsOpen W := hd.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target a) hU
  have hF : ContMDiffOn I4 I4 ∞ F W := hf.comp (hd.mono inter_subset_left) inter_subset_right
  change ContDiffOn ℝ ∞ _ W
  apply (nativeOrientationParameterCoefficient_contDiffOn O F W hW hF).congr
  intro z hz
  have hdif := (hd.contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz.1)).mdifferentiableAt (by simp)
  have hfdif := (hf.contMDiffAt (hU.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hfdif hdif
  change (O.topForm (f (e.symm z))) (fun i => mfderiv I4 I4 f (e.symm z) (chartFrame a z i)) = _
  simp only [nativeOrientationParameterCoefficient,nativeOrientationParameterTangent,F,chartFrame,
    hcomp,ContinuousLinearMap.comp_apply]
  rfl

theorem weightedLocalOrientation_chartSmooth (U : Set X) (hU : IsOpen U)
    (hf : ContMDiffOn I4 I4 ∞ f U) (ψ : X → ℝ) (hψ : ContMDiff I4 𝓘(ℝ,ℝ) ∞ ψ)
    (hs : tsupport ψ ⊆ U) (a : X) :
    let e := extChartAt I4 a
    ContDiffOn ℝ ∞ (fun z => (ψ (e.symm z)) * localOrientationForm O f (e.symm z) (chartFrame a z))
      e.target := by
  let e := extChartAt I4 a
  let W := e.target ∩ e.symm ⁻¹' U
  let F : V → ℝ := fun z => ψ (e.symm z)
  let H : V → ℝ := fun z => localOrientationForm O f (e.symm z) (chartFrame a z)
  have hd : ContMDiffOn I4 I4 ∞ e.symm e.target := contMDiffOn_extChartAt_symm a
  have hEt : IsOpen e.target := isOpen_extChartAt_target a
  have hW : IsOpen W := hd.continuousOn.isOpen_inter_preimage hEt hU
  have hF : ContDiffOn ℝ ∞ F e.target := contMDiffOn_iff_contDiffOn.mp (hψ.comp_contMDiffOn hd)
  have hH : ContDiffOn ℝ ∞ H W := localOrientationForm_chartSmooth O f U hU hf a
  change ContDiffOn ℝ ∞ (fun z => F z * H z) e.target
  intro z hz
  by_cases h : e.symm z ∈ U
  · exact ((hF.contDiffAt (hEt.mem_nhds hz)).mul (hH.contDiffAt (hW.mem_nhds ⟨hz,h⟩))).contDiffWithinAt
  · have ht : e.symm z ∉ tsupport ψ := fun hp => h (hs hp)
    have he : e.target ∩ e.symm ⁻¹' (tsupport ψ)ᶜ ∈ 𝓝 z :=
      (hd.continuousOn.isOpen_inter_preimage hEt (show IsClosed (tsupport ψ) from isClosed_closure).isOpen_compl).mem_nhds ⟨hz,ht⟩
    have heq : (fun z => F z * H z) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [he] with z' hz'
      have h' : e.symm z' ∉ tsupport ψ := hz'.2
      have hz0 : ψ (e.symm z') = 0 := image_eq_zero_of_notMem_tsupport h'
      change ψ (e.symm z') * H z' = 0
      rw [hz0,zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

end
#print axioms weightedLocalOrientation_chartSmooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061.SurfaceOrient
