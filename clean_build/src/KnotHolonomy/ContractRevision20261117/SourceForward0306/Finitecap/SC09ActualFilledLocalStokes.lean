import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09ActualFilledTraceTerm
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09HalfspaceExteriorStokes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09LocallySignedExterior
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09WithinExteriorGlue
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09SetIntegralInside
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01 SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4

def filledLocalSignedThree (p : Fc) (β : OmegaF x d n hn 3) : E4 → ThreeCoefficient := by
  letI := capFilledChartedSpace x d n hn
  exact fun z => filledSign x d n p z • nativeCoordinate IF 3 β.val p z

theorem actualFilled_localStokes (p : Fc) (β : OmegaF x d n hn 3) (K : Set Fc)
    (hK : IsCompact K) (hsource : letI := capFilledChartedSpace x d n hn
      K ⊆ (extChartAt IF p).source) (hzero : ∀ a ∉ K, β.val a = 0) :
    letI := capFilledChartedSpace x d n hn
    (∫ z in (extChartAt IF p).target, filledSignedCoefficient x d n hn p
      (dFilled x d n hn 3 β) z) =
      -(∫ u : Fin 3 → ℝ,
        ((extChartAt IF p).target.indicator (filledLocalSignedThree x d n hn p β))
          (tangentialInsertCLM4 u) boundaryFrame) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let e := extChartAt IF p
  let U := e.target
  let C := e '' K
  let a := filledLocalSignedThree x d n hn p β
  have hrange : range (IF) = filledHalfspace := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      exact q.property
    · intro h
      exact ⟨⟨z,h⟩,rfl⟩
  have hUS : U ⊆ filledHalfspace := hrange ▸ extChartAt_target_subset_range p
  have hD : UniqueDiffOn ℝ filledHalfspace := hrange ▸ (IF).uniqueDiffOn
  have hUD : UniqueDiffOn ℝ U := uniqueDiffOn_extChartAt_target p
  have hU (z : E4) (hz : z ∈ U) : U ∈ 𝓝[filledHalfspace] z :=
    hrange ▸ extChartAt_target_mem_nhdsWithin_of_mem hz
  have hCU : C ⊆ U := fun _ ⟨q,hq,h⟩ => h ▸ e.map_source (hsource hq)
  have hC : IsCompact C := hK.image_of_continuousOn ((continuousOn_extChartAt p).mono hsource)
  have hza (z : E4) (hz : z ∈ U) (hn : z ∉ C) : a z = 0 := by
    have hp : e.symm z ∉ K := fun hk => hn ⟨_,hk,e.right_inv hz⟩
    have he := hzero (e.symm z) hp
    change filledSign x d n p z • nativeCoordinate IF 3 β.val p z = 0
    unfold nativeCoordinate
    change filledSign x d n p z • (β.val (e.symm z)).compContinuousLinearMap _ = 0
    rw [he]
    ext v
    simp
  have hA : ContDiffOn ℝ ∞ a U :=
    locallySignedForm_smooth U 3 (filledSign x d n p) _ (β.property p)
      (filledSign_germ x d n hn p)
  let A := U.indicator a
  have hAS := (withinModel_cut_extend hU hC hCU a hA hza).1
  have hZS (z : E4) (_ : z ∈ filledHalfspace) (hnot : z ∉ C) : A z = 0 := by
    by_cases hzU : z ∈ U
    · exact (indicator_of_mem hzU a).trans (hza z hzU hnot)
    · exact indicator_of_notMem hzU a
  have hS := halfspace_exterior_stokes A C hC (hCU.trans hUS) hD hAS hZS
  change (∫ z in U, filledSignedCoefficient x d n hn p (dFilled x d n hn 3 β) z) =
    -(∫ u : Fin 3 → ℝ, A (tangentialInsertCLM4 u) boundaryFrame)
  rw [← hS]
  have he := withinExteriorGlue hUS hUD hD hU hC hCU 3 a hA hza
  have hEval : EqOn (fun z => extDerivWithin A filledHalfspace z filledFrame)
      (U.indicator (fun z => extDerivWithin a U z filledFrame)) filledHalfspace := by
    intro z hz
    have hh := congrArg (fun b => b filledFrame) (he hz)
    by_cases hzU : z ∈ U
    · simpa only [indicator_of_mem hzU] using hh
    · have h0 : (0 : E4 [⋀^Fin 4]→L[ℝ] ℂ) filledFrame = 0 :=
        map_zero (ContinuousAlternatingMap.apply ℝ E4 ℂ filledFrame)
      simpa only [indicator_of_notMem hzU,h0] using hh
  rw [setIntegral_congr_fun filledHalfspace_measurable hEval,
    setIntegral_inside_indicator volume (filled_extendedTarget_measurable x d n hn p)
      filledHalfspace_measurable hUS]
  apply setIntegral_congr_fun (filled_extendedTarget_measurable x d n hn p)
  intro z hz
  have hSign := locallySignedForm_exterior U 3 (filledSign x d n p)
    (nativeCoordinate IF 3 β.val p) hUD
    ((β.property p).differentiableOn (by simp)) (filledSign_germ x d n hn p) hz
  have hNative := nativeCoordinate_nativeRawD IF 3 β p z hz
  change filledSign x d n p z •
    nativeCoordinate IF 4 (nativeRawD IF 3 β.val) p z filledFrame =
      extDerivWithin a U z filledFrame
  rw [hNative]
  exact (congrArg (fun f => f filledFrame) hSign).symm

#print axioms actualFilled_localStokes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
