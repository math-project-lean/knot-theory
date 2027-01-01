import P053N12RawDensitySobolevSmooth
import P053N12RawDensityParallel
import KnotHolonomy.ContractRevision20261031.ActualNormalTimeContinuous

/-! Full-cover smooth representatives from the same actual weak finite jets.
No new smoothness or density premise is added to the original geometry. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

/-- Finite differentiability for the real part of the actual inverse
Fourier representative, with equality to the original real function. -/
theorem realSobolev_exists_contDiff (m : ℕ) (f : Model 4 → ℝ)
    (hf : MemLp f 2 volume)
    (hS : TemperedDistribution.MemSobolev (2*(m:ℝ)+6) 2 (nativeRealL2Distribution f hf)) :
    ∃ g : Model 4 → ℝ, ContDiff ℝ m g ∧ f =ᵐ[volume] g := by
  have hC : MemLp (fun x => (f x : ℂ)) 2 volume := hf.ofReal
  obtain ⟨g,hg,hae⟩ := sobolev_L2_exists_contDiff m
    (hC.toLp (fun x => (f x : ℂ))) hS
  refine ⟨fun x => (g x).re, Complex.reCLM.contDiff.comp hg, ?_⟩
  filter_upwards [hae,hC.coeFn_toLp] with x hx hy
  exact congrArg Complex.re (hy.symm.trans hx)

/-- Every continuous representative with all actual local finite Fourier
Sobolev orders is smooth on the whole open set. Equality is obtained on
full open neighborhoods by the positive native measure. -/
theorem local_all_orders_continuous_is_smooth
    (U : Set (Model 4)) (hU : IsOpen U) (f : Model 4 → ℝ)
    (hc : ContinuousOn f U)
    (hf : ∀ m : ℕ, nativeLocalFourierSobolev U f (m:ℝ)) :
    ContDiffOn ℝ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro m x hx
  obtain ⟨C,hC,hxC,hCU⟩ := exists_compact_between isCompact_singleton hU
    (Set.singleton_subset_iff.mpr hx)
  obtain ⟨psi,hpsi,hcompact,hsub,hone,_hbound⟩ :=
    nativeCompactCutoff_exists C U hC hU hCU
  have hs : nativeLocalFourierSobolev U f (2*(m:ℝ)+6) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hf (2*m+6)
  have hLp := nativeLocalFourierSobolev_cutoff_memLp hs psi hpsi hcompact hsub
  obtain ⟨g,hg,hfg⟩ := realSobolev_exists_contDiff m (fun z => psi z * f z) hLp
    (hs.2 psi hpsi hcompact hsub hLp)
  have hvu : interior C ⊆ U := interior_subset.trans hCU
  have hfgV : f =ᵐ[volume.restrict (interior C)] g := by
    filter_upwards [ae_restrict_of_ae hfg, ae_restrict_mem isOpen_interior.measurableSet]
      with z hz hzin
    simpa only [hone z (interior_subset hzin), one_mul] using hz
  have heq := Measure.eqOn_open_of_ae_eq hfgV isOpen_interior
    (hc.mono hvu) hg.continuous.continuousOn
  have hxV : x ∈ interior C := hxC (Set.mem_singleton x)
  have hevent : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (isOpen_interior.mem_nhds hxV) heq
  exact (hg.contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt


open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261029.ActualNormalCovariantMaximalWeak
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
open KnotHolonomy.ContractRevision20261031.ActualNormalTimeContinuous

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The actual original outward-time vector admits a smooth representative
on the FULL native tail patch, including its axis. All finite gains and
the inverse Fourier smoothing argument are proved from the original data. -/
theorem actualNormalTimeLift_exists_full_smooth_representative
    (s : Completion.Surface d) (circle0 : Circle) (side : Bool)
    (anchor : ↥(physicalEndOpen S.completion side))
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart,
      z.val ∈ U → ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side) :
    ∃ X : Model 4 → Model 4, ContDiffOn ℝ ∞ X U ∧
      (fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0) =ᵐ[volume.restrict U] X := by
  obtain ⟨X,hXc,hXae⟩ := actualNormalTimeLift_continuous_representative
    S hS s circle0 side anchor U hU hUc hUtail
  refine ⟨X,?_,hXae⟩
  apply (contDiffOn_piLp 2).mpr
  intro j
  apply local_all_orders_continuous_is_smooth U hU
    (fun z => (X z).ofLp j)
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).comp_continuousOn hXc)
  intro m
  have hae : (fun z => (actualNormalEndFrameExtension S hS s circle0 side anchor z 0).ofLp j)
      =ᵐ[volume.restrict U] (fun z => (X z).ofLp j) :=
    hXae.mono (fun z hz => congrArg (fun v : Model 4 => v.ofLp j) hz)
  exact (nativeLocalFourierSobolev_congr_ae hae).mp
    (actualNormalTimeLift_all_finite_orders S hS s circle0 side anchor U hU hUc hUtail m j)

#print axioms realSobolev_exists_contDiff
#print axioms local_all_orders_continuous_is_smooth
#print axioms actualNormalTimeLift_exists_full_smooth_representative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
