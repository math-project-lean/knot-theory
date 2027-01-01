import P043RotationSelectedCore
import P043RotationFullNativeArrow
import P043RotationCanonicalSection
import P037OriginalSourceDomain

/-! The unchanged selected compact native core produces a genuine original
SOURCE section. Full-family compatibility is a consequence of its actual
native compatibility, because every smooth selected arrow is positive. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "R" => D29.tensor.ordered 1
variable (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn D7 D28 D29)

def one (i : D7.native.Chart) (z : E4) : E4→L[ℝ]AdjointModel :=
  (e i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (continuousMultilinearCurryFin1 ℝ E4 (F i) (s.val i z))

theorem one_apply (i : D7.native.Chart) (z v : E4) :
    one x d n S hS hAb anchor hn D7 D28 D29 s i z v=e i (s.val i z (fun _=>v)) := by
  rw [one,ContinuousLinearMap.comp_apply,continuousMultilinearCurryFin1_apply]
  change e i (s.val i z (Fin.snoc 0 v))=e i (s.val i z (fun _=>v))
  apply congrArg (fun t : Fin 1→E4=>e i (s.val i z t))
  funext j
  fin_cases j
  rfl

theorem one_smooth (i : D7.native.Chart) :
    ContDiffOn ℝ ∞ (one x d n S hS hAb anchor hn D7 D28 D29 s i)
      (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain := by
  exact contDiffOn_const.clm_comp
    ((continuousMultilinearCurryFin1 ℝ E4 (F i)).contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth s i))

theorem one_covariant (i j : D7.native.Chart)
    (A : Arrow x d n S hn D7.charts.beta (D7.charts.finite.index i) (D7.charts.finite.index j))
    (z : E4) (hz : z∈A.base.source) (v : E4) :
    one x d n S hS hAb anchor hn D7 D28 D29 s j (A.base z) (fderiv ℝ A.base z v)=
      D29.ordinary.family.E A z (one x d n S hS hAb anchor hn D7 D28 D29 s i z v) := by
  let a := P043RotationFullNativeArrow.nativeArrow x d n S hn D7 i j A
  have ha : z∈D7.native.arrowDomain a := hz
  have h := congrArg (fun U=> U (fun _ : Fin 1=> D7.native.derivative a z v))
    ((NativeCompactCore.core_compatible s).2 a z ha)
  have ho := (R).overlap_apply a z ha (s.val (D7.native.sourceChart a) z)
    (fun _ : Fin 1=>D7.native.derivative a z v)
  have h' := h.trans ho
  have hv : (fun _ : Fin 1=> (D7.native.derivative a z).symm (D7.native.derivative a z v))=
      (fun _=>v) := by funext k; exact ContinuousLinearEquiv.symm_apply_apply _ _
  rw [hv] at h'
  have hh := congrArg (e j) h'
  erw [P043RotationSelectedCore.coefficient_read x d n S hS hAb anchor hn D7 D28 D29 a z] at hh
  have hh' : e j (s.val j (A.base z) (fun _ : Fin 1=>D7.native.derivative a z v))=
      D29.ordinary.family.E A z (e i (s.val i z (fun _=>v))) :=
    hh.trans (congrArg
      (fun aa : Arrow x d n S hn D7.charts.beta
        (D7.charts.finite.index i) (D7.charts.finite.index j)=>
          D29.ordinary.family.E aa z (e i (s.val i z (fun _=>v))))
      (P043RotationFullNativeArrow.selectedArrow_native x d n S hn D7 i j A))
  have hd := GG29Construction.arrowDerivative_eq_fderiv D7.native a z ha
  rw [one_apply,one_apply]
  change e j (s.val j (A.base z) (fun _=> fderiv ℝ A.base z v))=_
  have hs : (fun _ : Fin 1=> D7.native.derivative a z v)=(fun _=> fderiv ℝ A.base z v) := by
    funext k
    exact congrArg (fun L : E4→L[ℝ]E4=> L v) hd
  exact (congrArg (fun vv : Fin 1→E4=>e j (s.val j (A.base z) vv)) hs).symm.trans hh'

def sourceSection : SourceSection x d n S hn D7.charts.beta D29.ordinary.family
    D7.native.Chart D7.charts.finite.index where
  scalar := fun _ _=>0
  one := one x d n S hS hAb anchor hn D7 D28 D29 s
  two := fun _ _=>0
  scalar_compatible := by intro i j A z hz; exact (map_zero _).symm
  one_compatible := one_covariant x d n S hS hAb anchor hn D7 D28 D29 s
  two_compatible := by intro i j A z hz v; exact (map_zero _).symm

def fullSection : SourceSection x d n S hn D7.charts.beta D29.ordinary.family
    (Normalized809Index x d n S) id :=
  P043RotationCanonicalSection.fullSection
    (sourceSection x d n S hS hAb anchor hn D7 D28 D29 s)

theorem sourceDomain_all
    (g : CapFilledCarrier x d n→ E4→L[ℝ]E4→L[ℝ]ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)
    (i : Normalized809Index x d n S) (z : E4)
    (hz : z∈(normalized809Family x d n S hn D7.charts.beta i).domain) :
    z∈sourceDomain (hn:=hn) (β:=D7.charts.beta) D7.charts.finite.index i := by
  obtain ⟨j,y,hy,hp⟩ := D7.native.covers
    ((normalized809Family x d n S hn D7.charts.beta i).projection z)
  exact sourceDomain_of_source_point D7.charts g D5 D7.charts.finite.index i z j y hz hy hp.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource
