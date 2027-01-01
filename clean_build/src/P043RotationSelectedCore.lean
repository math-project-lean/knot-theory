import P043RotationNativeCompatibility
import P037OriginalSourceSelectedReadout
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Binding full original family one-forms to the SAME selected D7/D28/D29
native core, with all true slot and coefficient readbacks. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedCore
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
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

abbrev Core := NativeCompactCore.Core D7.native (fun i=>NativeOrdered 4 1 (F i)) (R).toNativeLinearTransport

theorem coefficient_read (a : D7.native.Arrow) (z : E4)
    (v : F (D7.native.sourceChart a)) :
    e (D7.native.targetChart a) (D28.native.transition a z v)=
      D29.ordinary.family.E (selectedArrow x d n S hn D7 a _ _ rfl rfl) z
        (e (D7.native.sourceChart a) v) := by
  rw [D29.ordinary.selected_prescribed a z,D28.native_eq]
  exact D28.model.native_transition_read hS hAb a z v

variable (s : Normalized809Index x d n S→ E4→ E4→L[ℝ]AdjointModel)

def family (i : D7.native.Chart) (z : E4) : NativeOrdered 4 1 (F i) := by
  classical
  exact if z∈D7.native.domain i then
    (ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ E4 (G':=F i) (0 : Fin 1))
      ((e i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (s (D7.charts.finite.index i) z))
  else 0

theorem family_read (i : D7.native.Chart) (z : E4) (hz : z∈D7.native.domain i)
    (v : Fin 1→ E4) :
    e i (family x d n S hS hAb anchor hn D7 s i z v)=
      s (D7.charts.finite.index i) z (v 0) := by
  rw [family,if_pos hz]
  exact (e i).apply_symm_apply _

theorem family_smooth
    (hs : ∀ i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn D7.charts.beta i).domain) :
    NativeCompactCore.Smooth D7.native (fun i=>NativeOrdered 4 1 (F i))
      (family x d n S hS hAb anchor hn D7 s) := by
  intro i
  have hc : ContDiffOn ℝ ∞
      (fun z=>(e i).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (s (D7.charts.finite.index i) z))
      (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index i)).domain :=
    contDiffOn_const.clm_comp (hs (D7.charts.finite.index i))
  have hh := (ContinuousMultilinearMap.ofSubsingletonₗᵢ ℝ E4 (G':=F i) (0 : Fin 1)
    ).toContinuousLinearEquiv.contDiff.comp_contDiffOn hc
  apply hh.congr
  intro z hz
  have hz' : z∈D7.native.domain i := hz
  rw [family,if_pos hz']
  rfl

theorem family_arrow
    (hs : ∀ {i j} (A : Arrow x d n S hn D7.charts.beta i j) z,
      z∈A.base.source→∀ v,s j (A.base z) (fderiv ℝ A.base z v)=
        D29.ordinary.family.E A z (s i z v))
    (a : D7.native.Arrow) (z : E4) (hz : z∈D7.native.arrowDomain a) :
    family x d n S hS hAb anchor hn D7 s (D7.native.targetChart a) (D7.native.arrow a z)=
      (R).overlap a z (family x d n S hS hAb anchor hn D7 s (D7.native.sourceChart a) z) := by
  apply ContinuousMultilinearMap.ext
  intro v
  apply (e (D7.native.targetChart a)).injective
  let aa := selectedArrow x d n S hn D7 a _ _ rfl rfl
  have hleft := family_read x d n S hS hAb anchor hn D7 s _ _ (D7.native.arrow_mem a z hz) v
  have hright1 := congrArg (e (D7.native.targetChart a))
    ((R).overlap_apply a z hz (family x d n S hS hAb anchor hn D7 s (D7.native.sourceChart a) z) v)
  have hright2 := coefficient_read x d n S hS hAb anchor hn D7 D28 D29 a z
    (family x d n S hS hAb anchor hn D7 s (D7.native.sourceChart a) z
      (fun k=> (D7.native.derivative a z).symm (v k)))
  have hright3 := congrArg (D29.ordinary.family.E aa z)
    (family_read x d n S hS hAb anchor hn D7 s _ _ (D7.native.arrowDomain_subset a hz)
      (fun k=> (D7.native.derivative a z).symm (v k)))
  have h := hs aa z hz ((D7.native.derivative a z).symm (v 0))
  have hd := GG29Construction.arrowDerivative_eq_fderiv D7.native a z hz
  have hv : fderiv ℝ (D7.native.arrow a) z ((D7.native.derivative a z).symm (v 0))=v 0 :=
    (congrArg (fun L : E4→L[ℝ]E4=> L ((D7.native.derivative a z).symm (v 0))) hd).symm.trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)
  have hslot := congrArg
    (s (D7.charts.finite.index (D7.native.targetChart a)) (D7.native.arrow a z)) hv.symm
  exact hleft.trans (hslot.trans (h.trans (hright1.trans (hright2.trans hright3)).symm))

def core
    (hsm : ∀ i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn D7.charts.beta i).domain)
    (hcov : ∀ {i j} (A : Arrow x d n S hn D7.charts.beta i j) z,
      z∈A.base.source→∀ v,s j (A.base z) (fderiv ℝ A.base z v)=
        D29.ordinary.family.E A z (s i z v))
    (K : Set (ActualTwoCapAttachment x d S.completion)) (hK : IsCompact K)
    (hsup : ∀ i z,z∈(normalized809Family x d n S hn D7.charts.beta i).domain→
      (normalized809Family x d n S hn D7.charts.beta i).projection z∉K→ s i z=0) :
    Core x d n S hS hAb anchor hn D7 D28 D29 := by
  refine NativeCompactCore.ofFamily (family x d n S hS hAb anchor hn D7 s)
    (family_smooth x d n S hS hAb anchor hn D7 s hsm)
    (P043RotationNativeCompatibility.compatible_of_arrows D7.native D7.laws
      (fun i=>NativeOrdered 4 1 (F i)) (R).toNativeLinearTransport (D29.tensor.ordered_laws 1)
      _ (family_arrow x d n S hS hAb anchor hn D7 D28 D29 s hcov)) K hK ?_ ?_
  · intro i z hz hp
    simp only [family,if_pos hz,hsup (D7.charts.finite.index i) z hz hp,
      ContinuousLinearMap.comp_zero,map_zero]
  · intro i z hz
    exact if_neg hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedCore
