import P037SelectedCoefficientRegularity

/-! Actual composition and relative comparison of genuine normalized
original native arrows. These are real smooth maps on their true open
incidence domains, including every ramification axis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalNativeArrows
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
universe u
local instance (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : TopologicalSpace
      (KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} {hn : 0<n} {β : ℝ}
  {i j k : Normalized809Index x d n S}

/-- True composition of smooth native arrows; no selected-arrow choice is
introduced and the projection equality is proved on the actual overlap. -/
def compose (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β j k) :
    Arrow x d n S hn β i k where
  base := A.base.trans B.base
  smooth := B.smooth.comp (A.smooth.mono (fun _ h => h.1)) (fun _ h => h.2)
  smooth_inverse := A.smooth_inverse.comp
    (B.smooth_inverse.mono (fun _ h => h.1)) (fun _ h => h.2)
  source := fun _ h => A.source h.1
  target := fun _ h => B.target h.1
  projection := by
    intro y hy
    change (normalized809Family x d n S hn β k).projection (B.base (A.base y)) = _
    exact (B.projection (A.base y) hy.2).trans (A.projection y hy.1)

/-- For cap-to-SOURCE lifts A and B, this is a SOURCE-to-SOURCE arrow.
Thus only the original SOURCE section law is needed to compare their reads. -/
def relative (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β i k) :
    Arrow x d n S hn β j k := compose A.inverse B

theorem relative_mem (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β i k)
    (y : E4) (hA : y∈A.base.source) (hB : y∈B.base.source) :
    A.base y∈(relative A B).base.source := by
  refine ⟨A.base.map_source hA,?_⟩
  change A.base.symm (A.base y)∈B.base.source
  rw [A.base.left_inv hA]
  exact hB

theorem relative_apply (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β i k)
    (y : E4) (hA : y∈A.base.source) :
    (relative A B).base (A.base y)=B.base y := by
  change B.base (A.base.symm (A.base y))=B.base y
  rw [A.base.left_inv hA]

theorem relative_coefficient (D : Family x d n S hn β)
    (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β i k)
    (y : E4) (hA : y∈A.base.source) (hB : y∈B.base.source) :
    D.E B y=(D.E A y).trans (D.E (relative A B) (A.base y)) := by
  apply D.compose A (relative A B) B _ y hB hA (relative_mem A B y hA hB)
  intro z _hzB hzA _hzC
  exact (relative_apply A B z hzA).symm

/-- Equality on the actual open overlap yields the full derivative chain
rule. No derivative of a coarse branched projection is taken. -/
theorem relative_derivative (A : Arrow x d n S hn β i j) (B : Arrow x d n S hn β i k)
    (y : E4) (hA : y∈A.base.source) (hB : y∈B.base.source) :
    fderiv ℝ B.base y = (fderiv ℝ (relative A B).base (A.base y)).comp
      (fderiv ℝ A.base y) := by
  have he : B.base =ᶠ[𝓝 y] (relative A B).base ∘ A.base := by
    filter_upwards [A.base.open_source.mem_nhds hA] with z hz
    exact (relative_apply A B z hz).symm
  have da : DifferentiableAt ℝ A.base y :=
    (A.smooth.contDiffAt (A.base.open_source.mem_nhds hA)).differentiableAt (by simp)
  have dc : DifferentiableAt ℝ (relative A B).base (A.base y) :=
    ((relative A B).smooth.contDiffAt
      ((relative A B).base.open_source.mem_nhds (relative_mem A B y hA hB))).differentiableAt (by simp)
  exact (he.fderiv_eq (𝕜:=ℝ)).trans (fderiv_comp y dc da)

/-- Algebraic cancellation of the genuine relative coefficient. -/
theorem inverseCoefficient_read_eq (EA EB EC : ModelMap) (hcomp : EB=EA.trans EC)
    (v w : AdjointModel) (hread : w=EC v) : EA.symm v=EB.symm w := by
  apply EB.injective
  rw [EB.apply_symm_apply,hcomp]
  change EC (EA (EA.symm v))=w
  rw [EA.apply_symm_apply]
  exact hread.symm

#print axioms compose
#print axioms relative_coefficient
#print axioms relative_derivative
#print axioms inverseCoefficient_read_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalNativeArrows
