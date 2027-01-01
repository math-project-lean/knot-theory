import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryTransitionTangent
import KnotHolonomy.ContractRevision20261114.ActualCapComplexLinearDifferential030
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

/-- Native complex-valued alternating forms on the real tangent fibers. -/
abbrev PointForms (k : ℕ) := (p : M) → TangentSpace I p [⋀^Fin k]→L[ℝ] ℂ

def nativeCoordinate (k : ℕ) (a : PointForms (M := M) I k) (p : M) (z : E) :
    E [⋀^Fin k]→L[ℝ] ℂ :=
  let e := extChartAt I p
  (a (e.symm z)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ,E) I e.symm (range I) z ∘SL
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

@[simp] theorem nativeCoordinate_zero (k : ℕ) (p : M) :
    nativeCoordinate I k 0 p = 0 := rfl
@[simp] theorem nativeCoordinate_add (k : ℕ) (a b : PointForms (M := M) I k) (p : M) :
    nativeCoordinate I k (a+b) p = nativeCoordinate I k a p + nativeCoordinate I k b p := rfl
@[simp] theorem nativeCoordinate_smul (k : ℕ) (c : ℂ) (a : PointForms (M := M) I k) (p : M) :
    nativeCoordinate I k (c • a) p = c • nativeCoordinate I k a p := rfl

def NativeSmooth (k : ℕ) : Submodule ℂ (PointForms (M := M) I k) where
  carrier := {a | ∀ p : M, ContDiffOn ℝ ∞ (nativeCoordinate I k a p) (extChartAt I p).target}
  zero_mem' := fun p => by rw [nativeCoordinate_zero]; exact contDiffOn_const
  add_mem' := fun ha hb p => by rw [nativeCoordinate_add]; exact (ha p).add (hb p)
  smul_mem' := fun c a ha p => by
    rw [nativeCoordinate_smul]
    exact contDiffOn_const.smul (ha p)

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
variable (J : ModelWithCorners ℝ E' H')

def rawPullback (f : N → M) (k : ℕ) :
    PointForms (M := M) I k →ₗ[ℂ] PointForms (M := N) J k where
  toFun a p := (a (f p)).compContinuousLinearMap (mfderiv J I f p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace
open GC01

abbrev Filled (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) := CapFilledCarrier x d n
abbrev Boundary (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :=
  ↥(actualBoundary x d n hn)

abbrev OmegaF (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (k : ℕ) :=
  letI := capFilledChartedSpace x d n hn
  NativeSmooth (M := Filled x d n) (𝓡∂ 4) k

abbrev OmegaB (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (k : ℕ) :=
  letI := actualBoundaryChartedSpace x d n hn
  NativeSmooth (M := Boundary x d n hn) (𝓘(ℝ,Fin 3 → ℝ)) k

def rawTangentialTrace (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) (k : ℕ) :=
  letI := capFilledChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  rawPullback (𝓡∂ 4) (𝓘(ℝ,Fin 3 → ℝ)) (Subtype.val : Boundary x d n hn → Filled x d n) k

#print axioms OmegaF
#print axioms OmegaB
#print axioms rawTangentialTrace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
