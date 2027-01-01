import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
import SC221030ActualGluedNativeExteriorV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC22R1

section Native
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

/-- Literal value conjugation of the original real-tangent, complex-valued forms. -/
def conjugateRaw (k : ℕ) (a : PointForms (M := M) I k) : PointForms (M := M) I k :=
  fun p => Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (a p)

def conjugateCoefficient (k : ℕ) :
    (E [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ) :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin k)
    Complex.conjCLE.toContinuousLinearMap

theorem nativeCoordinate_conjugate (k : ℕ) (a : PointForms (M := M) I k)
    (p : M) (z : E) :
    nativeCoordinate I k (conjugateRaw I k a) p z =
      conjugateCoefficient k (nativeCoordinate I k a p z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem conjugateRaw_smooth (k : ℕ) (a : NativeSmooth (M := M) I k) :
    conjugateRaw I k a.val ∈ NativeSmooth (M := M) I k := by
  intro p
  have h := (conjugateCoefficient (E := E) k).contDiff.comp_contDiffOn (a.property p)
  apply h.congr
  intro z _
  exact nativeCoordinate_conjugate I k a.val p z

def conjugateNative (k : ℕ) (a : NativeSmooth (M := M) I k) :
    NativeSmooth (M := M) I k :=
  ⟨conjugateRaw I k a.val, conjugateRaw_smooth I k a⟩

@[simp] theorem conjugateNative_zero (k : ℕ) :
    conjugateNative (M := M) I k 0 = 0 := by
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change starRingEnd ℂ (0 : ℂ) = 0
  exact map_zero _

theorem conjugateNative_involutive (k : ℕ) (a : NativeSmooth (M := M) I k) :
    conjugateNative I k (conjugateNative I k a) = a := by
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change starRingEnd ℂ (starRingEnd ℂ (a.val p v)) = a.val p v
  exact star_star _
end Native

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def conjugateFilled (k : ℕ) (a : OmegaF x d n hn k) : OmegaF x d n hn k := by
  letI := capFilledChartedSpace x d n hn
  exact conjugateNative (𝓡∂4) k a

def conjugateBoundary (k : ℕ) (a : OmegaB x d n hn k) : OmegaB x d n hn k := by
  letI := GC01.actualBoundaryChartedSpace x d n hn
  exact conjugateNative 𝓘(ℝ,Fin 3 → ℝ) k a

theorem trace_conjugate (k : ℕ) (a : OmegaF x d n hn k) :
    tangentialTrace x d n hn k (conjugateFilled x d n hn k a) =
      conjugateBoundary x d n hn k (tangentialTrace x d n hn k a) := by
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

def conjugateRelative (k : ℕ) (a : Erel x d n hn k) : Erel x d n hn k :=
  ⟨conjugateFilled x d n hn k a.val, by
    change tangentialTrace x d n hn k (conjugateFilled x d n hn k a.val) = 0
    rw [trace_conjugate]
    have ha : tangentialTrace x d n hn k a.val = 0 := a.property
    rw [ha]
    letI := GC01.actualBoundaryChartedSpace x d n hn
    exact conjugateNative_zero _ k⟩

theorem affineReadback_conjugate (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (a : OmegaF x d n hn k)
    (alpha : IF01.Coordinates m → (IF01.Coordinates m) [⋀^Fin k]→L[ℝ] ℂ)
    (ha : ActualAffineReadback x d n hn m k s a alpha) :
    ActualAffineReadback x d n hn m k s (conjugateFilled x d n hn k a)
      (fun z => conjugateCoefficient k (alpha z)) := by
  letI := capFilledChartedSpace x d n hn
  intro p U hU f hf hsrc hread z hz hzU
  have h := ha p U hU f hf hsrc hread z hz hzU
  apply ContinuousAlternatingMap.ext
  intro v
  change starRingEnd ℂ (alpha z v) = _
  rw [h]
  rfl

#print axioms conjugateNative
#print axioms conjugateRelative
#print axioms affineReadback_conjugate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22Deck
