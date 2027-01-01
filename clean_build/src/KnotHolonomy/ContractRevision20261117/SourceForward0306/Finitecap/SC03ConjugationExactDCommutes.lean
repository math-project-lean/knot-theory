import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ExteriorPostcomposeComplex
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114
open ActualCapInteriorProductForms075 ActualCapComplexGlobalD029 ActualCapComplexLinearDifferential030
open SC02

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "I4" => 𝓘(ℝ,E4)
local notation "Forms" => capComplexSmoothSubmodule x d n hn
local notation "C" => sc02Chart x d n hn

local notation "J" => Complex.conjCLE.toContinuousLinearMap

def retainedConj (k : ℕ) (a : Forms k) : Forms k := by
  refine ⟨fun p => (J).compContinuousAlternatingMap (a.val p),?_⟩
  intro p
  exact (postmapAltCLM J k).contDiff.comp_contDiffOn (retainedCoordinate_smooth x d n hn k a p)

theorem retainedConj_coordinate (k : ℕ) (a : Forms k) (p : M) :
    retainedCoordinate x d n hn k (retainedConj x d n hn k a) p =
      postmapAltCLM J k ∘ retainedCoordinate x d n hn k a p := rfl

theorem retainedConj_involution (k : ℕ) (a : Forms k) :
    retainedConj x d n hn k (retainedConj x d n hn k a) = a := by
  apply Subtype.ext
  funext p
  ext v
  change star (star (a.val p v)) = a.val p v
  exact star_star _

theorem retainedConj_support (k : ℕ) (a : Forms k) :
    retainedSupport x d n hn k (retainedConj x d n hn k a) = retainedSupport x d n hn k a := by
  unfold retainedSupport
  congr 1
  ext p
  change (J).compContinuousAlternatingMap (a.val p) ≠ 0 ↔ a.val p ≠ 0
  constructor
  · intro h hz
    apply h
    rw [hz]
    ext v
    change J 0 = 0
    exact map_zero _
  · intro h hz
    apply h
    ext v
    have he := congrArg (fun B : CAM k => B v) hz
    change J (a.val p v) = 0 at he
    exact Complex.conjCLE.injective (he.trans (map_zero J).symm)

theorem retainedD_conj (k : ℕ) (a : Forms k) :
    capComplexDLinear x d n hn k (retainedConj x d n hn k a) =
      retainedConj x d n hn (k+1) (capComplexDLinear x d n hn k a) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  apply Subtype.ext
  funext p
  let e := chartAt E4 p
  let z := e p
  let F := ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap ∘SL mfderiv I4 I4 e p)
  change (extDerivWithin (retainedCoordinate x d n hn k (retainedConj x d n hn k a) p)
      e.target z).compContinuousLinearMap F =
    (J).compContinuousAlternatingMap
      ((extDerivWithin (retainedCoordinate x d n hn k a p) e.target z).compContinuousLinearMap F)
  have hz : z ∈ e.target := e.map_source (mem_chart_source E4 p)
  have hd : DifferentiableWithinAt ℝ (retainedCoordinate x d n hn k a p) e.target z :=
    (retainedCoordinate_smooth x d n hn k a p).differentiableOn (by simp) z hz
  rw [retainedConj_coordinate,extDerivWithin_postmap J k _ _ _ hd (e.open_target.uniqueDiffWithinAt hz)]
  rfl

#print axioms retainedConj_involution
#print axioms retainedConj_support
#print axioms retainedD_conj
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
