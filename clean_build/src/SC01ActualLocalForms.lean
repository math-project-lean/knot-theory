import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualRelative
import DR01ActualLocalGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

open SC01

section PullbackComposition

variable {E H M E' H' N E'' H'' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [TopologicalSpace P] [ChartedSpace H'' P] [FiniteDimensional ℝ E'']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
  (L : ModelWithCorners ℝ E'' H'')
  [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold L ∞ P]
  {f : N → M} {g : P → N}

/-- Composition for SC01's original pullback, proved from the manifold chain rule. -/
theorem nativeSmoothPullback_comp
    (hf : ContMDiff J I ∞ f) (hg : ContMDiff L J ∞ g) (k : ℕ) :
    (nativeSmoothPullback J L hg k).comp (nativeSmoothPullback I J hf k) =
      nativeSmoothPullback I L (hf.comp hg) k := by
  ext a : 1
  apply Subtype.ext
  funext p
  ext v
  change a.val (f (g p))
      ((mfderiv J I f (g p)) ∘ ((mfderiv L J g p) ∘ v)) =
    a.val ((f ∘ g) p) ((mfderiv L I (f ∘ g) p) ∘ v)
  rw [mfderiv_comp p (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))]
  rfl

end PullbackComposition

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open GC01

section ActualOpenForms

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => Filled x d n
local notation "B" => Boundary x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IB" => 𝓘(ℝ, Fin 3 → ℝ)

/-- SC01's original smooth alternating forms, restricted to an open subset
of the original filled manifold, with its inherited charted space. -/
abbrev localForms (V : TopologicalSpace.Opens F) (k : ℕ) :=
  letI := capFilledChartedSpace x d n hn
  NativeSmooth (M := V) IF k

abbrev localBoundaryForms (V : TopologicalSpace.Opens F) (k : ℕ) :=
  letI := actualBoundaryChartedSpace x d n hn
  NativeSmooth (M := actualOpenBoundary x d n hn V) IB k

def localD (V : TopologicalSpace.Opens F) (k : ℕ) :
    localForms x d n hn V k →ₗ[ℂ] localForms x d n hn V (k + 1) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeD IF k

def localBoundaryD (V : TopologicalSpace.Opens F) (k : ℕ) :
    localBoundaryForms x d n hn V k →ₗ[ℂ]
      localBoundaryForms x d n hn V (k + 1) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeD IB k

def localTrace (V : TopologicalSpace.Opens F) (k : ℕ) :
    localForms x d n hn V k →ₗ[ℂ] localBoundaryForms x d n hn V k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeSmoothPullback IF IB (localBoundaryInclusion_smooth x d n hn V) k

theorem localTrace_chain (V : TopologicalSpace.Opens F) (k : ℕ) :
    (localBoundaryD x d n hn V k).comp (localTrace x d n hn V k) =
      (localTrace x d n hn V (k + 1)).comp (localD x d n hn V k) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  exact nativeD_pullback IF IB (localBoundaryInclusion_smooth x d n hn V) k

theorem localD_sq (V : TopologicalSpace.Opens F) (k : ℕ) :
    (localD x d n hn V (k + 1)).comp (localD x d n hn V k) = 0 := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  exact nativeD_sq (M := V) IF k

/-- Restriction of the original SC01 filled forms, using its original pullback. -/
def restrictFilled (V : TopologicalSpace.Opens F) (k : ℕ) :
    OmegaF x d n hn k →ₗ[ℂ] localForms x d n hn V k := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback IF IF contMDiff_subtype_val k

def restrictBoundary (V : TopologicalSpace.Opens F) (k : ℕ) :
    OmegaB x d n hn k →ₗ[ℂ] localBoundaryForms x d n hn V k := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeSmoothPullback IB IB contMDiff_subtype_val k

theorem restrictFilled_chain (V : TopologicalSpace.Opens F) (k : ℕ) :
    (localD x d n hn V k).comp (restrictFilled x d n hn V k) =
      (restrictFilled x d n hn V (k + 1)).comp (dFilled x d n hn k) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  exact nativeD_pullback IF IF contMDiff_subtype_val k

theorem restrictBoundary_chain (V : TopologicalSpace.Opens F) (k : ℕ) :
    (localBoundaryD x d n hn V k).comp (restrictBoundary x d n hn V k) =
      (restrictBoundary x d n hn V (k + 1)).comp (dBoundary x d n hn k) := by
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  exact nativeD_pullback IB IB contMDiff_subtype_val k

/-- Restriction preserves the very same tangential trace. -/
theorem localTrace_restrict (V : TopologicalSpace.Opens F) (k : ℕ) :
    (localTrace x d n hn V k).comp (restrictFilled x d n hn V k) =
      (restrictBoundary x d n hn V k).comp (tangentialTrace x d n hn k) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  change (nativeSmoothPullback IF IB (localBoundaryInclusion_smooth x d n hn V) k).comp
      (nativeSmoothPullback IF IF contMDiff_subtype_val k) =
    (nativeSmoothPullback IB IB contMDiff_subtype_val k).comp
      (nativeSmoothPullback IF IB (actualBoundary_inclusion_smooth x d n hn) k)
  rw [nativeSmoothPullback_comp, nativeSmoothPullback_comp]

abbrev localRelative (V : TopologicalSpace.Opens F) (k : ℕ) :=
  LinearMap.ker (localTrace x d n hn V k)

def localRelativeD (V : TopologicalSpace.Opens F) (k : ℕ) :
    localRelative x d n hn V k →ₗ[ℂ] localRelative x d n hn V (k + 1) :=
  relativeD (V := fun k => (localForms x d n hn V k : Type))
    (W := fun k => (localBoundaryForms x d n hn V k : Type)) (localD x d n hn V) (localBoundaryD x d n hn V)
    (localTrace x d n hn V) (localTrace_chain x d n hn V) k

theorem localRelativeD_underlying (V : TopologicalSpace.Opens F) (k : ℕ)
    (a : localRelative x d n hn V k) :
    (localRelativeD x d n hn V k a).val = localD x d n hn V k a.val := rfl

theorem localRelativeD_sq (V : TopologicalSpace.Opens F) (k : ℕ) :
    (localRelativeD x d n hn V (k + 1)).comp (localRelativeD x d n hn V k) = 0 :=
  relativeD_square (V := fun k => (localForms x d n hn V k : Type))
    (W := fun k => (localBoundaryForms x d n hn V k : Type)) (localD x d n hn V) (localBoundaryD x d n hn V)
    (localTrace x d n hn V) (localTrace_chain x d n hn V) (localD_sq x d n hn V) k

def restrictRelative (V : TopologicalSpace.Opens F) (k : ℕ) :
    Erel x d n hn k →ₗ[ℂ] localRelative x d n hn V k :=
  ((restrictFilled x d n hn V k).comp (Erel x d n hn k).subtype).codRestrict
    (localRelative x d n hn V k) (fun a => by
      change localTrace x d n hn V k (restrictFilled x d n hn V k a.val) = 0
      rw [show localTrace x d n hn V k (restrictFilled x d n hn V k a.val) =
          restrictBoundary x d n hn V k (tangentialTrace x d n hn k a.val) from
        LinearMap.congr_fun (localTrace_restrict x d n hn V k) a.val]
      rw [show tangentialTrace x d n hn k a.val = 0 from a.property, map_zero])

theorem restrictRelative_chain (V : TopologicalSpace.Opens F) (k : ℕ) :
    (localRelativeD x d n hn V k).comp (restrictRelative x d n hn V k) =
      (restrictRelative x d n hn V (k + 1)).comp (dRel x d n hn k) := by
  ext a : 1
  apply Subtype.ext
  exact LinearMap.congr_fun (restrictFilled_chain x d n hn V k) a.val

/-- Relative degree-zero forms vanish at every point of the same actual face. -/
theorem localRelative_zero_on_boundary (V : TopologicalSpace.Opens F)
    (a : localRelative x d n hn V 0) (b : actualOpenBoundary x d n hn V) :
    letI := capFilledChartedSpace x d n hn
    ∀ v : Fin 0 → TangentSpace IF (localBoundaryInclusion x d n hn V b),
      a.val.val (localBoundaryInclusion x d n hn V b) v = 0 := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  intro v
  have h : localTrace x d n hn V 0 a.val = 0 := a.property
  have hp := congrArg
    (fun w : localBoundaryForms x d n hn V 0 => w.val b (fun i => Fin.elim0 i)) h
  change a.val.val (localBoundaryInclusion x d n hn V b)
    ((mfderiv IB IF (localBoundaryInclusion x d n hn V) b) ∘ (fun i => Fin.elim0 i)) = 0 at hp
  convert hp using 1
  exact congrArg (a.val.val (localBoundaryInclusion x d n hn V b)) (Subsingleton.elim _ _)

/-- The pointwise degree-zero form of the same trace-zero condition. -/
theorem localRelative_zero_of_mem_boundary (V : TopologicalSpace.Opens F)
    (a : localRelative x d n hn V 0) (p : V)
    (hp : p.val ∈ actualBoundary x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ∀ v : Fin 0 → TangentSpace IF p, a.val.val p v = 0 := by
  let := capFilledChartedSpace x d n hn
  intro v
  exact localRelative_zero_on_boundary x d n hn V a
    ⟨⟨p.val, hp⟩, p.property⟩ v

theorem localForms_outOfRange (V : TopologicalSpace.Opens F) (k : ℕ)
    (hk : 4 < k) (a : localForms x d n hn V k) : a = 0 := by
  apply Subtype.ext
  funext p
  exact finiteForm_degree_vanish (E := E4)
    (by simpa [E4, finrank_euclideanSpace_fin] using hk) (a.val p)

end ActualOpenForms



#print axioms nativeSmoothPullback_comp
#print axioms restrictRelative_chain
#print axioms localRelative_zero_on_boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
