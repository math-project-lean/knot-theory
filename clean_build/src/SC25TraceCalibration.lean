import SC25CalibrationPositive
import SC25TopDimensionForms

universe uRaw36

/-! The only globalization needed for the original trace comparison:
one genuinely nonzero supported calibration and the original Stokes law.
The cohomological dimension theorem is proved on the original carriers. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open Set Function Manifold Topology Filter MeasureTheory
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 SC09

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k : Type) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k : Type) := filledMods x d n hn
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

/-- The actual native tangent fibers have dimension four. -/
theorem every_top_relative_closed (a : Erel x d n hn 4) : dRel x d n hn 4 a = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  exact finiteForm_degree_vanish (E := E4)
    (by simp [E4, finrank_euclideanSpace_fin]) _

def topCycle (a : Erel x d n hn 4) : Cycles (dRel x d n hn) 4 :=
  ⟨a, every_top_relative_closed x d n hn a⟩

/-- No new integral is introduced: this is exactly the original TF
restricted along the actual relative kernel's inclusion. -/
def originalTopTrace : Erel x d n hn 4 →ₗ[ℂ] ℂ :=
  (actualTF x d n hn).comp (Erel x d n hn 4).subtype

theorem originalTopTrace_exact (H : Erel x d n hn 3) :
    originalTopTrace x d n hn (dRel x d n hn 3 H) = 0 := by
  change actualTF x d n hn (dFilled x d n hn 3 H.val) = 0
  rw [actualGlobalBoundaryStokes]
  have hH : tangentialTrace x d n hn 3 H.val = 0 := H.property
  rw [hH, map_zero]

variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

/-- A local geometric calibration in a single interior neighborhood
suffices for every actual relative top form. All exactness, nonzero,
and dimension claims are discharged here from their original proofs. -/
theorem topEvaluation_eq_originalTrace_of_supported_calibration
    (p : Fc) (hp : p ∉ GC01.actualBoundary x d n hn) (U : Set Fc) (hU : U ∈ 𝓝 p) :
    letI := capFilledChartedSpace x d n hn
    (∀ (a : OmegaF x d n hn 4) (K : Set Fc),
      IsCompact K → K ⊆ U → K ⊆ (extChartAt IF p).source →
      (∀ y ∉ K, a.val y = 0) →
      topEvaluation x d n hn raw (topRelative x d n hn a) = actualTF x d n hn a) →
    ∀ (a : Erel x d n hn 4),
      topEvaluation x d n hn raw a = actualTF x d n hn a.val := by
  letI := capFilledChartedSpace x d n hn
  intro hlocal a
  obtain ⟨u, K, hK, hKU, hKS, hu0, hupos⟩ :=
    exists_supported_topForm_trace_pos x d n hn p hp U hU
  have huEq := hlocal u K hK hKU hKS hu0
  have hu : topEvaluation x d n hn raw (topRelative x d n hn u) ≠ 0 := by
    rw [huEq]
    intro h
    rw [h] at hupos
    exact (lt_irrefl 0) hupos
  exact (topFunctional_eq_of_calibration x d n hn raw
    (originalTopTrace x d n hn) (originalTopTrace_exact x d n hn)
    (topCycle x d n hn (topRelative x d n hn u)) hu huEq.symm
    (topCycle x d n hn a)).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
