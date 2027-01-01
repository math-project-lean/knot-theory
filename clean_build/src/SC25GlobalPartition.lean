import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09

/-! Finite-partition globalization on the original filled carrier.  This
internal uniqueness lemma will be applied to the actual SC22 evaluation,
with its local cube comparison proved separately. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open Manifold Set MeasureTheory
open scoped Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SC01 SC09

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "IF" => 𝓡∂ 4
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance : ∀ k, AddCommGroup (Vf k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (Vf k) := filledMods x d n hn

/-- Degree four has zero tangential trace on the original three-dimensional
boundary, independently of the chosen top form. -/
theorem top_trace_zero (a : OmegaF x d n hn 4) :
    tangentialTrace x d n hn 4 a = 0 := by
  apply Subtype.ext
  funext p
  exact finiteForm_degree_vanish (E := Fin 3 → ℝ) (by simp) _

/-- The identity inclusion of original top forms into the original relative
kernel. This changes neither the form nor its orientation. -/
def topRelative : OmegaF x d n hn 4 →ₗ[ℂ] Erel x d n hn 4 where
  toFun a := ⟨a, top_trace_zero x d n hn a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem topRelative_val (a : OmegaF x d n hn 4) :
    (topRelative x d n hn a).val = a := rfl

@[simp] theorem topRelative_relative (a : Erel x d n hn 4) :
    topRelative x d n hn a.val = a := Subtype.ext rfl

/-- Compactly chart-supported agreement determines a top-form functional
on the fixed compact filled manifold.  The proof uses the very same finite
smooth cut as the original TF construction. -/
theorem top_functional_from_local_chart
    (L : Erel x d n hn 4 →ₗ[ℂ] ℂ) :
    letI := capFilledChartedSpace x d n hn
    (∀ (p : Fc) (a : Erel x d n hn 4) (K : Set Fc),
      IsCompact K → K ⊆ (extChartAt IF p).source →
      (∀ y ∉ K, a.val.val y = 0) →
      L a = ∫ z in (extChartAt IF p).target,
        filledSignedCoefficient x d n hn p a.val z) →
    ∀ (a : Erel x d n hn 4), L a = actualTF x d n hn a.val := by
  classical
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capFilled_compactSpace x d n hn
  letI := capFilled_t2Space x d n
  intro hlocal a
  let cut := selectedCommonCut x d n hn
  let w : cut.1 → OmegaF x d n hn 4 := fun i =>
    smoothWeight IF 4 (cut.2.weight i) (cut.2.smooth i) a.val
  have hsum : ∑ i, w i = a.val := by
    apply native_smoothPartition_decompose IF 4 cut.2.weight cut.2.smooth
    intro p
    simpa only [finsum_eq_sum_of_fintype] using cut.2.sumsToOne p (Set.mem_univ p)
  have hterm : ∀ i, L (topRelative x d n hn (w i)) = actualTF x d n hn (w i) := by
    intro i
    let p := termCenter x d n hn (cut.2.label i)
    let K := tsupport (cut.2.weight i)
    have hK : IsCompact K := (isClosed_tsupport _).isCompact
    have hSource : K ⊆ (extChartAt IF p).source :=
      (cut.2.subordinate i).trans (termCenter_source x d n hn (cut.2.label i))
    have hzero : ∀ y ∉ K, (w i).val y = 0 := by
      intro y hy
      exact pointWeight_zero_off_support IF 4 (cut.2.weight i) a.val.val y hy
    exact (hlocal p (topRelative x d n hn (w i)) K hK hSource hzero).trans
      (actualTF_supported_chart x d n hn p (w i) K hK hSource hzero).symm
  calc
    L a = L (topRelative x d n hn (∑ i, w i)) := by
      rw [hsum, topRelative_relative]
    _ = ∑ i, L (topRelative x d n hn (w i)) := by rw [map_sum, map_sum]
    _ = ∑ i, actualTF x d n hn (w i) := Finset.sum_congr rfl (fun i _ => hterm i)
    _ = actualTF x d n hn (∑ i, w i) := (map_sum _ _ _).symm
    _ = actualTF x d n hn a.val := congrArg (actualTF x d n hn) hsum

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
