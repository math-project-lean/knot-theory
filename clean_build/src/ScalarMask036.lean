import LocalSmooth036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11900
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Matrix
namespace Knot036.Harmonic
open Knot036.Chart
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261029
open ActualCoulombCoefficientLocalization
open ActualVariableCoulombWeakGain
open ActualFrozenCoulombWeakGain
open KnotHolonomy.ContractRevision20261030
open ActualAllFiniteLocalSmoothRepresentative
open ActualOrdinaryCoulombFiniteOrderGain
open ActualOffAxisCoulombLocalGain
open ActualCoulombCoordinateSymbol
open ActualLocalWeakPartialRegularity
open ActualOrdinaryCoulombWeakJetStep
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus
open ActualOrdinaryCoulombJetCommutation

private theorem mask_scalar_mem (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    MemLp (fun z => (b z) ^ 2) ⊤ (volume : Measure Plane) := by
  have hSquare : Continuous (fun z => (b z) ^ 2) := hb.continuous.pow 2
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport b) from hc).exists_bound_of_continuousOn
    (f := fun z => (b z) ^ 2) hSquare.continuousOn
  refine memLp_top_of_bound hSquare.aestronglyMeasurable (max M 0) (Eventually.of_forall ?_)
  intro z
  by_cases hz : z ∈ tsupport b
  · exact (hM z hz).trans (le_max_left M 0)
  · have hZero : b z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), norm_zero]
    exact le_max_right M (0 : ℝ)

private def mask_scalar (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    Lp ℝ ⊤ (volume : Measure Plane) :=
  (mask_scalar_mem b hb hc).toLp _

def mask (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) :
    LocalL2 →L[ℝ] LocalL2 :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Fibre →L[ℝ] Fibre).holderL
    (volume : Measure Plane) ⊤ 2 2 (mask_scalar b hb hc)

theorem mask_read (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (v : LocalL2) :
    (mask b hb hc v : Plane → Fibre) =ᵐ[volume] (fun z => (b z) ^ 2 • v z) := by
  have hHolder : (mask b hb hc v : Plane → Fibre) =ᵐ[volume]
      (fun z => mask_scalar b hb hc z • v z) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Fibre →L[ℝ] Fibre).coeFn_holder
      (r := 2) (mask_scalar b hb hc) v
  have hScalar : (mask_scalar b hb hc : Plane → ℝ) =ᵐ[volume] (fun z => (b z) ^ 2) :=
    (mask_scalar_mem b hb hc).coeFn_toLp
  exact hHolder.trans (hScalar.mono (fun z hz => congrArg (fun c : ℝ => c • v z) hz))

theorem mask_test {U : Set Plane} (hu : IsOpen U) (b : Plane → ℝ) (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport b) (hs : tsupport b ⊆ U) (v : LocalL2) (f : Plane → Fibre)
    (h : representedHere U v f) :
    TestIn U (fun z => (b z) ^ 2 • f z) ∧
      mask b hb hc v = bin (fun z => (b z) ^ 2 • f z) := by
  let g : Plane → Fibre := fun z => (b z) ^ 2 • f z
  have hOff (z : Plane) (hz : z ∉ tsupport b) : g z = 0 := by
    have hZero : b z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [g, hZero]
  have hSupp : tsupport g ⊆ tsupport b := by
    apply closure_minimal _ (isClosed_tsupport b)
    intro z hz
    by_contra hout
    exact hz (hOff z hout)
  have hSmooth : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport b
    · exact (hb.pow 2).contDiffAt.smul (h.1.contDiffAt (hu.mem_nhds (hs hz)))
    · apply (contDiffAt_const (c := (0 : Fibre))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      change (b y) ^ 2 • f y = 0
      simp [show b y = 0 from hy]
  have hTest : TestIn U g :=
    ⟨hSmooth, hc.of_isClosed_subset (isClosed_tsupport g) hSupp, hSupp.trans hs⟩
  refine ⟨hTest, Lp.ext ?_⟩
  have hRep : ∀ᵐ z ∂(volume : Measure Plane), z ∈ U → v z = f z :=
    ae_imp_of_ae_restrict h.2
  filter_upwards [mask_read b hb hc v, hTest.rep, hRep] with z hm hg hv
  refine (hm.trans (?_ : (b z) ^ 2 • v z = g z)).trans hg.symm
  by_cases hz : z ∈ U
  · exact congrArg (fun t : Fibre => (b z) ^ 2 • t) (hv hz)
  · have hZero : b z = 0 := image_eq_zero_of_notMem_tsupport (fun hzb => hz (hs hzb))
    simp [g, hZero]

#print axioms mask
#print axioms mask_read
#print axioms mask_test

end Knot036.Harmonic
end
