import KnotHolonomy.ContractRevision20261125.P003.BoundaryEndColour
import KnotHolonomy.ContractRevision20261125.P003.BoundaryReflectionColour

/-! The actual full-axis transition already supplied by S.atlas.overlap,
in the original Hilbert colour model. Constant Weyl corrections implement
the orientation signs of the derived native lifts; all four branch pairs
retain smoothness and the same literal physical-fibre readback. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualColourTransition
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace CompatibleCover ASDSectors ASDAdjoint
open BoundaryAdjointModel BoundaryEndColour BoundaryReflectionColour

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def branchColour (reverse : Bool) : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  if reverse then weylColour else LinearIsometryEquiv.refl ℝ HilbertSU2

def correctedModel (reverse : Bool) : AdjointModel ≃ₗᵢ[ℝ] HilbertSU2 :=
  modelIdentification.val.trans (branchColour reverse)

theorem correctedModel_apply (reverse : Bool) (v : AdjointModel) :
    correctedModel reverse v = branchColour reverse (modelIdentification.val v) := rfl

theorem branchColour_signedDeck (reverse : Bool) (n ell : ℕ) (k : ℤ) (v : HilbertSU2) :
    branchColour reverse
      (gaugeLinear (deckGauge ell (deckCircle n (if reverse then -k else k))) v) =
      gaugeLinear (deckGauge ell (deckCircle n k)) (branchColour reverse v) := by
  cases reverse with
  | false => rfl
  | true =>
    change weylColour (gaugeLinear (deckGauge ell (deckCircle n (-k))) v) =
      gaugeLinear (deckGauge ell (deckCircle n k)) (weylColour v)
    rw [BoundaryAtlasColourIsotropy.deckCircle_neg]
    exact weylColour_deckGauge_inv ell (deckCircle n k) v

theorem correctedModel_signedIsotropy (E : FramedSU2Bundle.{u} d G)
    {n : ℕ} {omega : ℝ} (C : OrbifoldChart E n omega) (reverse : Bool)
    (k : ℤ) (v : AdjointModel) :
    correctedModel reverse (C.isotropy (if reverse then -k else k) v) =
      gaugeLinear (deckGauge C.ell (deckCircle n k)) (correctedModel reverse v) := by
  rw [correctedModel_apply, BoundaryAtlasColourIsotropy.hilbert_isotropy]
  exact branchColour_signedDeck reverse n C.ell k (modelIdentification.val v)

/-- Honest linear operator adapter, with possibly different constant branch
corrections in the source and target. -/
def transitionAdapter (sourceReverse targetReverse : Bool) :
    (AdjointModel →L[ℝ] AdjointModel) →L[ℝ] (HilbertSU2 →L[ℝ] HilbertSU2) :=
  ((correctedModel sourceReverse).toContinuousLinearEquiv.arrowCongr
    (correctedModel targetReverse).toContinuousLinearEquiv).toContinuousLinearMap

def actualTransition (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    {C C' : OrbifoldChart E n omega} (F : OrbifoldTransition E C C')
    (sourceReverse targetReverse : Bool) (z : Model 4) : HilbertSU2 ≃ₗᵢ[ℝ] HilbertSU2 :=
  (correctedModel sourceReverse).symm.trans
    ((F.linear z).trans (correctedModel targetReverse))

theorem actualTransition_apply (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    {C C' : OrbifoldChart E n omega} (F : OrbifoldTransition E C C')
    (sourceReverse targetReverse : Bool) (z : Model 4) (v : HilbertSU2) :
    actualTransition E F sourceReverse targetReverse z v =
      correctedModel targetReverse (F.linear z ((correctedModel sourceReverse).symm v)) := rfl

theorem actualTransition_smooth (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    {C C' : OrbifoldChart E n omega} (F : OrbifoldTransition E C C')
    (sourceReverse targetReverse : Bool) :
    ContDiffOn ℝ ∞
      (fun z => (actualTransition E F sourceReverse targetReverse z).toContinuousLinearEquiv.toContinuousLinearMap)
      F.change.source := by
  have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := AdjointModel →L[ℝ] AdjointModel)
    (F := HilbertSU2 →L[ℝ] HilbertSU2) (n := ∞)
    (transitionAdapter sourceReverse targetReverse)
  have h := hc.comp_contDiffOn F.linear_smooth
  convert h using 1
  funext z
  rfl

theorem actualTransition_inverse_smooth (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    {C C' : OrbifoldChart E n omega} (F : OrbifoldTransition E C C')
    (sourceReverse targetReverse : Bool) :
    ContDiffOn ℝ ∞
      (fun z => (actualTransition E F sourceReverse targetReverse z).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      F.change.source := by
  have hc := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := AdjointModel →L[ℝ] AdjointModel)
    (F := HilbertSU2 →L[ℝ] HilbertSU2) (n := ∞)
    (transitionAdapter targetReverse sourceReverse)
  have h := hc.comp_contDiffOn F.linear_inverse_smooth
  convert h using 1
  funext z
  rfl

def correctedAtlasColour (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    (C : OrbifoldChart E n omega) (reverse : Bool)
    (z : OffAxisSource (G := G) n C.chart) :
    Fiber E (coverPoint n C.chart z) ≃ₗᵢ[ℝ] HilbertSU2 :=
  (C.fiberIsometry z).trans (correctedModel reverse)

/-- The unchanged physical adjoint fibre is transported, including the
literal equality cast that occurs in the original atlas transition. -/
theorem actualTransition_readback (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    {C C' : OrbifoldChart E n omega} (F : OrbifoldTransition E C C')
    (sourceReverse targetReverse : Bool)
    (z : OffAxisSource (G := G) n C.chart) (w : OffAxisSource (G := G) n C'.chart)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val)
    (hbase : coverPoint n C'.chart w = coverPoint n C.chart z)
    (T : Fiber E (coverPoint n C.chart z)) :
    actualTransition E F sourceReverse targetReverse z.val
      (correctedAtlasColour E C sourceReverse z T) =
      correctedAtlasColour E C' targetReverse w (adjointFiberCast E hbase.symm T) := by
  change correctedModel targetReverse
    (F.linear z.val ((correctedModel sourceReverse).symm
      (correctedModel sourceReverse (C.fiberIsometry z T)))) =
    correctedModel targetReverse (C'.fiberIsometry w (adjointFiberCast E hbase.symm T))
  rw [LinearIsometryEquiv.symm_apply_apply, adjointFiberCast_apply,
    F.actual_transition z w hz hw hbase T]

theorem correctedAtlasColour_deck (E : FramedSU2Bundle.{u} d G)
    {n : ℕ} {omega : ℝ} (C : OrbifoldChart E n omega) (reverse : Bool) (k : ℤ)
    (z w : OffAxisSource (G := G) n C.chart)
    (hw : w.val = deckCoordinates n (if reverse then -k else k) z.val)
    (hbase : coverPoint n C.chart w = coverPoint n C.chart z)
    (T : Fiber E (coverPoint n C.chart z)) :
    correctedAtlasColour E C reverse w (adjointFiberCast E hbase.symm T) =
      gaugeLinear (deckGauge C.ell (deckCircle n k)) (correctedAtlasColour E C reverse z T) := by
  change correctedModel reverse (C.fiberIsometry w (adjointFiberCast E hbase.symm T)) = _
  rw [adjointFiberCast_apply,C.deck_fibers (if reverse then -k else k) z w hw hbase T]
  exact correctedModel_signedIsotropy E C reverse k (C.fiberIsometry z T)

theorem actualTransition_norm (E : FramedSU2Bundle.{u} d G) {n : ℕ} {omega : ℝ}
    {C C' : OrbifoldChart E n omega} (F : OrbifoldTransition E C C')
    (sourceReverse targetReverse : Bool) (z : Model 4) (v : HilbertSU2) :
    ‖actualTransition E F sourceReverse targetReverse z v‖ = ‖v‖ :=
  (actualTransition E F sourceReverse targetReverse z).norm_map v

#print axioms correctedAtlasColour_deck
#print axioms actualTransition_smooth
#print axioms actualTransition_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualColourTransition
