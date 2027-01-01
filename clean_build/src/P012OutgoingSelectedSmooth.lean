import P012OutgoingSelectedFrame
import P012OutgoingSmoothJets

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
universe u
variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} [NeZero n]
  {hS : S.GeometryConditions} {hAb : AbelianBoundary S}
  {hPositive : PositiveNormalConvention S} {anchor : Circle}
  {D20 : GG20Data x d S anchor}
  {T : TruePhysicalFrameChart x d S hS hAb anchor}
  {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ} {β : ℝ}
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)

private theorem full_clock_resize {a : axisPlane} {r R : ℝ} (le : r≤R)
    (q : axisBox a r) (j : ℕ) :
    (physicalFullPositive n (NeZero.pos n))^[j] (boxIncl le q)=
      boxIncl le ((physicalFullPositive n (NeZero.pos n))^[j] q) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl

def SelectedOutgoingGG25Match.nativeOpenBox : Set (Model 4) :=
  {y | boxFits T.a Q.radius y}

theorem SelectedOutgoingGG25Match.nativeOpenBox_isOpen : IsOpen Q.nativeOpenBox :=
  boxFits_open _ _

/-- The actual selected physical frame, read in its certified original fibre
coordinates. The total extension is used only on the specified open full box. -/
def SelectedOutgoingGG25Match.nativeActualFrame
    (z : Model 4 × V S hS hAb anchor) : AdjointModel :=
  let q := nativeBoxCoordinate T.a Q.positive z.1
  Q.fibreCoordinates q (Q.actualFrame q z.2)

def SelectedOutgoingGG25Match.nativeActualInverse
    (z : Model 4 × AdjointModel) : V S hS hAb anchor :=
  let q := nativeBoxCoordinate T.a Q.positive z.1
  (Q.actualFrame q).symm ((Q.fibreCoordinates q).symm z.2)

theorem SelectedOutgoingGG25Match.nativeActualFrame_read
    (q : axisBox T.a Q.radius) (v : V S hS hAb anchor) :
    Q.nativeActualFrame (boxPost q,v)=Q.fibreCoordinates q (Q.actualFrame q v) := by
  unfold SelectedOutgoingGG25Match.nativeActualFrame
  rw [nativeBoxCoordinate_of_post]

theorem SelectedOutgoingGG25Match.nativeActualInverse_read
    (q : axisBox T.a Q.radius) (l : AdjointModel) :
    Q.nativeActualInverse (boxPost q,l)=(Q.actualFrame q).symm ((Q.fibreCoordinates q).symm l) := by
  unfold SelectedOutgoingGG25Match.nativeActualInverse
  rw [nativeBoxCoordinate_of_post]

/-- The signed finite action in Q expresses the selected frame and its inverse
through the original fixed GG25 datum. Thus both are jointly smooth in all four
base variables and the complete fibre variable on the same full open box. -/
theorem SelectedOutgoingGG25Match.native_actual_joint_smooth :
    ContDiffOn ℝ ∞ Q.nativeActualFrame (Q.nativeOpenBox ×ˢ univ) ∧
    ContDiffOn ℝ ∞ Q.nativeActualInverse (Q.nativeOpenBox ×ˢ univ) := by
  let rho := Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action (Q.residue:ZMod n))
  let G := GG26.originalFiniteIsometry S.bundle (S.atlas.charts T.p) (Q.residue:ZMod n)
  have read (q : axisBox T.a Q.radius) (v : V S hS hAb anchor) :
      G (fullRealPostingFrame x d S hS hAb anchor T.A (boxIncl Q.leFrame q) (rho.symm v))=
        fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate q) v := by
    have h := Q.sameSeedAction q (rho.symm v)
    change G (fullRealPostingFrame x d S hS hAb anchor T.A (boxIncl Q.leFrame q) (rho.symm v)) = fullRealPostingFrame x d S hS hAb anchor T.A
      ((physicalFullPositive n (NeZero.pos n))^[Q.residue] (boxIncl Q.leFrame q)) (rho (rho.symm v)) at h
    rw [rho.apply_symm_apply,full_clock_resize Q.leFrame q Q.residue] at h
    exact h
  have readInv (q : axisBox T.a Q.radius) (l : AdjointModel) :
      rho ((fullRealPostingFrame x d S hS hAb anchor T.A (boxIncl Q.leFrame q)).symm (G.symm l))=
        (fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate q)).symm l := by
    apply (fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate q)).injective
    rw [LinearIsometryEquiv.apply_symm_apply,←read q]
    simp only [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨f,j,hf,hj,fread,jread⟩ :=
    original_datum_joint_smooth_frame_inverse x d S hS hAb anchor T.A
  have inside (y : Model 4) (hy : y∈Q.nativeOpenBox) :
      y∈fixedNativeBox T.a.val (actualFlatMetricRadius S hS hAb T.p T.a.val T.strict) := by
    have h := (T.A.inside (boxIncl Q.leFrame (nativeBoxCoordinate T.a Q.positive y))).1
    change boxPost (nativeBoxCoordinate T.a Q.positive y)∈_ at h
    rw [nativeBoxCoordinate_post T.a Q.positive y hy] at h
    exact h
  have sf : ContDiffOn ℝ ∞ (fun z : Model 4 × V S hS hAb anchor=>G (f (z.1,rho.symm z.2)))
      (Q.nativeOpenBox ×ˢ univ) :=
    G.contDiff.comp_contDiffOn
      (hf.comp (contDiff_fst.prodMk (rho.symm.contDiff.comp contDiff_snd)).contDiffOn
        (fun z hz=>⟨inside z.1 hz.1,mem_univ _⟩))
  have si : ContDiffOn ℝ ∞ (fun z : Model 4 × AdjointModel=>rho (j (z.1,G.symm z.2)))
      (Q.nativeOpenBox ×ˢ univ) :=
    rho.contDiff.comp_contDiffOn
      (hj.comp (contDiff_fst.prodMk (G.symm.contDiff.comp contDiff_snd)).contDiffOn
        (fun z hz=>⟨inside z.1 hz.1,mem_univ _⟩))
  constructor
  · apply sf.congr
    intro z hz
    let q := nativeBoxCoordinate T.a Q.positive z.1
    have hp : boxPost (boxIncl Q.leFrame q)=z.1 := nativeBoxCoordinate_post T.a Q.positive z.1 hz.1
    have hfread := fread (boxIncl Q.leFrame q) (rho.symm z.2)
    rw [hp] at hfread
    change Q.fibreCoordinates q (Q.actualFrame q z.2)=_
    rw [Q.actual_frame_coordinates q z.2]
    change fullRealPostingFrame x d S hS hAb anchor T.A (Q.coordinate q) z.2=_
    rw [←read q z.2,←hfread]
  · apply si.congr
    intro z hz
    let q := nativeBoxCoordinate T.a Q.positive z.1
    have hp : boxPost (boxIncl Q.leFrame q)=z.1 := nativeBoxCoordinate_post T.a Q.positive z.1 hz.1
    have hjread := jread (boxIncl Q.leFrame q) (G.symm z.2)
    rw [hp] at hjread
    change (Q.actualFrame q).symm ((Q.fibreCoordinates q).symm z.2)=_
    rw [Q.actual_inverse_coordinates q z.2,←readInv q z.2,←hjread]

/-- These are actual smooth frame/inverse jets at every point of the selected
full box, including its axis. No differentiability of an arbitrary posting is
being assumed. -/
theorem SelectedOutgoingGG25Match.native_actual_smooth_at
    (q : axisBox T.a Q.radius) (v : V S hS hAb anchor) (l : AdjointModel) :
    ContDiffAt ℝ ∞ Q.nativeActualFrame (boxPost q,v) ∧
    ContDiffAt ℝ ∞ Q.nativeActualInverse (boxPost q,l) := by
  have h := Q.native_actual_joint_smooth
  exact ⟨h.1.contDiffAt ((Q.nativeOpenBox_isOpen.prod isOpen_univ).mem_nhds ⟨boxFits_post q,mem_univ _⟩),
    h.2.contDiffAt ((Q.nativeOpenBox_isOpen.prod isOpen_univ).mem_nhds ⟨boxFits_post q,mem_univ _⟩)⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.SelectedOutgoingGG25Match.native_actual_joint_smooth
