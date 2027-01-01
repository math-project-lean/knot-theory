import P012OutgoingFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013.ASDNormalConventions

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (D20 : GG20Data x d S anchor)


/-- A total coordinate reader which is literally the native inverse posting on
its open full box. All smoothness below is proved on that open box. -/
def nativeBoxCoordinate (a : axisPlane) {r : ℝ} (positive : 0<r)
    (y : Model 4) : axisBox a r := by
  classical
  exact if h : boxFits a r y then boxRestrict y h else boxCenter a positive

theorem nativeBoxCoordinate_post (a : axisPlane) {r : ℝ} (positive : 0<r)
    (y : Model 4) (hy : boxFits a r y) :
    boxPost (nativeBoxCoordinate a positive y)=y := by
  simp only [nativeBoxCoordinate,dif_pos hy]
  exact boxPost_restrict _ _

theorem nativeBoxCoordinate_of_post (a : axisPlane) {r : ℝ} (positive : 0<r)
    (q : axisBox a r) : nativeBoxCoordinate a positive (boxPost q)=q := by
  simp only [nativeBoxCoordinate,dif_pos (boxFits_post q)]
  exact boxRestrict_post _ _

section SmoothDatum
variable {p : Completion.Surface d.disk} {a : axisPlane}
  {ha : a.val∈actualStrictTail S p}
  {X : FullClockedPosting x d n (NeZero.pos n) S p a}
  (A : ChartFrameDatum x d S hS hAb anchor p a ha X)
open scoped InnerProductSpace BigOperators

/-- The same finite-column proof used by the original GG25 joint-smooth
supplier, stated for its underlying datum without choosing another chart. -/
theorem original_datum_joint_smooth_frame_inverse :
    let W := fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ha)
    ∃ (f : Model 4 × V S hS hAb anchor → AdjointModel)
      (g : Model 4 × AdjointModel → V S hS hAb anchor),
      ContDiffOn ℝ ∞ f (W ×ˢ univ) ∧ ContDiffOn ℝ ∞ g (W ×ˢ univ) ∧
      (∀ (q : axisBox a A.r) v,f (boxPost q,v)=fullRealPostingFrame x d S hS hAb anchor A q v) ∧
      ∀ (q : axisBox a A.r) l,g (boxPost q,l)=(fullRealPostingFrame x d S hS hAb anchor A q).symm l := by
  classical
  let W := fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p a.val ha)
  let b := stdOrthonormalBasis ℝ (V S hS hAb anchor)
  let E := fun j y=>actualLocalColourField S hS p a.val y (A.seedIso (b j))
  let f := fun z : Model 4 × V S hS hAb anchor=>∑ j,inner ℝ (b j) z.2 • E j z.1
  let g := fun z : Model 4 × AdjointModel=>∑ j,inner ℝ (E j z.1) z.2 • b j
  have e (j) : ContDiffOn ℝ ∞ (E j) W := fullRealPostingFrame_smooth x d S hS hAb anchor A (b j)
  have seV (j) :
      ContDiffOn ℝ ∞ (fun z : Model 4 × V S hS hAb anchor=>E j z.1) (W ×ˢ univ) :=
    (e j).comp contDiff_fst.contDiffOn (fun _ h=>h.1)
  have seA (j) :
      ContDiffOn ℝ ∞ (fun z : Model 4 × AdjointModel=>E j z.1) (W ×ˢ univ) :=
    (e j).comp contDiff_fst.contDiffOn (fun _ h=>h.1)
  have sf : ContDiffOn ℝ ∞ f (W ×ˢ univ) := by
    apply ContDiffOn.sum; intro j _
    exact (contDiffOn_const.inner ℝ contDiff_snd.contDiffOn).smul (seV j)
  have sg : ContDiffOn ℝ ∞ g (W ×ˢ univ) := by
    apply ContDiffOn.sum; intro j _
    exact ((seA j).inner ℝ contDiff_snd.contDiffOn).smul contDiffOn_const
  refine ⟨f,g,sf,sg,?_,?_⟩
  · intro q v
    let J := fullRealPostingFrame x d S hS hAb anchor A q
    change ∑ j,inner ℝ (b j) v • J (b j)=J v
    simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] using congrArg (fun w=>J w) (b.sum_repr v)
  · intro q l
    let J := fullRealPostingFrame x d S hS hAb anchor A q
    change ∑ j,inner ℝ (J (b j)) l • b j=J.symm l
    have pair (j) : inner ℝ (J (b j)) l=inner ℝ (b j) (J.symm l) := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using J.inner_map_map (b j) (J.symm l)
    simpa only [pair,OrthonormalBasis.repr_apply_apply] using b.sum_repr (J.symm l)
end SmoothDatum

section MatchedSmooth
variable {p₁ p₂ : Completion.Surface d.disk} {a b : axisPlane}
  {ha : a.val∈actualStrictTail S p₁} {hb : b.val∈actualStrictTail S p₂}
  {X : FullClockedPosting x d n (NeZero.pos n) S p₁ a}
  {Y : FullClockedPosting x d n (NeZero.pos n) S p₂ b}
  {A : ChartFrameDatum x d S hS hAb anchor p₁ a ha X}
  {B : ChartFrameDatum x d S hS hAb anchor p₂ b hb Y}
  (M : OutgoingMatchedFrame x d S hS hAb anchor p₁ p₂ a b A B)

/-- A positive subwindow of the same matched frame, retaining the original J,
finite residue and theta, now with its actual smooth-domain certificate. -/
structure OutgoingSmoothSubwindow where
  radius : ℝ
  positive : 0<radius
  le : radius≤M.r
  inside : ∀ q : axisBox a radius,boxPost q∈M.window.W

def OutgoingMatchedFrame.smoothSubwindow :
    OutgoingSmoothSubwindow x d S hS hAb anchor M :=
  Classical.choice (by
    obtain ⟨r,positive,le,inside⟩ := shrink_full_posting_inside_window
      a M.r M.positive M.window.W M.window.isOpen M.window.center
    exact ⟨⟨r,positive,le,inside⟩⟩)

variable (H : OutgoingSmoothSubwindow x d S hS hAb anchor M)

def OutgoingSmoothSubwindow.openDomain : Set (Model 4) :=
  {y | boxFits a H.radius y}

theorem OutgoingSmoothSubwindow.open_domain : IsOpen (H.openDomain x d S hS hAb anchor M) :=
  boxFits_open _ _

theorem OutgoingSmoothSubwindow.center_mem : a.val∈H.openDomain x d S hS hAb anchor M :=
  boxFits_center _ H.positive

def OutgoingSmoothSubwindow.coordinate (y : Model 4) : axisBox a M.r :=
  boxIncl H.le (nativeBoxCoordinate a H.positive y)

theorem OutgoingSmoothSubwindow.coordinate_post (y : Model 4)
    (hy : y∈H.openDomain x d S hS hAb anchor M) :
    boxPost (H.coordinate x d S hS hAb anchor M y)=y :=
  nativeBoxCoordinate_post a H.positive y hy

def OutgoingSmoothSubwindow.sourceFrame (z : Model 4 × V S hS hAb anchor) : AdjointModel :=
  fullRealPostingFrame x d S hS hAb anchor A
    (boxIncl M.le (H.coordinate x d S hS hAb anchor M z.1)) z.2

def OutgoingSmoothSubwindow.targetFrame (z : Model 4 × V S hS hAb anchor) : AdjointModel :=
  fullRealPostingFrame x d S hS hAb anchor B
    (M.theta (H.coordinate x d S hS hAb anchor M z.1)) z.2

def OutgoingSmoothSubwindow.correctedFrame (z : Model 4 × V S hS hAb anchor) : AdjointModel :=
  GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-M.k:ℕ):ZMod n)
    (M.window.J (boxPost (H.coordinate x d S hS hAb anchor M z.1))
      (H.sourceFrame x d S hS hAb anchor M z))

def OutgoingSmoothSubwindow.sourceInverse (z : Model 4 × AdjointModel) : V S hS hAb anchor :=
  (fullRealPostingFrame x d S hS hAb anchor A
    (boxIncl M.le (H.coordinate x d S hS hAb anchor M z.1))).symm z.2

def OutgoingSmoothSubwindow.correctedInverse (z : Model 4 × AdjointModel) : V S hS hAb anchor :=
  (fullRealPostingFrame x d S hS hAb anchor B
    (M.theta (H.coordinate x d S hS hAb anchor M z.1))).symm
      (GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-M.k:ℕ):ZMod n)
        (M.window.J (boxPost (H.coordinate x d S hS hAb anchor M z.1)) z.2))

theorem OutgoingSmoothSubwindow.same_frame :
    H.correctedFrame x d S hS hAb anchor M=H.targetFrame x d S hS hAb anchor M := by
  funext z
  exact M.frame _ _

theorem OutgoingSmoothSubwindow.same_inverse :
    H.correctedInverse x d S hS hAb anchor M=H.sourceInverse x d S hS hAb anchor M := by
  funext z
  exact M.inverse_read x d S hS hAb anchor _ _

/-- Joint smoothness in all four native base variables and in the actual
initial-fibre variable, obtained from the original frame columns. -/
theorem OutgoingSmoothSubwindow.source_joint_smooth :
    ContDiffOn ℝ ∞ (H.sourceFrame x d S hS hAb anchor M)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (H.sourceInverse x d S hS hAb anchor M)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) := by
  obtain ⟨f,g,hf,hg,readF,readG⟩ :=
    original_datum_joint_smooth_frame_inverse x d S hS hAb anchor A
  have inside (y : Model 4) (hy : y∈H.openDomain x d S hS hAb anchor M) :
      y∈fixedNativeBox a.val (actualFlatMetricRadius S hS hAb p₁ a.val ha) := by
    have h := (A.inside (boxIncl M.le (H.coordinate x d S hS hAb anchor M y))).1
    change boxPost (H.coordinate x d S hS hAb anchor M y)∈_ at h
    rw [H.coordinate_post x d S hS hAb anchor M y hy] at h
    exact h
  constructor
  · apply (hf.mono (fun z hz=>⟨inside z.1 hz.1,hz.2⟩)).congr
    intro z hz
    have h := readF (boxIncl M.le (H.coordinate x d S hS hAb anchor M z.1)) z.2
    change f (boxPost (H.coordinate x d S hS hAb anchor M z.1),z.2)=_ at h
    rw [H.coordinate_post x d S hS hAb anchor M z.1 hz.1] at h
    exact h.symm
  · apply (hg.mono (fun z hz=>⟨inside z.1 hz.1,hz.2⟩)).congr
    intro z hz
    have h := readG (boxIncl M.le (H.coordinate x d S hS hAb anchor M z.1)) z.2
    change g (boxPost (H.coordinate x d S hS hAb anchor M z.1),z.2)=_ at h
    rw [H.coordinate_post x d S hS hAb anchor M z.1 hz.1] at h
    exact h.symm

local instance p012SmoothModelEndNormedGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance p012SmoothModelEndNormedSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace

/-- The signed actual gauge applied to the actual frame is C∞ on a positive
full neighbourhood of the seam. Equality then gives the same C∞ target-frame
composite, without any smoothness assumption about the chosen theta. -/
theorem OutgoingSmoothSubwindow.matched_joint_smooth :
    ContDiffOn ℝ ∞ (H.correctedFrame x d S hS hAb anchor M)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (H.targetFrame x d S hS hAb anchor M)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (H.correctedInverse x d S hS hAb anchor M)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (H.sourceInverse x d S hS hAb anchor M)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) := by
  have src := H.source_joint_smooth x d S hS hAb anchor M
  have gauge : ContDiffOn ℝ ∞
      (fun z : Model 4 × V S hS hAb anchor=>M.window.J z.1)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) := by
    apply M.window.smoothJ.comp contDiff_fst.contDiffOn
    intro z hz
    have h := H.inside (nativeBoxCoordinate a H.positive z.1)
    rw [nativeBoxCoordinate_post a H.positive z.1 hz.1] at h
    exact h
  have raw :=
    (GG26.originalFiniteIsometry S.bundle (S.atlas.charts p₂) ((n-M.k:ℕ):ZMod n)).contDiff.comp_contDiffOn
      (gauge.clm_apply src.1)
  have corrected : ContDiffOn ℝ ∞ (H.correctedFrame x d S hS hAb anchor M)
      (H.openDomain x d S hS hAb anchor M ×ˢ univ) := by
    apply raw.congr
    intro z hz
    unfold OutgoingSmoothSubwindow.correctedFrame
    rw [H.coordinate_post x d S hS hAb anchor M z.1 hz.1]
    rfl
  refine ⟨corrected,?_,?_,src.2⟩
  · rw [← H.same_frame x d S hS hAb anchor M]
    exact corrected
  · rw [H.same_inverse x d S hS hAb anchor M]
    exact src.2

/-- Consequently every finite mixed derivative below is the derivative of
actual C∞ functions at every native full-box point, including its axis. -/
theorem OutgoingSmoothSubwindow.all_native_frame_jets
    (order : ℕ) (q : axisBox a H.radius) (v : V S hS hAb anchor) :
    ContDiffAt ℝ ∞ (H.correctedFrame x d S hS hAb anchor M) (boxPost q,v) ∧
    ContDiffAt ℝ ∞ (H.targetFrame x d S hS hAb anchor M) (boxPost q,v) ∧
    iteratedFDeriv ℝ order (H.correctedFrame x d S hS hAb anchor M) (boxPost q,v)=
      iteratedFDeriv ℝ order (H.targetFrame x d S hS hAb anchor M) (boxPost q,v) := by
  have smooth := H.matched_joint_smooth x d S hS hAb anchor M
  have neigh : (H.openDomain x d S hS hAb anchor M ×ˢ (univ : Set (V S hS hAb anchor)))∈𝓝 (boxPost q,v) :=
    ((H.open_domain x d S hS hAb anchor M).prod isOpen_univ).mem_nhds
      ⟨boxFits_post q,mem_univ _⟩
  refine ⟨smooth.1.contDiffAt neigh,smooth.2.1.contDiffAt neigh,?_⟩
  rw [H.same_frame x d S hS hAb anchor M]

theorem OutgoingSmoothSubwindow.all_native_inverse_jets
    (order : ℕ) (q : axisBox a H.radius) (l : AdjointModel) :
    ContDiffAt ℝ ∞ (H.correctedInverse x d S hS hAb anchor M) (boxPost q,l) ∧
    ContDiffAt ℝ ∞ (H.sourceInverse x d S hS hAb anchor M) (boxPost q,l) ∧
    iteratedFDeriv ℝ order (H.correctedInverse x d S hS hAb anchor M) (boxPost q,l)=
      iteratedFDeriv ℝ order (H.sourceInverse x d S hS hAb anchor M) (boxPost q,l) := by
  have smooth := H.matched_joint_smooth x d S hS hAb anchor M
  have neigh : (H.openDomain x d S hS hAb anchor M ×ˢ (univ : Set AdjointModel))∈𝓝 (boxPost q,l) :=
    ((H.open_domain x d S hS hAb anchor M).prod isOpen_univ).mem_nhds
      ⟨boxFits_post q,mem_univ _⟩
  refine ⟨smooth.2.2.1.contDiffAt neigh,smooth.2.2.2.contDiffAt neigh,?_⟩
  rw [H.same_inverse x d S hS hAb anchor M]

/-- At an actual native point, the C∞ target expression is precisely the
same originally matched frame evaluated along the retained theta. -/
theorem OutgoingSmoothSubwindow.targetFrame_read
    (q : axisBox a H.radius) (v : V S hS hAb anchor) :
    H.targetFrame x d S hS hAb anchor M (boxPost q,v)=
      fullRealPostingFrame x d S hS hAb anchor B (M.theta (boxIncl H.le q)) v := by
  unfold OutgoingSmoothSubwindow.targetFrame OutgoingSmoothSubwindow.coordinate
  rw [nativeBoxCoordinate_of_post]

theorem OutgoingSmoothSubwindow.sourceInverse_read
    (q : axisBox a H.radius) (l : AdjointModel) :
    H.sourceInverse x d S hS hAb anchor M (boxPost q,l)=
      (fullRealPostingFrame x d S hS hAb anchor A (boxIncl (H.le.trans M.le) q)).symm l := by
  unfold OutgoingSmoothSubwindow.sourceInverse OutgoingSmoothSubwindow.coordinate
  rw [nativeBoxCoordinate_of_post]
  rfl

end MatchedSmooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OutgoingMatchedFrame.smoothSubwindow
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OutgoingSmoothSubwindow.all_native_frame_jets
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P012Original.OutgoingSmoothSubwindow.all_native_inverse_jets
