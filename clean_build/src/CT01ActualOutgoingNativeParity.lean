import CT01ActualOutgoingCapPolarFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingNativeParity
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane
open CT01ActualOutgoingCapPolarFrame

def seifertChartCol (e : SC) (z : S) : Plane →L[ℝ] Plane :=
  mfderiv boundaryModel I2 (e.extend boundaryModel) z
theorem trueChartChain (e f : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hf : f ∈ (sourceCapSurface x).core.orientation.charts) (z : S) (hz : z ∈ e.source ∩ f.source) :
    let y := (e.extend boundaryModel) z
    0 < LinearMap.det (transitionDerivative e f y).toLinearMap ∧
    ∀ v, seifertChartCol x f z v = transitionDerivative e f y (seifertChartCol x e z v) := by
  let O := (sourceCapSurface x).core.orientation
  let U := e.source ∩ f.source
  let E := e.extend boundaryModel
  let F := f.extend boundaryModel
  let D := boundaryModel.extendCoordChange e f
  have op : IsOpen U := e.open_source.inter f.open_source
  have hu : U ∈ 𝓝 z := op.mem_nhds hz
  have hE {p : S} (hp : p ∈ e.source) : p ∈ E.source := by simpa only [E,OpenPartialHomeomorph.extend_source] using hp
  have hF {p : S} (hp : p ∈ f.source) : p ∈ F.source := by simpa only [F,OpenPartialHomeomorph.extend_source] using hp
  have ds (p : S) (hp : p ∈ U) : E p ∈ D.source := by
    refine ⟨E.map_source (hE hp.1),?_⟩
    change E.symm (E p) ∈ F.source
    rw [E.left_inv (hE hp.1)]; exact hF hp.2
  have eq : (F : S → Plane) =ᶠ[𝓝 z] (D ∘ E) := by
    filter_upwards [hu] with p hp
    change F p = F (E.symm (E p))
    rw [E.left_inv (hE hp.1)]
  have d1 : ContDiffOn ℝ ∞ D D.source := boundaryModel.contDiffOn_extendCoordChange (O.smooth he) (O.smooth hf)
  have du : MDifferentiableWithinAt I2 I2 D D.source (E z) :=
    ((contMDiffOn_iff_contDiffOn.mpr d1) _ (ds z hz)).mdifferentiableWithinAt (by simp)
  have de : MDifferentiableAt boundaryModel I2 E z := (OpenPartialHomeomorph.contMDiffAt_extend (O.smooth he) hz.1).mdifferentiableAt (by simp)
  have chain := mfderivWithin_comp z du de.mdifferentiableWithinAt ds (op.uniqueMDiffOn z hz)
  rw [mfderivWithin_of_mem_nhds hu,mfderivWithin_of_mem_nhds hu] at chain
  have hd : (mfderivWithin I2 I2 D D.source (E z) : Plane →L[ℝ] Plane) = transitionDerivative e f (E z) := mfderivWithin_eq_fderivWithin
  rw [hd] at chain
  have eq' := eq.mfderiv_eq (I:=boundaryModel) (I':=I2)
  refine ⟨O.positive e he f hf (E z) (ds z hz),?_⟩
  intro v
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) (eq'.trans chain)
def clockBack (t : capAttachmentTimeOpen x d) (q : ℝ×ℝ) : ℝ × capAttachmentTimeOpen x d :=
by
  classical
  exact (q.1,if h : q.2 ∈ capAttachmentTimeOpen x d then ⟨q.2,h⟩ else t)
theorem clockBack_clock (t : capAttachmentTimeOpen x d) (p : ℝ × capAttachmentTimeOpen x d) :
    clockBack x d t (pairClock x d p) = p := by
  rcases p with ⟨a,b⟩; simp [clockBack,pairClock,b.property]
theorem clockBack_smoothAt (t : capAttachmentTimeOpen x d) (q : ℝ×ℝ) (hq : q.2 ∈ capAttachmentTimeOpen x d) :
    ContMDiffAt RP J ∞ (clockBack x d t) q := by
  let h : ℝ×ℝ → capAttachmentTimeOpen x d := fun w => (clockBack x d t w).2
  have hs : ContMDiffAt RP 𝓘(ℝ,ℝ) ∞ h q := by
    apply (ContMDiffAt.subtypeVal_comp_iff _ _ _).mp
    apply ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff (n:=∞) q).congr_of_eventuallyEq
    filter_upwards [((capAttachmentTimeOpen x d).isOpen.preimage continuous_snd).mem_nhds hq] with w hw
    change w.2 ∈ capAttachmentTimeOpen x d at hw
    simp [h,clockBack,hw]
  exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff (n:=∞) q).prodMk hs
theorem clockedVelocity_continuousAt (F : ℝ × capAttachmentTimeOpen x d → V2)
    (p : ℝ × capAttachmentTimeOpen x d) (v : ℝ×ℝ) (h : ContMDiffAt J I2 ∞ F p) :
    ContinuousAt (fun q => mfderiv J I2 F q v) p := by
  let B := clockBack x d p.2
  let A := F ∘ B
  let C := pairClock x d
  have hb : ContMDiffAt RP J ∞ B (C p) := clockBack_smoothAt x d p.2 _ p.2.property
  have hp : B (C p) = p := clockBack_clock x d p.2 p
  have ha : ContDiffAt ℝ ∞ A (C p) := contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt J I2 ∞ F (B (C p)) by rwa [hp]).comp _ hb)
  have hc : ContMDiff J RP ∞ C := (pairClock_model x d p).1
  have fe : F = A ∘ C := funext (fun q => congrArg F (clockBack_clock x d p.2 q).symm)
  have hh : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ A (C q) :=
    hc.continuous.continuousAt.eventually ((ha.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp) |>.mono (fun _ hz => hz.differentiableAt (by simp)))
  have he : (fun q => mfderiv J I2 F q v) =ᶠ[𝓝 p] (fun q => fderiv ℝ A (C q) v) := by
    filter_upwards [hh] with q hq
    rw [fe,mfderiv_comp q (mdifferentiableAt_iff_differentiableAt.mpr hq) ((hc q).mdifferentiableAt (by simp))]
    change mfderiv RP I2 A (C q) (mfderiv J RP C q v) = _
    rw [(pairClock_model x d q).2 v]
    exact congrArg (fun L : (ℝ×ℝ) →L[ℝ] V2 => L v) (show mfderiv RP I2 A (C q) = fderiv ℝ A (C q) from mfderiv_eq_fderiv)
  have hr : ContinuousAt (fun q => fderiv ℝ A (C q) v) p :=
    ((ha.fderiv_right (m:=0) (by simp)).continuousAt.comp hc.continuous.continuousAt).clm_apply continuousAt_const
  exact hr.congr_of_eventuallyEq he
def capAngleRaw (p : ℝ × capAttachmentTimeOpen x d) : S := (literalOuterAngleCap x d G p).val
theorem capAngleRaw_smooth : ContMDiff J boundaryModel ∞ (capAngleRaw x d G) :=
  contMDiff_subtype_val.comp (literalOuterAngleCap_smooth x d G)
def angleChartMap (e : SC) : ℝ × capAttachmentTimeOpen x d → Plane := (e.extend boundaryModel) ∘ capAngleRaw x d G
def swapAxes : Plane →L[ℝ] ℝ×ℝ := LinearMap.toContinuousLinearMap {
  toFun := fun z => (z 1,z 0)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }
def angleChartMatrix (e : SC) (p : ℝ × capAttachmentTimeOpen x d) : Plane →L[ℝ] Plane :=
  (mfderiv J I2 (angleChartMap x d G e) p).comp swapAxes
def angleChartDensity (e : SC) (p : ℝ × capAttachmentTimeOpen x d) : ℝ :=
  LinearMap.det (angleChartMatrix x d G e p).toLinearMap
theorem angleChartMatrix_at (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source) :
    angleChartMatrix x d G e p = (seifertChartCol x e (capAngleRaw x d G p)).comp
      ((mfderiv J boundaryModel (capAngleRaw x d G) p).comp swapAxes) := by
  unfold angleChartMatrix angleChartMap seifertChartCol
  rw [mfderiv_comp p ((OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hp).mdifferentiableAt (by simp)) ((capAngleRaw_smooth x d G p).mdifferentiableAt (by simp))]
  rfl
theorem angleChartDensity_cont (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source) :
    ContinuousAt (angleChartDensity x d G e) p := by
  have hf : ContMDiffAt J I2 ∞ (angleChartMap x d G e) p :=
    (OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hp).comp p (capAngleRaw_smooth x d G p)
  have col (v : Plane) (i : Fin 2) : ContinuousAt (fun q => (angleChartMatrix x d G e q v) i) p :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i) : Plane →L[ℝ] ℝ).continuous.continuousAt.comp (clockedVelocity_continuousAt x d _ p (swapAxes v) hf)
  unfold angleChartDensity
  simp_rw [det_eq_coordinate_formula]
  exact ((col _ _).mul (col _ _)).sub ((col _ _).mul (col _ _))
theorem angleChartDensity_change (e f : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hf : f ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source ∩ f.source) :
    ∃ r > (0:ℝ), angleChartDensity x d G f p = r * angleChartDensity x d G e p := by
  let T := transitionDerivative e f ((e.extend boundaryModel) (capAngleRaw x d G p))
  obtain ⟨pos,eq⟩ := trueChartChain x e f he hf _ hp
  refine ⟨LinearMap.det T.toLinearMap,pos,?_⟩
  have ec : angleChartMatrix x d G f p = T.comp (angleChartMatrix x d G e p) := by
    rw [angleChartMatrix_at x d G e he p hp.1, angleChartMatrix_at x d G f hf p hp.2]
    ext1 v; exact eq _
  unfold angleChartDensity
  rw [ec]; exact LinearMap.det_comp _ _
theorem angleChartDensity_nonzero (P : GP01Data x d G) (e : SC)
    (he : e ∈ (sourceCapSurface x).core.orientation.charts) (p : ℝ × capAttachmentTimeOpen x d)
    (hp : capAngleRaw x d G p ∈ e.source) : angleChartDensity x d G e p ≠ 0 := by
  let c := literalOuterAngleCap x d G
  let a : outgoingParameterOpen x d → S := Subtype.val
  have inj1 : Injective (mfderiv boundaryModel boundaryModel a (c p)) :=
    (Manifold.IsSmoothEmbedding.of_opens (I:=boundaryModel) (n:=∞) (outgoingParameterOpen x d)).isImmersion.mfderiv_injective (by simp) (c p)
  have inj2 : Injective (mfderiv J boundaryModel c p) := (literalOuterAngleCap_bijective x d G P p).1
  have ha : MDifferentiableAt boundaryModel boundaryModel a (c p) :=
    (show ContMDiffAt boundaryModel boundaryModel ∞ a (c p) from contMDiff_subtype_val (c p)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt J boundaryModel c p :=
    (literalOuterAngleCap_smooth x d G p).mdifferentiableAt (by simp)
  have chain : mfderiv J boundaryModel (a ∘ c) p =
      (mfderiv boundaryModel boundaryModel a (c p)).comp (mfderiv J boundaryModel c p) :=
    mfderiv_comp p ha hc
  have hr : Injective (mfderiv J boundaryModel (capAngleRaw x d G) p) := by
    change Injective (mfderiv J boundaryModel (a ∘ c) p)
    rw [chain]
    exact inj1.comp inj2
  have es : e ∈ IsManifold.maximalAtlas boundaryModel 1 S := by
    apply IsManifold.maximalAtlas_subset_of_le (n:=∞) (by simp)
    exact (sourceCapSurface x).core.orientation.smooth he
  have ec : Injective (seifertChartCol x e (capAngleRaw x d G p)) := (isInvertible_mfderiv_extend es hp).injective
  have sw : Injective swapAxes := by
    intro a b h
    change ((a 1,a 0):ℝ×ℝ) = (b 1,b 0) at h
    ext i; fin_cases i
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  have hi : Injective (angleChartMatrix x d G e p) := by
    rw [angleChartMatrix_at x d G e he p hp]
    exact ec.comp (hr.comp sw)
  exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
def anglePositiveLocus : Set (ℝ × capAttachmentTimeOpen x d) :=
  {p | ∃ e ∈ (sourceCapSurface x).core.orientation.charts,
    capAngleRaw x d G p ∈ e.source ∧ 0 < angleChartDensity x d G e p}
theorem anglePositive_iff (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source) :
    p ∈ anglePositiveLocus x d G ↔ 0 < angleChartDensity x d G e p := by
  refine ⟨?_,fun h => ⟨e,he,hp,h⟩⟩
  rintro ⟨f,hf,hs,hpos⟩
  obtain ⟨r,hr,eq⟩ := angleChartDensity_change x d G f e hf he p ⟨hs,hp⟩
  rw [eq]; exact mul_pos hr hpos
theorem outgoingAngleUniformSign (P : GP01Data x d G) :
    ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∀ (p : ℝ × capAttachmentTimeOpen x d) (e : SC),
      e ∈ (sourceCapSurface x).core.orientation.charts → capAngleRaw x d G p ∈ e.source →
      0 < r * angleChartDensity x d G e p := by
  let T := anglePositiveLocus x d G
  let := realAngleCylinder_preconnected x d
  have hcl : IsClopen T := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_mem_nhds.mpr
      intro p hp
      obtain ⟨e,he,hs⟩ := (sourceCapSurface x).core.orientation.covers (capAngleRaw x d G p)
      have ht : angleChartDensity x d G e p < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => hp ((anglePositive_iff x d G e he p hs).mpr h))) (angleChartDensity_nonzero x d G P e he p hs)
      have h₁ := (angleChartDensity_cont x d G e he p hs).eventually (eventually_lt_nhds ht)
      have h₂ := (capAngleRaw_smooth x d G).continuous.continuousAt.eventually (e.open_source.mem_nhds hs)
      filter_upwards [h₁,h₂] with q hq hmem
      exact fun ht => (not_lt_of_ge hq.le) ((anglePositive_iff x d G e he q hmem).mp ht)
    · apply isOpen_iff_mem_nhds.mpr
      intro p hp
      obtain ⟨e,he,hs,hpos⟩ := hp
      have h₁ := (angleChartDensity_cont x d G e he p hs).eventually (eventually_gt_nhds hpos)
      have h₂ := (capAngleRaw_smooth x d G).continuous.continuousAt.eventually (e.open_source.mem_nhds hs)
      filter_upwards [h₁,h₂] with q hq hmem
      exact (anglePositive_iff x d G e he q hmem).mpr hq
  by_cases h : T.Nonempty
  · refine ⟨1,Or.inl rfl,?_⟩
    intro p e he hs; rw [one_mul]
    apply (anglePositive_iff x d G e he p hs).mp
    change p ∈ T; rw [hcl.eq_univ h]; trivial
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro p e he hs
    have hn : ¬ 0 < angleChartDensity x d G e p := fun hp => h ⟨p,(anglePositive_iff x d G e he p hs).mpr hp⟩
    have ht := lt_of_le_of_ne (le_of_not_gt hn) (angleChartDensity_nonzero x d G P e he p hs)
    simp [ht]
#print axioms trueChartChain
#print axioms angleChartDensity_cont
#print axioms angleChartDensity_change
#print axioms outgoingAngleUniformSign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOutgoingNativeParity
