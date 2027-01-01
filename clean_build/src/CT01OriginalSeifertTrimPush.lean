import CT01OriginalOutgoingPositiveLoopCollar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
open Set Function Filter Topology Manifold
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSeifertTrimPush
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryParameter SourceActualCapBoundaryTube
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01CurrentOutgoingPhysicalProductCollar
open KnotHolonomy.Geometry.SurfaceLocalGeometry
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "F" => (sourceCapSurface x).core.carrier
local notation "O" => outgoingParameterOpen x d
local notation "T" => capAttachmentTimeOpen x d

def coordLowerPush (c : ℝ) (hc : c < capCollarWidth x d) : C(CapCollarSource x d, CapCollarSource x d) :=
  ⟨fun p => (p.1,⟨max c p.2.val,p.2.property.1.trans (le_max_right _ _),
    max_le hc.le p.2.property.2⟩),
    continuous_fst.prodMk ((continuous_const.max (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩

def fullSeifertLowerPush (c : ℝ) (hc : c < capCollarWidth x d) (p : F) : F := by
  classical
  let E := (capIntrinsicCollar x d).toOpenPartialHomeomorph
  exact if p ∈ E.target then E (coordLowerPush x d c hc (E.symm p)) else p

private theorem lowerPush_eq_on_chart (c : ℝ) (hc : c < capCollarWidth x d)
    (p : CapCollarSource x d) (hp : p.2.val < capCollarWidth x d) :
    fullSeifertLowerPush x d c hc (capCollarParameter x d p) =
      capCollarParameter x d (coordLowerPush x d c hc p) := by
  classical
  let E := (capIntrinsicCollar x d).toOpenPartialHomeomorph
  change p ∈ E.source at hp
  change fullSeifertLowerPush x d c hc (E p) = _
  unfold fullSeifertLowerPush
  have h : E p ∈ E.target := E.map_source hp
  change (if E p ∈ E.target then E (coordLowerPush x d c hc (E.symm (E p))) else E p) =
    E (coordLowerPush x d c hc p)
  simp only [h,ite_true,E.left_inv hp]

private theorem lowerPush_continuous (c : ℝ) (hc : c < capCollarWidth x d) :
    Continuous (fullSeifertLowerPush x d c hc) := by
  classical
  let E := (capIntrinsicCollar x d).toOpenPartialHomeomorph
  let f := coordLowerPush x d c hc
  let K : Set (CapCollarSource x d) := {p | p.2.val ≤ c}
  have hK : IsCompact K := (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
  have hKS : K ⊆ E.source := fun _ hp => lt_of_le_of_lt hp hc
  have hClosed : IsClosed (E '' K) := (hK.image_of_continuousOn (E.continuousOn.mono hKS)).isClosed
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases ht : p ∈ E.target
  · have he := E.map_target ht
    have hclock : (E.symm p).2.val < capCollarWidth x d := he
    have hs : f (E.symm p) ∈ E.source := max_lt hc hclock
    have h₁ : ContinuousAt (fun q : F => f (E.symm q)) p := f.continuous.continuousAt.comp (E.symm.continuousAt ht)
    have h₂ : ContinuousAt (fun q : F => E (f (E.symm q))) p :=
      ContinuousAt.comp (f := fun q : F => f (E.symm q)) (x := p) (E.continuousAt hs) h₁
    apply h₂.congr_of_eventuallyEq
    filter_upwards [E.open_target.mem_nhds ht] with q hq
    unfold fullSeifertLowerPush
    change (if q∈E.target then E (f (E.symm q)) else q) = E (f (E.symm q))
    simp only [hq,ite_true]
  · have hk : p ∉ E '' K := by rintro ⟨z,hz,rfl⟩; exact ht (E.map_source (hKS hz))
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hClosed.isOpen_compl.mem_nhds hk] with q hq
    by_cases hqE : q ∈ E.target
    · have hqn : E.symm q ∉ K := fun hz => hq ⟨E.symm q,hz,E.right_inv hqE⟩
      have hf : f (E.symm q) = E.symm q := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change max c (E.symm q).2.val = (E.symm q).2.val
          exact max_eq_right (le_of_lt (not_le.mp hqn))
      unfold fullSeifertLowerPush
      change (if q∈E.target then E (f (E.symm q)) else q) = q
      simp only [hqE,ite_true,hf,E.right_inv hqE]
    · unfold fullSeifertLowerPush
      change (if q∈E.target then E (f (E.symm q)) else q) = q
      simp [hqE]

private theorem lowerPush_interior (c : ℝ) (hc : c < capCollarWidth x d) (hc0 : 0 < c) (p : F) :
    fullSeifertLowerPush x d c hc p ∈ O := by
  classical
  let E := (capIntrinsicCollar x d).toOpenPartialHomeomorph
  have hI : boundaryModel.IsInteriorPoint (fullSeifertLowerPush x d c hc p) := by
    apply (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    intro hB
    by_cases hS : p ∈ E.target
    · let q := E.symm p
      have hq : q.2.val < capCollarWidth x d := E.map_target hS
      have he : capCollarParameter x d q = p := E.right_inv hS
      rw [←he,lowerPush_eq_on_chart x d c hc q hq] at hB
      have h := (capCollarParameter_boundary_iff x d (coordLowerPush x d c hc q)).mp hB
      change max c q.2.val = 0 at h
      have le := le_max_left c q.2.val
      linarith
    · have he : fullSeifertLowerPush x d c hc p = p := by
        unfold fullSeifertLowerPush
        change (if p∈E.target then _ else _) = _
        simp [hS]
      rw [he] at hB
      exact hS (capIntrinsicCollarRegion_contains_boundary x d p hB)
  change (sourceCap x d).map (fullSeifertLowerPush x d c hc p) ∈ Metric.ball _ 1
  rw [Metric.mem_ball,dist_zero_right]
  exact ((sourceCap x d).norm_lt_one_iff _).mpr hI

/-- Rebase the full original Seifert surface into the SAME literal trim,
fixing every native collar point at clock ≥ c (within the collar chart). -/
def actualSeifertFullToTrim (c : ℝ) (hc : c < capCollarWidth x d) (hc0 : 0 < c) : C(F,O) :=
  ⟨fun p => ⟨fullSeifertLowerPush x d c hc p,lowerPush_interior x d c hc hc0 p⟩,
    (lowerPush_continuous x d c hc).subtype_mk _⟩

theorem actualSeifertFullToTrim_fixes_clock (c : ℝ) (hc : c < capCollarWidth x d) (hc0 : 0 < c)
    (p : CapCollarSource x d) (cw : c ≤ p.2.val) (hp : p.2.val < capCollarWidth x d) :
    (actualSeifertFullToTrim x d c hc hc0 (capCollarParameter x d p)).val = capCollarParameter x d p := by
  change fullSeifertLowerPush x d c hc (capCollarParameter x d p) = _
  rw [lowerPush_eq_on_chart x d c hc p hp]
  have hf : coordLowerPush x d c hc p = p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact max_eq_right cw
  rw [hf]

#print axioms actualSeifertFullToTrim
#print axioms actualSeifertFullToTrim_fixes_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSeifertTrimPush
